import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s28989 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408225) (lf 57349) (lf 57349)) (node (lf 3154485291) (lf 1130481580922486792) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906121) (lf 747672310303211528) (lf 128107668906121) (lf 128107668906121)) (lf 139104396091627)) (node (node (lf 900812293645844612) (lf 105564659515436) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 7717953587) (lf 1130512367651176462) (lf 7717953587) (lf 7717953587)) (node (lf 1761367) (lf 738671705970737172) (lf 1761367) (lf 1761367)) (lf 16175186156)) (node (node (lf 47832446984211) (lf 7379454321087469649950) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 972867689868099620) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321749) (lf 9003056033251550101540) (lf 6510321749) (lf 6510321749)) (lf 1139548161054572732)) (node (node (lf 125906229502117) (lf 7379517380278345973806) (lf 125906229502117) (lf 125906229502117)) (node (lf 4228243487) (lf 1130531063107223622) (lf 4228243487) (lf 4228243487)) (lf 1876133) (lf 3522847))) (node (node (node (lf 2483101701) (lf 3285391) (lf 2483101701) (lf 2483101701)) (node (lf 90671650296583557193433100) (lf 137997836746760) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 15906480269) (lf 972852292208951304) (lf 15906480269) (lf 15906480269)) (lf 9298240007368016167116)) (node (node (lf 11610988683) (lf 105565196386356) (lf 11610988683) (lf 11610988683)) (node (lf 64325524299797) (lf 137998641790996) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804653084887) (lf 8560027923010472411158) (lf 135804653084887) (lf 135804653084887)) (lf 13724936101522781798452)) (node (node (lf 963870386419851398) (lf 7895981175048344272936) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 101717040857256) (lf 1130522264866586662) (lf 101717040857256) (lf 101717040857256)) (node (lf 14832738461) (lf 1062950674377408560) (lf 14832738461) (lf 14832738461)) (lf 8523751521)) (node (node (lf 127005338443943) (lf 8265105214304626065460) (lf 127005338443943) (lf 127005338443943)) (node (lf 106115624304824) (lf 138004682096720) (lf 106115624304824) (lf 106115624304824)) (lf 16577847527) (lf 3457327))) (node (node (node (lf 1543577607) (lf 3383707) (lf 1543577607) (lf 1543577607)) (node (lf 61026184060943) (lf 698140415009931276) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223433) (lf 828739301008605196) (lf 6510223433) (lf 6510223433)) (lf 132507192058031)) (node (node (lf 10671480967) (lf 112163071557696) (lf 10671480967) (lf 10671480967)) (node (lf 6936804533563976614036) (lf 747682760361295894) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1777753) (lf 9002758795676143108132) (lf 1777753) (lf 1777753)) (lf 13798732086116386390102)) (node (node (lf 12684861581) (lf 112161460944936) (lf 12684861581) (lf 12684861581)) (node (lf 1466523) (lf 16844980272) (lf 1466523) (lf 1466523)) (node (lf 6510288977) (lf 8781541992974418231352) (lf 6510288977) (lf 6510288977)) (lf 3326211)) (node (node (lf 31339370061863) (lf 117660629778496) (lf 31339370061863) (lf 31339370061863)) (node (lf 5839069255) (lf 1099005862830047336) (lf 5839069255) (lf 5839069255)) (lf 132506789404873) (lf 3506491))) (node (node (node (lf 11208417415) (lf 94568603549726) (lf 11208417415) (lf 11208417415)) (node (lf 1071961176664227982) (lf 1130534357749841932) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327403610133) (lf 7305649321597894688782) (lf 64327403610133) (lf 64327403610133)) (lf 7584211025)) (node (node (lf 46731190509587) (lf 1753174) (lf 46731190509587) (lf 46731190509587)) (node (lf 93696104730989123407757334) (lf 1130537656955863062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608356753915930) (lf 7969885242734605287460) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 9372058511608756486326)) (node (node (lf 1843357) (lf 7527082324569524437036) (lf 1843357) (lf 1843357)) (node (lf 12953559221) (lf 138001057972280) (lf 12953559221) (lf 12953559221)) (node (lf 1876069) (lf 1062968266563715152) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 101716168335525) (lf 139652204838996) (lf 101716168335525) (lf 101716168335525)) (node (lf 57730333745223) (lf 6051162634893771505672) (lf 57730333745223) (lf 57730333745223)) (lf 109412288176133265261412394) (lf 3457359)))) (node (node (node (node (lf 155655) (lf 3342691) (lf 155655) (lf 155655)) (node (lf 15772000427) (lf 1130485978969063432) (lf 15772000427) (lf 15772000427)) (node (lf 15772262603) (lf 891787497708060680) (lf 15772262603) (lf 15772262603)) (lf 139104127639725)) (node (node (lf 9597722763) (lf 117659287601196) (lf 9597722763) (lf 9597722763)) (node (lf 16308936883) (lf 1044920335231418382) (lf 16308936883) (lf 16308936883)) (node (lf 65426915254295) (lf 972858889278455828) (lf 65426915254295) (lf 65426915254295)) (lf 7986913395)) (node (node (lf 10256777044238822162438) (lf 7379481342685233922078) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 35737953558569) (lf 1071946881670430756) (lf 35737953558569) (lf 35737953558569)) (node (lf 6241820749) (lf 972868784883105830) (lf 6241820749) (lf 6241820749)) (lf 8523800687)) (node (node (lf 1026919682362613892) (lf 7896107279136445759534) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 17114341567) (lf 1130534361642156102) (lf 17114341567) (lf 17114341567)) (lf 7047274567) (lf 3260709))) (node (node (node (lf 9463472261) (lf 3162487) (lf 9463472261) (lf 9463472261)) (node (lf 130303739076749) (lf 1130531058946473992) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747527) (lf 8707836055084459556872) (lf 7449747527) (lf 7449747527)) (lf 9298226494919463764140)) (node (node (lf 13758603405) (lf 123157382692916) (lf 13758603405) (lf 13758603405)) (node (lf 101716973740197) (lf 85222083919892) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 9002839852772854530070) (lf 135804250415255) (lf 135804250415255)) (lf 134706483601589)) (node (node (lf 253979) (lf 7895990182247599030312) (lf 253979) (lf 253979)) (node (lf 417835) (lf 1130533259983028262) (lf 417835) (lf 417835)) (node (lf 6510338079) (lf 1062958370958917680) (lf 6510338079) (lf 6510338079)) (lf 8389533761)) (node (node (lf 127005875364007) (lf 139650057355316) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369674953) (lf 138005219033168) (lf 15369674953) (lf 15369674953)) (lf 16577781927) (lf 3211569))) (node (node (node (lf 2617368583) (lf 3342721) (lf 2617368583) (lf 2617368583)) (node (lf 91277957943850287122169894) (lf 85221546786828) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 62128917192781) (lf 7305739392490930634764) (lf 62128917192781) (lf 62128917192781)) (lf 1144046262788374758)) (node (node (lf 9597722761) (lf 131954281152576) (lf 9597722761) (lf 9597722761)) (node (lf 9002857884217955877012) (lf 828747553654112278) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346977352) (lf 972867685371478052) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 140204310421719)) (node (node (lf 1302559) (lf 8855401018067335692328) (lf 1302559) (lf 1302559)) (node (lf 2056347) (lf 138004279394352) (lf 2056347) (lf 2056347)) (node (lf 123709958095064) (lf 1062950674377605176) (lf 123709958095064) (lf 123709958095064)) (lf 3547567)) (node (node (lf 57728185999399) (lf 139650862661696) (lf 57728185999399) (lf 57728185999399)) (node (lf 127008023060679) (lf 1130534364192292972) (lf 127008023060679) (lf 127008023060679)) (lf 132506789388457) (lf 3375425))) (node (node (node (lf 1122313) (lf 1294366) (lf 1122313) (lf 1122313)) (node (lf 62125695688749) (lf 698140415144149006) (lf 62125695688749) (lf 62125695688749)) (node (lf 134704738771155) (lf 8707601871202370748430) (lf 134704738771155) (lf 134704738771155)) (lf 62129722695761)) (node (node (lf 99516339626131) (lf 138554572243056) (lf 99516339626131) (lf 99516339626131)) (node (lf 101717107859607) (lf 1130494776941264932) (lf 101717107859607) (lf 101717107859607)) (node (lf 2056413) (lf 9002902910864219226148) (lf 2056413) (lf 2056413)) (lf 1007723)) (node (node (lf 1351717) (lf 7379562415175108132908) (lf 1351717) (lf 1351717)) (node (lf 12685058205) (lf 1130531062167699512) (lf 12685058205) (lf 12685058205)) (node (lf 7852630117) (lf 1071986461069115472) (lf 7852630117) (lf 7852630117)) (lf 3326231)) (node (node (lf 128105521160359) (lf 131956428636256) (lf 128105521160359) (lf 128105521160359)) (node (lf 48933703852041) (lf 8707502788712033533960) (lf 48933703852041) (lf 48933703852041)) (lf 16040943819) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3260777) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1130494775062216712) (lf 1417261) (lf 1417261)) (node (lf 59928820162573) (lf 7305739390291907379208) (lf 59928820162573) (lf 59928820162573)) (lf 132507057823917)) (node (node (lf 13624270987) (lf 100067235512366) (lf 13624270987) (lf 13624270987)) (node (lf 1089971177462849682) (lf 1130534357884059662) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 52232641372183) (lf 8707908119275567382548) (lf 52232641372183) (lf 52232641372183)) (lf 16577880275)) (node (node (lf 100615985488007) (lf 117658348077086) (lf 100615985488007) (lf 100615985488007)) (node (lf 1405154423445291048) (lf 137999849750566) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 6241755165) (lf 8560181054193896308774) (lf 6241755165) (lf 6241755165)) (lf 1148555360443678942)) (node (node (lf 30239724199943) (lf 117659421818926) (lf 30239724199943) (lf 30239724199943)) (node (lf 17114325167) (lf 1130538759688732742) (lf 17114325167) (lf 17114325167)) (lf 7449927719) (lf 3227943))) (node (node (node (lf 10000375941) (lf 3309943) (lf 10000375941) (lf 10000375941)) (node (lf 1062952877763674252) (lf 1130534357481406472) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 7449665551) (lf 9076861008551869251592) (lf 7449665551) (lf 7449665551)) (lf 7584210991)) (node (node (lf 25840603750411) (lf 105565330604086) (lf 25840603750411) (lf 25840603750411)) (node (lf 103916265447589) (lf 1130531059751780372) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976533143) (lf 9076861016248450646038) (lf 122609976533143) (lf 122609976533143)) (lf 1135041812513980628)) (node (node (lf 1269899) (lf 7379517376979811090472) (lf 1269899) (lf 1269899)) (node (lf 1548459) (lf 1107976778201088038) (lf 1548459) (lf 1548459)) (node (lf 8523603999) (lf 1044953867785797680) (lf 8523603999) (lf 8523603999)) (lf 1729451534465237056)) (node (node (lf 1035923583082487942) (lf 117659958689846) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14295867525) (lf 1130533263338471512) (lf 14295867525) (lf 14295867525)) (lf 62129454227529) (lf 3424567))) (node (node (node (lf 4765048839) (lf 98966515908636) (lf 4765048839) (lf 4765048839)) (node (lf 105015105872015) (lf 891797947766325260) (lf 105015105872015) (lf 105015105872015)) (node (lf 16309199059) (lf 8707836057283482812428) (lf 16309199059) (lf 16309199059)) (lf 1144045712696983726)) (node (node (lf 9530605704) (lf 117661166649416) (lf 9530605704) (lf 9530605704)) (node (lf 65424767508519) (lf 1130512368188047382) (lf 65424767508519) (lf 65424767508519)) (node (lf 123709622509769) (lf 1098968476816900132) (lf 123709622509769) (lf 123709622509769)) (lf 140204310323383)) (node (node (lf 10671546511) (lf 131952670539816) (lf 10671546511) (lf 10671546511)) (node (lf 4362575901) (lf 138004682096688) (lf 4362575901) (lf 4362575901)) (node (lf 1594336947366314084) (lf 1044943972181082182) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3260681)) (node (node (lf 57727649128485) (lf 138551887888456) (lf 57727649128485) (lf 57727649128485)) (node (lf 117661167575174) (lf 1108015261108060268) (lf 117661167575174) (lf 117661167575174)) (lf 1080992019110461608) (lf 3211591))) (node (node (node (lf 9740205152082650513412) (lf 100066832859176) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695672361) (lf 738668412469018638) (lf 62125695672361) (lf 62125695672361)) (node (lf 121510599237781) (lf 828740400520232974) (lf 121510599237781) (lf 121510599237781)) (lf 62129722499121)) (node (node (lf 810733704834072708) (lf 6198817663272125448220) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135801968418967) (lf 891802890870751259) (lf 135801968418967) (lf 135801968418967)) (node (lf 2056415) (lf 1062939679261327396) (lf 2056415) (lf 2056415)) (lf 2056427)) (node (node (lf 10773348923201055662084) (lf 8265060173910305767468) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 9298023808193998979228) (lf 1130534360702631992) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 16443580645) (lf 9076861052532334362712) (lf 16443580645) (lf 16443580645)) (lf 3473693)) (node (node (lf 128104447385737) (lf 139654083887216) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012103) (lf 738665108900970504) (lf 15638012103) (lf 15638012103)) (lf 68726792478797) (lf 3293529)))) (node (node (node (node (lf 80273610948740) (lf 3506539) (lf 80273610948740) (lf 80273610948740)) (node (lf 59926672416805) (lf 1130504670667014152) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758980237) (lf 891787498379329544) (lf 13758980237) (lf 13758980237)) (lf 139104127590605)) (node (node (lf 42334217805837) (lf 116559910174766) (lf 42334217805837) (lf 42334217805837)) (node (lf 29140480991253) (lf 738675560972320788) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511432038939215052822) (lf 6789140491931134230550) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 68727329415253)) (node (node (lf 819742003734659206) (lf 6420241649148895789096) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101717107974313) (lf 1130512369261789222) (lf 101717107974313) (lf 101717107974313)) (node (lf 16980386013) (lf 9076861025044543668262) (lf 16980386013) (lf 16980386013)) (lf 9408965512754617893054)) (node (node (lf 10847144912192706764806) (lf 7896026217641687826484) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362575921) (lf 138004279394384) (lf 4362575921) (lf 4362575921)) (lf 16040927463) (lf 3375405))) (node (node (node (lf 1220741) (lf 3219847) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 1130538755527983112) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920488879004368910) (lf 7305649320498383061004) (lf 12322920488879004368910) (lf 12322920488879004368910)) (lf 8523735087)) (node (node (lf 3154370575) (lf 117659958689846) (lf 3154370575) (lf 3154370575)) (node (lf 134702591025317) (lf 1130534358286712852) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061571222) (lf 747687703466000420) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1135041811574325428)) (node (node (lf 10478164998020038606860) (lf 8855337967672552390696) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 1564843) (lf 138001057775664) (lf 1564843) (lf 1564843)) (node (lf 17114587351) (lf 891813886658396216) (lf 17114587351) (lf 17114587351)) (lf 3219847)) (node (node (lf 26940786663461) (lf 8855337980866691924032) (lf 26940786663461) (lf 26940786663461)) (node (lf 125358017413252) (lf 1062977065811017832) (lf 125358017413252) (lf 125358017413252)) (lf 108807456308923179341512744) (lf 3309881))) (node (node (node (lf 13355786375) (lf 117658213859356) (lf 13355786375) (lf 13355786375)) (node (lf 855780147877691534) (lf 1044920335097200652) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309182611) (lf 6051207674188580175886) (lf 16309182611) (lf 16309182611)) (lf 62129856946225)) (node (node (lf 14161191059) (lf 117661435084876) (lf 14161191059) (lf 14161191059)) (node (lf 65424633159703) (lf 1130531059885998102) (lf 65424633159703) (lf 65424633159703)) (node (lf 119311374647496) (lf 7969822192339821985828) (lf 119311374647496) (lf 119311374647496)) (lf 1144050111280365750)) (node (node (lf 1302685) (lf 139649252048936) (lf 1302685) (lf 1302685)) (node (lf 8389107765) (lf 138005219033136) (lf 8389107765) (lf 8389107765)) (node (lf 1925351) (lf 8707908146763358076998) (lf 1925351) (lf 1925351)) (lf 3244301)) (node (node (lf 31339370061833) (lf 8855401042256591503444) (lf 31339370061833) (lf 31339370061833)) (node (lf 1646665) (lf 1130537662861443182) (lf 1646665) (lf 1646665)) (lf 1080992018976014504) (lf 3457357))) (node (node (node (lf 13490004103) (lf 1376296) (lf 13490004103) (lf 13490004103)) (node (lf 11216124835161333678120) (lf 137998239137806) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 16443482325) (lf 8781541969884674048014) (lf 16443482325) (lf 16443482325)) (lf 7583965233)) (node (node (lf 7822230220957683957892) (lf 105563585773596) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925158) (lf 90165322481691) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728667) (lf 8560262117887677497380) (lf 1728667) (lf 1728667)) (lf 8389566525)) (node (node (lf 125905692598437) (lf 123156845821996) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362592287) (lf 138001997496390) (lf 4362592287) (lf 4362592287)) (node (lf 1941733) (lf 9076870070726705397868) (lf 1941733) (lf 1941733)) (lf 3408159)) (node (node (lf 1044928033423917192) (lf 127553751703656) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 128106595147913) (lf 8560027915313891016712) (lf 128106595147913) (lf 128106595147913)) (lf 68726792233005) (lf 3490139))))) (node (node (node (node (node (lf 90117) (lf 3514795) (lf 90117) (lf 90117)) (node (lf 3154468875) (lf 698139315229851656) (lf 3154468875) (lf 3154468875)) (node (lf 1044953874296258696) (lf 8560036922513145774088) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 132507057873101)) (node (node (lf 1138699) (lf 109962706092076) (lf 1138699) (lf 1138699)) (node (lf 7717969971) (lf 85221681266702) (lf 7717969971) (lf 7717969971)) (node (lf 48934106587207) (lf 7305649324896429572116) (lf 48934106587207) (lf 48934106587207)) (lf 16175186152)) (node (node (lf 47832447049751) (lf 7527028273677414498334) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515577) (lf 1044925283906158628) (lf 1515577) (lf 1515577)) (node (lf 6510321741) (lf 9076861023945032040484) (lf 6510321741) (lf 6510321741)) (lf 1139548160517701820)) (node (node (lf 810742502202318980) (lf 7896026214343152943150) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 8523341855) (lf 1062958374113345606) (lf 8523341855) (lf 8523341855)) (lf 1892455) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 90673421238059478307651596) (lf 972862740790706184) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062970472097464460) (lf 1044909887320621064) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 9298240007368016167084)) (node (node (lf 13758472331) (lf 109963242962996) (lf 13758472331) (lf 13758472331)) (node (lf 64324987297813) (lf 1130504671472320532) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881943) (lf 747680006884605974) (lf 122610110881943) (lf 122610110881943)) (lf 13724904574675183108148)) (node (node (lf 7896026205551422750854) (lf 8855211866882985787432) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105565532897448) (lf 1044926383417786406) (lf 105565532897448) (lf 105565532897448)) (node (lf 16980353181) (lf 1071957873766367280) (lf 16980353181) (lf 16980353181)) (lf 8523751489)) (node (node (lf 100616656707719) (lf 117659824472116) (lf 100616656707719) (lf 100616656707719)) (node (lf 14295867593) (lf 134150821412944) (lf 14295867593) (lf 14295867593)) (lf 16040911047) (lf 3506479))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 738675560435449868) (lf 25841409253391) (lf 25841409253391)) (node (lf 7583965257) (lf 891789696731316236) (lf 7583965257) (lf 7583965257)) (lf 140203907735727)) (node (node (lf 11745222791) (lf 116561118134336) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759972) (lf 1130494776001740822) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287348821) (lf 828752495148138532) (lf 53332287348821) (lf 53332287348821)) (lf 13798732086116386390070)) (node (node (lf 14832345229) (lf 9371864816135868874792) (lf 14832345229) (lf 14832345229)) (node (lf 2056371) (lf 118757658394672) (lf 2056371) (lf 2056371)) (node (lf 12986944728738600517712) (lf 9002902921859335503928) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3449251)) (node (node (lf 26940786663433) (lf 123158187999296) (lf 26940786663433) (lf 26940786663433)) (node (lf 6912811079) (lf 1130537662458789992) (lf 6912811079) (lf 6912811079)) (lf 132506789404841) (lf 3522875))) (node (node (node (lf 13355901063) (lf 95668115193886) (lf 13355901063) (lf 13355901063)) (node (lf 8781505959233624260750) (lf 1098963530625744908) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045589) (lf 738668409583337486) (lf 64327672045589) (lf 64327672045589)) (lf 7584210993)) (node (node (lf 46732801187861) (lf 138552827412566) (lf 46732801187861) (lf 46732801187861)) (node (lf 101717107957927) (lf 1107970730551590934) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827037) (lf 8560181053094384680996) (lf 1827037) (lf 1827037)) (lf 2056315)) (node (node (lf 15101075613) (lf 8264952087519248678956) (lf 15101075613) (lf 15101075613)) (node (lf 12953559213) (lf 972878684984377400) (lf 12953559213) (lf 12953559213)) (node (lf 7315726437) (lf 1062977062656868432) (lf 7315726437) (lf 7315726437)) (lf 3277077)) (node (node (lf 92919941079177) (lf 131955757547606) (lf 92919941079177) (lf 92919941079177)) (node (lf 48933166964745) (lf 630578717843881992) (lf 48933166964745) (lf 48933166964745)) (lf 16040960235) (lf 3539279)))) (node (node (node (node (lf 1161938600137375748) (lf 3178857) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 11745452171) (lf 738675560167014408) (lf 11745452171) (lf 11745452171)) (node (lf 13758980235) (lf 74772159791112) (lf 13758980235) (lf 13758980235)) (lf 130307900154029)) (node (node (lf 11476770955) (lf 1409068) (lf 11476770955) (lf 11476770955)) (node (lf 12282388627) (lf 1130531059349127182) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 9002839851673342902292) (lf 47834326425623) (lf 47834326425623)) (lf 16577896691)) (node (node (lf 100615985488019) (lf 98966650126366) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542185) (lf 1098968479434702884) (lf 35737953542185) (lf 35737953542185)) (node (lf 8389369941) (lf 1044926379994775590) (lf 8389369941) (lf 8389369941)) (lf 115457101795695841518534718)) (node (node (lf 1026919682631049348) (lf 109962840309806) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 12819292335) (lf 1098987171132375110) (lf 12819292335) (lf 12819292335)) (lf 7047274535) (lf 3309861))) (node (node (node (lf 10000343173) (lf 3211639) (lf 10000343173) (lf 10000343173)) (node (lf 846771849111306380) (lf 1062934733338279944) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436399631) (lf 8707908112678497615880) (lf 5436399631) (lf 5436399631)) (lf 9298240007367613317292)) (node (node (lf 13758734477) (lf 131953475846196) (lf 13758734477) (lf 13758734477)) (node (lf 101716973740181) (lf 137998642053140) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164807) (lf 1062931982679932950) (lf 135804116164807) (lf 135804116164807)) (lf 139104664461525)) (node (node (lf 1286299) (lf 8855220874082240544808) (lf 1286299) (lf 1286299)) (node (lf 94905178124558540946620442) (lf 1071947981182058534) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 778327) (lf 127550328799280) (lf 778327) (lf 778327)) (lf 8389402689)) (node (node (lf 127005338427527) (lf 105565330604086) (lf 127005338427527) (lf 127005338427527)) (node (lf 14295834757) (lf 1044953871208480856) (lf 14295834757) (lf 14295834757)) (lf 15503777959) (lf 3244337))) (node (node (node (lf 4764852231) (lf 86871887822876) (lf 4764852231) (lf 4764852231)) (node (lf 91277957943850287122169870) (lf 137998104920076) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 12396716473473078755400) (lf 8707691942095406694412) (lf 12396716473473078755400) (lf 12396716473473078755400)) (lf 1080995317913796782)) (node (node (lf 1171597) (lf 1572928) (lf 1171597) (lf 1171597)) (node (lf 9002857885867424645268) (lf 828744803063103510) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1549291054346960968) (lf 1044925280483147812) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 140204310421687)) (node (node (lf 10551960982613777399830) (lf 117659019165736) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 129752774836272) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 843877) (lf 1107986671322398776) (lf 843877) (lf 843877)) (lf 3178761)) (node (node (lf 57727112241161) (lf 117661166649416) (lf 57727112241161) (lf 57727112241161)) (node (lf 118210990497927) (lf 1099008061853302892) (lf 118210990497927) (lf 118210990497927)) (lf 128108474212521) (lf 3408193))) (node (node (node (lf 1188972292462395396) (lf 138549069316126) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 35737416622121) (lf 1130485979371716622) (lf 35737416622121) (lf 35737416622121)) (node (lf 16443416787) (lf 8781388847497343172622) (lf 16443416787) (lf 16443416787)) (lf 62129722695729)) (node (node (lf 117110136283283) (lf 2064508) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802102669479) (lf 90170355744804) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810587) (lf 9076689887159191650340) (lf 1810587) (lf 1810587)) (lf 2072827)) (node (node (lf 29140078370853) (lf 105564659515436) (lf 29140078370853) (lf 29140078370853)) (node (lf 16980091061) (lf 1062950677531951160) (lf 16980091061) (lf 16980091061)) (node (lf 7315693605) (lf 1099008059235991632) (lf 7315693605) (lf 7315693605)) (lf 3375389)) (node (node (lf 128104447402121) (lf 138553498501216) (lf 128104447402121) (lf 128104447402121)) (node (lf 57729796874249) (lf 8707529810309797806088) (lf 57729796874249) (lf 57729796874249)) (lf 16040943787) (lf 3424599)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 85221278351368) (lf 26941055131685) (lf 26941055131685)) (node (lf 12249052440094493458444) (lf 828737103596027912) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 139104396091597)) (node (node (lf 7453250302387237781643) (lf 105564793733166) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1482805) (lf 1107970730014720014) (lf 1482805) (lf 1482805)) (node (lf 65426780905495) (lf 9076861015148939018260) (lf 65426780905495) (lf 65426780905495)) (lf 16577880243)) (node (node (lf 118208171532423) (lf 131951999451166) (lf 118208171532423) (lf 118208171532423)) (node (lf 1405158271937331240) (lf 828753601303609382) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 8389369885) (lf 1062940778772955174) (lf 8389369885) (lf 8389369885)) (lf 1148555360443678910)) (node (node (lf 10846928735012546469894) (lf 131953073193006) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 17114325151) (lf 118757658394704) (lf 17114325151) (lf 17114325151)) (lf 7986798663) (lf 3260711))) (node (node (node (lf 11074117765) (lf 3342711) (lf 11074117765) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 1098963530357309448) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12322920488879407054918) (lf 6051171644292049518604) (lf 12322920488879407054918) (lf 12322920488879407054918)) (lf 8523735147)) (node (node (lf 2080497675) (lf 109963377180726) (lf 2080497675) (lf 2080497675)) (node (lf 103916265447573) (lf 1062934734143586324) (lf 103916265447573) (lf 103916265447573)) (node (lf 135804116066455) (lf 747687701318516772) (lf 135804116066455) (lf 135804116066455)) (lf 1135041812513980596)) (node (node (lf 1286173) (lf 100066832859176) (lf 1286173) (lf 1286173)) (node (lf 1548443) (lf 1130538757541249062) (lf 1548443) (lf 1548443)) (node (lf 15101321431) (lf 1062968266563715120) (lf 15101321431) (lf 15101321431)) (lf 3162371)) (node (node (lf 1035927981128999046) (lf 9298122883533751631926) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 15369609349) (lf 1071975468972752984) (lf 15369609349) (lf 15369609349)) (lf 57731139051561) (lf 3506487))) (node (node (node (lf 9597689991) (lf 100066027552796) (lf 9597689991) (lf 9597689991)) (node (lf 131404458746023) (lf 1130512367516958732) (lf 131404458746023) (lf 131404458746023)) (node (lf 14295916691) (lf 8707908114877520871436) (lf 14295916691) (lf 14295916691)) (lf 1974385)) (node (node (lf 1204243) (lf 123158724870216) (lf 1204243) (lf 1204243)) (node (lf 65424767508503) (lf 85222218137622) (lf 65424767508503) (lf 65424767508503)) (node (lf 123709622493385) (lf 1107975676205858852) (lf 123709622493385) (lf 123709622493385)) (lf 140204310192311)) (node (node (lf 12819095703) (lf 9298239969427482083368) (lf 12819095703) (lf 12819095703)) (node (lf 8389140541) (lf 134150821412912) (lf 8389140541) (lf 8389140541)) (node (lf 1892581) (lf 1062958370958999622) (lf 1892581) (lf 1892581)) (lf 3293449)) (node (node (lf 31338833158153) (lf 139651399532616) (lf 31338833158153) (lf 31338833158153)) (node (lf 126457260597382) (lf 1108015258960576620) (lf 126457260597382) (lf 126457260597382)) (lf 8855486620552901755048) (lf 3260743))) (node (node (node (lf 1188989886728839174) (lf 109962437656616) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 62126769446957) (lf 747682759824424974) (lf 62126769446957) (lf 62126769446957)) (node (lf 16443449557) (lf 7305739393590442262542) (lf 16443449557) (lf 16443449557)) (lf 7584161873)) (node (node (lf 954848892909928580) (lf 86871887822876) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802505322663) (lf 891802896575283236) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826971) (lf 1071946878650286116) (lf 1826971) (lf 1826971)) (lf 2072701)) (node (node (lf 10773348927599102173188) (lf 8855355984270085161004) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1564735) (lf 1130537659237564472) (lf 1564735) (lf 1564735)) (node (lf 1908965) (lf 8781713156148537688168) (lf 1908965) (lf 1908965)) (lf 3490077)) (node (node (lf 128105521160329) (lf 139654889193596) (lf 128105521160329) (lf 128105521160329)) (node (lf 13490512009) (lf 6789140484234552836104) (lf 13490512009) (lf 13490512009)) (lf 59930564993069) (lf 3342681)))) (node (node (node (node (lf 1089541) (lf 3539307) (lf 1089541) (lf 1089541)) (node (lf 33538393350157) (lf 891797947497889800) (lf 33538393350157) (lf 33538393350157)) (node (lf 130305886871693) (lf 7969885227341442498568) (lf 130305886871693) (lf 130305886871693)) (lf 139104127590573)) (node (node (lf 9887797112474035109892) (lf 117659421818926) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 31339638464533) (lf 747682760227078164) (lf 31339638464533) (lf 31339638464533)) (node (lf 119311441748167) (lf 7305649325995941199894) (lf 119311441748167) (lf 119311441748167)) (lf 68727329415221)) (node (node (lf 963857191810515078) (lf 6641602578033813061672) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 106115288719529) (lf 91269867634726) (lf 106115288719529) (lf 106115288719529)) (node (lf 14832804045) (lf 891813885987192880) (lf 14832804045) (lf 14832804045)) (lf 8523849841)) (node (node (lf 10847144912193109417990) (lf 8855256909476329340980) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 4362543153) (lf 129752774836304) (lf 4362543153) (lf 4362543153)) (lf 16577798375) (lf 3457325))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (node (lf 34637904994343) (lf 698136016963354636) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448841) (lf 738667310071709708) (lf 5436448841) (lf 5436448841)) (lf 140203907735787)) (node (node (lf 9961448981879698046982) (lf 131953610063926) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 134702591025301) (lf 1130537656821645332) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076770979996205891734) (lf 7969741127546529169444) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2023543)) (node (node (lf 85837127663780156267462668) (lf 109962437656616) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564827) (lf 108862053597232) (lf 1564827) (lf 1564827)) (node (lf 14967038111) (lf 7969885253729721565240) (lf 14967038111) (lf 14967038111)) (lf 3260675)) (node (node (lf 31338833174565) (lf 9371846814931498893376) (lf 31338833174565) (lf 31338833174565)) (node (lf 125358554284164) (lf 1130533264412213352) (lf 125358554284164) (lf 125358554284164)) (lf 13282128667113555558440) (lf 3359035))) (node (node (node (lf 10134610055) (lf 1277980) (lf 10134610055) (lf 10134610055)) (node (lf 1071961176664260774) (lf 1130531059214909452) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1089988771796639890) (lf 6125057700878335901710) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 7584211049)) (node (node (lf 12013723795) (lf 1671244) (lf 12013723795) (lf 12013723795)) (node (lf 93694038668630720082395158) (lf 1062934734277804054) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 123159866687688) (lf 8560118002699601379364) (lf 123159866687688) (lf 123159866687688)) (lf 1144050111280234678)) (node (node (lf 1581215) (lf 9372080988917983051816) (lf 1581215) (lf 1581215)) (node (lf 4094009373) (lf 891813891691561016) (lf 4094009373) (lf 4094009373)) (node (lf 1990887) (lf 9003074066341757288518) (lf 1990887) (lf 1990887)) (lf 3162383)) (node (node (lf 57728186064937) (lf 117661971955796) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933703852103) (lf 1108016360619688046) (lf 48933703852103) (lf 48933703852103)) (lf 1925227) (lf 3359055))) (node (node (node (lf 11342520453) (lf 95669054717996) (lf 11342520453) (lf 11342520453)) (node (lf 11216124835161333661736) (lf 828747553117241358) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 14832803989) (lf 1062927584633421838) (lf 14832803989) (lf 14832803989)) (lf 132507192107241)) (node (node (lf 954862087519248516) (lf 116558702215196) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925142) (lf 90170356006948) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2056395) (lf 8707836070477622345764) (lf 2056395) (lf 2056395)) (lf 114852565098911132447113276)) (node (node (lf 99517145063557) (lf 131952938975276) (lf 99517145063557) (lf 99517145063557)) (node (lf 8523358271) (lf 972886381565771846) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 9076897092324469669996) (lf 15906676901) (lf 15906676901)) (lf 3440927)) (node (node (lf 1044936279962468488) (lf 129752774959212) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15638143177) (lf 8707601867903835865096) (lf 15638143177) (lf 15638143177)) (lf 110016824881924623630630988) (lf 3539291))))) (node (node (node (node (node (lf 155653) (lf 3162467) (lf 155653) (lf 155653)) (node (lf 11745468587) (lf 1130484879457419272) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 8707610875103090622472) (lf 1663051) (lf 1663051)) (lf 132507057873069)) (node (node (lf 1006739467) (lf 112161729380396) (lf 1006739467) (lf 1006739467)) (node (lf 12282405043) (lf 137998239399950) (lf 12282405043) (lf 12282405043)) (node (lf 65426915254343) (lf 738671708118220820) (lf 65426915254343) (lf 65426915254343)) (lf 16175169768)) (node (node (lf 10256632915856606773254) (lf 7527046288075924013086) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 1130531060825522212) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389402717) (lf 828753594659766310) (lf 8389402717) (lf 8389402717)) (lf 9335178535360133824700)) (node (node (lf 1026919682631073957) (lf 100067235512366) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 12953575607) (lf 1130533262130511942) (lf 12953575607) (lf 12953575607)) (lf 7449944167) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3195253) (lf 2483134469) (lf 2483134469)) (node (lf 90673421238057828838834188) (lf 1130522262853320712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5436432455) (lf 1062924286098538504) (lf 5436432455) (lf 5436432455)) (lf 8855504637150434525356)) (node (node (lf 11610988677) (lf 112162266251316) (lf 11610988677) (lf 11610988677)) (node (lf 93089501971846011145191444) (lf 891797948303196180) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 135804250415303) (lf 7969741119849947774998) (lf 135804250415303) (lf 135804250415303)) (lf 139104664576213)) (node (node (lf 1269787) (lf 6715398561528040243240) (lf 1269787) (lf 1269787)) (node (lf 105565532881064) (lf 1130531060959739942) (lf 105565532881064) (lf 105565532881064)) (node (lf 6510338135) (lf 108857020432432) (lf 6510338135) (lf 6510338135)) (lf 8523620417)) (node (node (lf 127005875314855) (lf 123157382692916) (lf 127005875314855) (lf 127005875314855)) (node (lf 15369609417) (lf 138005084799056) (lf 15369609417) (lf 15369609417)) (lf 16040911015) (lf 3522863))) (node (node (node (lf 4764803079) (lf 3506559) (lf 4764803079) (lf 4764803079)) (node (lf 34637770711055) (lf 747682759690207244) (lf 34637770711055) (lf 34637770711055)) (node (lf 7584096337) (lf 76971183046668) (lf 7584096337) (lf 7584096337)) (lf 140203773485231)) (node (node (lf 11745353871) (lf 117660629778496) (lf 11745353871) (lf 11745353871)) (node (lf 9002857885867424759956) (lf 85222217875478) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 53332287348809) (lf 891802890870849572) (lf 53332287348809) (lf 53332287348809)) (lf 13798700558169410289718)) (node (node (lf 121506572181645) (lf 8855392010868080934952) (lf 121506572181645) (lf 121506572181645)) (node (lf 1400987) (lf 138003205521456) (lf 1400987) (lf 1400987)) (node (lf 15101321433) (lf 972878680488017976) (lf 15101321433) (lf 15101321433)) (lf 3482023)) (node (node (lf 57727649128487) (lf 131954281152576) (lf 57727649128487) (lf 57727649128487)) (node (lf 4899528711) (lf 1108013062084804712) (lf 4899528711) (lf 4899528711)) (lf 128108608430249) (lf 3244349))) (node (node (node (lf 13356032135) (lf 105563719991326) (lf 13356032135) (lf 13356032135)) (node (lf 26941189365801) (lf 1107970729880502284) (lf 26941189365801) (lf 26941189365801)) (node (lf 102762974726248130400632852) (lf 7969732108252646506510) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856716849)) (node (node (lf 10182836931262867980292) (lf 1835104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 1130538756467507222) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810643) (lf 8707755005684329529380) (lf 1810643) (lf 1810643)) (lf 1024123)) (node (node (lf 1843393) (lf 98967589650476) (lf 1843393) (lf 1843393)) (node (lf 16980123837) (lf 1130522266074546232) (lf 16980123837) (lf 16980123837)) (node (lf 7852597349) (lf 1071984262045827152) (lf 7852597349) (lf 7852597349)) (lf 3162391)) (node (node (lf 128104447402149) (lf 138552827412566) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729259986953) (lf 8707493781512778776584) (lf 57729259986953) (lf 57729259986953)) (lf 15906726091) (lf 3244369)))) (node (node (node (node (lf 1106053) (lf 3211625) (lf 1106053) (lf 1106053)) (node (lf 15772016811) (lf 1130493675550572552) (lf 15772016811) (lf 15772016811)) (node (lf 128656552321162) (lf 1044909887320358920) (lf 128656552321162) (lf 128656552321162)) (lf 139104396091621)) (node (node (lf 13624254603) (lf 138550008840236) (lf 13624254603) (lf 13624254603)) (node (lf 16308953267) (lf 1062934733740933134) (lf 16308953267) (lf 16308953267)) (node (lf 65426781003799) (lf 8707754996888236507156) (lf 65426781003799) (lf 65426781003799)) (lf 16443662547)) (node (node (lf 118208171532435) (lf 105563719991326) (lf 118208171532435) (lf 118208171532435)) (node (lf 11511056563710617616424) (lf 1107975678689460260) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6241820701) (lf 8560118003799113007142) (lf 6241820701) (lf 6241820701)) (lf 140204310388959)) (node (node (lf 1368103) (lf 9371846805035894243374) (lf 1368103) (lf 1368103)) (node (lf 17114325175) (lf 1130537660177088582) (lf 17114325175) (lf 17114325175)) (lf 7986864231) (lf 3162407))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 1062952877763674276) (lf 1130533257969762312) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 6376005647) (lf 8781713103371979554824) (lf 6376005647) (lf 6376005647)) (lf 1957999)) (node (node (lf 7527046286980775231620) (lf 1474612) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 134702591025331) (lf 972858891627593748) (lf 134702591025331) (lf 134702591025331)) (node (lf 118211661586583) (lf 9076770944255903072278) (lf 118211661586583) (lf 118211661586583)) (lf 139104664461493)) (node (node (lf 1302683) (lf 9371729708147047514152) (lf 1302683) (lf 1302683)) (node (lf 1564861) (lf 1130534359494672422) (lf 1564861) (lf 1564861)) (node (lf 6376054815) (lf 129749620490288) (lf 6376054815) (lf 6376054815)) (lf 7584096321)) (node (node (lf 819750800968704134) (lf 109963377180726) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 15369576581) (lf 1130531064315183192) (lf 15369576581) (lf 15369576581)) (lf 9076870068535266164902) (lf 3309873))) (node (node (node (lf 2617434119) (lf 94568469331996) (lf 2617434119) (lf 2617434119)) (node (lf 96218744414351) (lf 828747552983023628) (lf 96218744414351) (lf 96218744414351)) (node (lf 5839167571) (lf 8707754992490189996044) (lf 5839167571) (lf 5839167571)) (lf 1144046262788374702)) (node (node (lf 1171593) (lf 138551351017536) (lf 1171593) (lf 1171593)) (node (lf 1499191) (lf 1130504671606538262) (lf 1499191) (lf 1499191)) (node (lf 123709622509781) (lf 1062939679261065252) (lf 123709622509781) (lf 123709622509781)) (lf 135805995245751)) (node (node (lf 10551960982613777399822) (lf 8855446054063609479208) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4362575925) (lf 138004547862576) (lf 4362575925) (lf 4362575925)) (node (lf 942181) (lf 9076861034940148318264) (lf 942181) (lf 942181)) (lf 3211529)) (node (node (lf 31339370061861) (lf 123158724870216) (lf 31339370061861) (lf 31339370061861)) (node (lf 127007083520135) (lf 1130537662727225452) (lf 127007083520135) (lf 127007083520135)) (lf 132506789159081) (lf 3547567))) (node (node (node (lf 1188989884648439812) (lf 139648580960286) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 62126769446959) (lf 738668406630473742) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295916693) (lf 9002749776382260445198) (lf 14295916693) (lf 14295916693)) (lf 7584194641)) (node (node (lf 99516339626117) (lf 2080894) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 137999715532836) (lf 135802102669463) (lf 135802102669463)) (node (lf 1827027) (lf 972867685371740196) (lf 1827027) (lf 1827027)) (lf 2089211)) (node (node (lf 29140078338053) (lf 7527172396562072010796) (lf 29140078338053) (lf 29140078338053)) (node (lf 16980091053) (lf 1130533261190987832) (lf 16980091053) (lf 16980091053)) (node (lf 7852564517) (lf 1108015258624950352) (lf 7852564517) (lf 7852564517)) (lf 3391773)) (node (node (lf 101716168319113) (lf 139653010145376) (lf 101716168319113) (lf 101716168319113)) (node (lf 57730333745161) (lf 8707538817509052563464) (lf 57730333745161) (lf 57730333745161)) (lf 9224444023324234301610) (lf 3178841)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 137997836484616) (lf 26941055131661) (lf 26941055131661)) (node (lf 100344827939109294114947084) (lf 8560117987306438590472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 139104396091565)) (node (node (lf 1155085) (lf 109962840309806) (lf 1155085) (lf 1155085)) (node (lf 31339638579237) (lf 1130538755930636302) (lf 31339638579237) (lf 31339638579237)) (node (lf 103367511432038939215151126) (lf 6125057705276382412822) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 9224480056519836713138)) (node (node (lf 118209782210711) (lf 138549069316126) (lf 118209782210711) (lf 118209782210711)) (node (lf 1405158271937314856) (lf 1130504672680280102) (lf 1405158271937314856) (lf 1405158271937314856)) (node (lf 15101305045) (lf 8560262118987189125158) (lf 15101305045) (lf 15101305045)) (lf 1148555360443547838)) (node (node (lf 10847144912193109426215) (lf 138550143057966) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 1581121) (lf 138003205521488) (lf 1581121) (lf 1581121)) (lf 7986798631) (lf 3309863))) (node (node (node (lf 1155205) (lf 3449251) (lf 1155205) (lf 1155205)) (node (lf 1062952877763625100) (lf 1130537656016338952) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12322848423588385046542) (lf 738667307924226060) (lf 12322848423588385046542) (lf 12322848423588385046542)) (lf 7449960495)) (node (node (lf 3154239499) (lf 112162400469046) (lf 3154239499) (lf 3154239499)) (node (lf 134702859493557) (lf 1130533258775068692) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798002144061571270) (lf 6789149506826970382372) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1135041812513849524)) (node (node (lf 33537050976269) (lf 105564391079976) (lf 33537050976269) (lf 33537050976269)) (node (lf 2056381) (lf 101165472088112) (lf 2056381) (lf 2056381)) (node (lf 17114603743) (lf 1062977062656868400) (lf 17114603743) (lf 17114603743)) (lf 3187075)) (node (node (lf 1035927981531652230) (lf 138550679928886) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 125358554317000) (lf 1130534362850115672) (lf 125358554317000) (lf 125358554317000)) (lf 13282160193960349040712) (lf 3178809))) (node (node (node (lf 10134560903) (lf 105563585773596) (lf 10134560903) (lf 10134560903)) (node (lf 131403384938639) (lf 85221547048972) (lf 131403384938639) (lf 131403384938639)) (node (lf 16309215443) (lf 9076861010750892507148) (lf 16309215443) (lf 16309215443)) (lf 62129856946281)) (node (node (lf 1543675923) (lf 1638472) (lf 1543675923) (lf 1543675923)) (node (lf 30239992635415) (lf 1130522263792844822) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008925627905638600) (lf 7305739405685070168100) (lf 1008925627905638600) (lf 1008925627905638600)) (lf 135805189939383)) (node (node (lf 105014031999119) (lf 9372026945722454507560) (lf 105014031999119) (lf 105014031999119)) (node (lf 4094074925) (lf 138005084799024) (lf 4094074925) (lf 4094074925)) (node (lf 1925349) (lf 8560262136579375169606) (lf 1925349) (lf 1925349)) (lf 3326217)) (node (node (lf 57728185999397) (lf 116561923440716) (lf 57728185999397) (lf 57728185999397)) (node (lf 1035945575462789254) (lf 1130538762238869612) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1049465172316979368) (lf 3293511))) (node (node (node (lf 1188989886728839172) (lf 117659019165736) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11215908654132681343016) (lf 1130494775464869902) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14564368533) (lf 891790796914212878) (lf 14564368533) (lf 14564368533)) (lf 7584161841)) (node (node (lf 954862087519248530) (lf 7379472334386467536924) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968320663) (lf 891802894427799588) (lf 135801968320663) (lf 135801968320663)) (node (lf 1728715) (lf 1098968476817162276) (lf 1728715) (lf 1728715)) (lf 8389566573)) (node (node (lf 10773348927599370608644) (lf 112161729380396) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 4362592311) (lf 1130538758749208632) (lf 4362592311) (lf 4362592311)) (node (lf 15638241445) (lf 9076861061328427384936) (lf 15638241445) (lf 15638241445)) (lf 3522845)) (node (node (lf 828755251310133384) (lf 137997836312584) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 128107668906183) (lf 7305649318299359805448) (lf 128107668906183) (lf 128107668906183)) (lf 62129722466349) (lf 3391835)))) (node (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 1130512367248523272) (lf 59926672416781) (lf 59926672416781)) (node (lf 15906611405) (lf 8560181037701221892104) (lf 15906611405) (lf 15906611405)) (lf 130307497500845)) (node (node (lf 9887797121270128132100) (lf 1425454) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 64325255864357) (lf 1130494775867523092) (lf 64325255864357) (lf 64325255864357)) (node (lf 119311441748119) (lf 738672807629848598) (lf 119311441748119) (lf 119311441748119)) (lf 68727329300533)) (node (node (lf 963870386419851410) (lf 7379472340983537303592) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 106115288703145) (lf 137999850012710) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353237) (lf 101160438923312) (lf 16980353237) (lf 16980353237)) (lf 8523849825)) (node (node (lf 100617059377319) (lf 7896071253637961613364) (lf 100617059377319) (lf 100617059377319)) (node (lf 11806208975238779568176) (lf 138004547862608) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15638257863) (lf 3359023))) (node (node (node (lf 1105927) (lf 3416479) (lf 1105927) (lf 1105927)) (node (lf 26941189316623) (lf 698139315498287116) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 7969732107153134878732) (lf 6510223437) (lf 6510223437)) (lf 132507192090799)) (node (node (lf 10671480971) (lf 1490998) (lf 10671480971) (lf 10671480971)) (node (lf 134702859460773) (lf 1130538756333289492) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061472918) (lf 8560036937906308562980) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 65428660084791)) (node (node (lf 10537312397) (lf 9371846801737359360040) (lf 10537312397) (lf 10537312397)) (node (lf 2056383) (lf 138001997414448) (lf 2056383) (lf 2056383)) (node (lf 17114587295) (lf 8560181064089500958776) (lf 17114587295) (lf 17114587295)) (lf 3285391)) (node (node (lf 22542605918217) (lf 112163071557696) (lf 22542605918217) (lf 22542605918217)) (node (lf 125358554316932) (lf 1071984265065775208) (lf 125358554316932) (lf 125358554316932)) (lf 13282160193960348811304) (lf 3391803))) (node (node (node (lf 11208351879) (lf 138548935098396) (lf 11208351879) (lf 11208351879)) (node (lf 1071952929991475342) (lf 1062934733606715404) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1744981) (lf 738668407435853838) (lf 1744981) (lf 1744981)) (lf 62129856913489)) (node (node (lf 14161207443) (lf 1736788) (lf 14161207443) (lf 14161207443)) (node (lf 93696104730989123407855638) (lf 1071941933532561430) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123159866671304) (lf 8707691955289546227748) (lf 123159866671304) (lf 123159866671304)) (lf 1112522164304265398)) (node (node (lf 1843359) (lf 6641611587432091074604) (lf 1843359) (lf 1843359)) (node (lf 8389107741) (lf 1130512370469748792) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 9076861042636729712710) (lf 1990891) (lf 1990891)) (lf 3211535)) (node (node (lf 57727649128457) (lf 123159530176596) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729796874311) (lf 1130538762373087342) (lf 57729796874311) (lf 57729796874311)) (lf 7449976939) (lf 3408207))) (node (node (node (lf 13490004101) (lf 98967589650476) (lf 13490004101) (lf 13490004101)) (node (lf 3691421747) (lf 1130504671069667342) (lf 3691421747) (lf 3691421747)) (node (lf 16443416725) (lf 9076861011850404134926) (lf 16443416725) (lf 16443416725)) (lf 132507124990184)) (node (node (lf 1237015) (lf 117658213859356) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 90168208523300) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1663131) (lf 8707908128071660404772) (lf 1663131) (lf 1663131)) (lf 1139548161054703836)) (node (node (lf 125906229469349) (lf 138550008840236) (lf 125906229469349) (lf 125906229469349)) (node (lf 4228309039) (lf 1130522267014070342) (lf 4228309039) (lf 4228309039)) (lf 2007269) (lf 3473695)) (node (node (lf 1044936279962452104) (lf 698134917183275016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14564270217) (lf 747672308155727880) (lf 14564270217) (lf 14564270217)) (lf 110016382146554406048989228) (lf 3318163))))) (node (node (node (node (node (lf 90119) (lf 3195235) (lf 90119) (lf 90119)) (node (lf 11611234443) (lf 698140414741495816) (lf 11611234443) (lf 11611234443)) (node (lf 630859) (lf 828737101985349640) (lf 630859) (lf 630859)) (lf 139104127639757)) (node (node (lf 5033271307) (lf 116559775957036) (lf 5033271307) (lf 5033271307)) (node (lf 12148170899) (lf 972862741193359374) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 8560027921910960783380) (lf 48934106488855) (lf 48934106488855)) (lf 1990771)) (node (node (lf 10256777031044682629126) (lf 94568603549726) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 31339772813353) (lf 1062939682415673380) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510321693) (lf 91264834207782) (lf 6510321693) (lf 6510321693)) (lf 2089087)) (node (node (lf 1026915284316102788) (lf 9371765740242601426990) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 12953575599) (lf 1071965573368102982) (lf 12953575599) (lf 12953575599)) (lf 7986815079) (lf 3227941))) (node (node (node (lf 2483200005) (lf 3342709) (lf 2483200005) (lf 2483200005)) (node (lf 130303739125925) (lf 1044920334828765192) (lf 130303739125925) (lf 130303739125925)) (node (lf 6376005703) (lf 8560262102494514708488) (lf 6376005703) (lf 6376005703)) (lf 9298240007368015970476)) (node (node (lf 13758472325) (lf 116560312827956) (lf 13758472325) (lf 13758472325)) (node (lf 93091568025198314593337364) (lf 1130512368053829652) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 1098960780235505686) (lf 119311441649815) (lf 119311441649815)) (lf 139104664576181)) (node (node (lf 237595) (lf 7379481348182792060968) (lf 237595) (lf 237595)) (node (lf 516147) (lf 1062940781927301158) (lf 516147) (lf 516147)) (node (lf 8523620447) (lf 972886377069330480) (lf 8523620447) (lf 8523620447)) (lf 8389533793)) (node (node (lf 100617059360903) (lf 138550545711156) (lf 100617059360903) (lf 100617059360903)) (node (lf 13758963845) (lf 135250333057104) (lf 13758963845) (lf 13758963845)) (lf 16577781959) (lf 3178801))) (node (node (node (lf 1543626759) (lf 3244417) (lf 1543626759) (lf 1543626759)) (node (lf 61026049777679) (lf 1130494775330652172) (lf 61026049777679) (lf 61026049777679)) (node (lf 53331750395977) (lf 972854491231944716) (lf 53331750395977) (lf 53331750395977)) (lf 140203773452463)) (node (node (lf 783713206178758790) (lf 123158187999296) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 137998776008726) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937160) (lf 90165322580004) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 113039213249465437307715638)) (node (node (lf 8117414155484147122316) (lf 116559507521576) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 2056363) (lf 127553751547952) (lf 2056363) (lf 2056363)) (node (lf 15101305049) (lf 1044936275599687736) (lf 15101305049) (lf 15101305049)) (lf 3514795)) (node (node (lf 31338833174537) (lf 138551351017536) (lf 31338833174537) (lf 31338833174537)) (node (lf 12027736550504451858438) (lf 1130538761970434152) (lf 12027736550504451858438) (lf 12027736550504451858438)) (lf 132506789388489) (lf 3350935))) (node (node (node (lf 7305658333200028598407) (lf 109961766567966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 35737416622125) (lf 1130538755796418572) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368595) (lf 8560027918612425900046) (lf 14564368595) (lf 14564368595)) (lf 7584194665)) (node (node (lf 10182981059645083369476) (lf 1966192) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 747687708499165220) (lf 105015777091735) (lf 105015777091735)) (node (lf 1810635) (lf 8781541981979301953572) (lf 1810635) (lf 1810635)) (lf 1040507)) (node (node (lf 123158188507292) (lf 9371756731943835041836) (lf 123158188507292) (lf 123158188507292)) (node (lf 12685058221) (lf 1044936279022436408) (lf 12685058221) (lf 12685058221)) (node (lf 7047258149) (lf 1108013059601662032) (lf 7047258149) (lf 7047258149)) (lf 3277079)) (node (node (lf 101716168335497) (lf 139652339056726) (lf 101716168335497) (lf 101716168335497)) (node (lf 57730333810761) (lf 6789041405042750504968) (lf 57730333810761) (lf 57730333810761)) (lf 15906726059) (lf 3342673)))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 1138821) (lf 1138821)) (node (lf 1053937981860438154) (lf 747682759421771784) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1679437) (lf 1062924286098276360) (lf 1679437) (lf 1679437)) (lf 132507057823949)) (node (node (lf 11476787339) (lf 98967723868206) (lf 11476787339) (lf 11476787339)) (node (lf 16308920467) (lf 1071941932995690510) (lf 16308920467) (lf 16308920467)) (node (lf 65427317907527) (lf 1062930883168305172) (lf 65427317907527) (lf 65427317907527)) (lf 16443662515)) (node (node (lf 118209782145171) (lf 109961766567966) (lf 118209782145171) (lf 118209782145171)) (node (lf 11511056563710617616424) (lf 91269867372582) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 8389369933) (lf 7969885243834116915238) (lf 8389369933) (lf 8389369933)) (lf 140204310388927)) (node (node (lf 30239724216359) (lf 8855392014166615818286) (lf 30239724216359) (lf 30239724216359)) (node (lf 12819226783) (lf 1107994370387132486) (lf 12819226783) (lf 12819226783)) (lf 7449927751) (lf 3211559))) (node (node (node (lf 1122437) (lf 3277175) (lf 1122437) (lf 1122437)) (node (lf 1062944631225090188) (lf 1071941932593037320) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 7449747471) (lf 9003074032256896827400) (lf 7449747471) (lf 7449747471)) (lf 8523751535)) (node (node (lf 1171471) (lf 138550545711156) (lf 1171471) (lf 1171471)) (node (lf 134702322573477) (lf 1044920335634071572) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804653068487) (lf 8707908120375079010326) (lf 135804653068487) (lf 135804653068487)) (lf 139104664330421)) (node (node (lf 1269907) (lf 98967321215016) (lf 1269907) (lf 1269907)) (node (lf 1548467) (lf 1130537658029604902) (lf 1548467) (lf 1548467)) (node (lf 778271) (lf 130849266335792) (lf 778271) (lf 778271)) (lf 1729451534465237088)) (node (node (lf 1035927981531660455) (lf 9371846809433940754486) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 15369674957) (lf 1062968269717995608) (lf 15369674957) (lf 15369674957)) (lf 1908841) (lf 3424565))) (node (node (node (lf 4764917767) (lf 95667980976156) (lf 4764917767) (lf 4764917767)) (node (lf 131403384971431) (lf 1130504670935449612) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430150867) (lf 1062926485121794060) (lf 14430150867) (lf 14430150867)) (lf 1144046262788341934)) (node (node (lf 1155209) (lf 139650862661696) (lf 1155209) (lf 1155209)) (node (lf 31339772698647) (lf 891797948437413910) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311441764553) (lf 1071946878650023972) (lf 119311441764553) (lf 119311441764553)) (lf 140204310323415)) (node (node (lf 86441664369572064459407374) (lf 123156577386536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362575917) (lf 130852286480432) (lf 4362575917) (lf 4362575917)) (node (lf 876647) (lf 972886377069412422) (lf 876647) (lf 876647)) (lf 3227913)) (node (node (lf 26940786647049) (lf 131954818023496) (lf 26940786647049) (lf 26940786647049)) (node (lf 126458200129735) (lf 1108015258624950299) (lf 126458200129735) (lf 126458200129735)) (lf 1080992019110461640) (lf 3162439))) (node (node (node (lf 9740205152082650513412) (lf 98967321215016) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 35737416605737) (lf 738675560569667598) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832836821) (lf 9076536752677232869390) (lf 14832836821) (lf 14832836821)) (lf 7584194609)) (node (node (lf 117110136283269) (lf 139654889193596) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418983) (lf 828752501791981604) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827019) (lf 1044925280483409956) (lf 1827019) (lf 1827019)) (lf 2056435)) (node (node (lf 10773132750418941878276) (lf 7822320301741961707564) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 16980091037) (lf 1071957876786708536) (lf 16980091037) (lf 16980091037)) (node (lf 15906709733) (lf 1108016358136594512) (lf 15906709733) (lf 15906709733)) (lf 3440925)) (node (node (lf 128105521160357) (lf 138554572243056) (lf 128105521160357) (lf 128105521160357)) (node (lf 14564270279) (lf 6125057697579801018376) (lf 14564270279) (lf 14564270279)) (lf 1941613) (lf 3277145)))) (node (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 26941055082509) (lf 828747552714588168) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480331) (lf 8707691939896383438856) (lf 15906480331) (lf 15906480331)) (lf 132507057627309)) (node (node (lf 42333143932939) (lf 112161863598126) (lf 42333143932939) (lf 42333143932939)) (node (lf 31339638579221) (lf 1130485979774369812) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511405016791359471638) (lf 738672805482364950) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2007157)) (node (node (lf 118209782145159) (lf 139648580960286) (lf 118209782145159) (lf 118209782145159)) (node (lf 106115288719541) (lf 891803996086911014) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305037) (lf 8707908129171172032550) (lf 15101305037) (lf 15101305037)) (lf 1148555359906676926)) (node (node (lf 10847144907794660253702) (lf 139649654702126) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 35738222010417) (lf 127553751547984) (lf 35738222010417) (lf 35738222010417)) (lf 6912794663) (lf 3326247))) (node (node (node (lf 11074183301) (lf 3187075) (lf 11074183301) (lf 11074183301)) (node (lf 1433647) (lf 1107970729612066824) (lf 1433647) (lf 1433647)) (node (lf 12322920488879407054862) (lf 6789140486433576091660) (lf 12322920488879407054862) (lf 12322920488879407054862)) (lf 69826438291503)) (node (node (lf 25840603750407) (lf 116560447045686) (lf 25840603750407) (lf 25840603750407)) (node (lf 101716973625493) (lf 1071941933398343700) (lf 101716973625493) (lf 101716973625493)) (node (lf 8191327264458147414166) (lf 7305658340891777351716) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1103514964915290292)) (node (node (lf 10478164998020038606868) (lf 7896107275837910876200) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 1564851) (lf 101163324604464) (lf 1564851) (lf 1564851)) (node (lf 15101321375) (lf 1108015258624950320) (lf 15101321375) (lf 15101321375)) (lf 3195139)) (node (node (lf 1384489) (lf 139650191573046) (lf 1384489) (lf 1384489)) (node (lf 116561924391044) (lf 1130538760896692312) (lf 116561924391044) (lf 116561924391044)) (lf 13282160193960349040680) (lf 3277113))) (node (node (node (lf 11208302727) (lf 112160655638556) (lf 11208302727) (lf 11208302727)) (node (lf 131404458745999) (lf 972862741059141644) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134419) (lf 6051198666989325418510) (lf 14430134419) (lf 14430134419)) (lf 62129856946257)) (node (node (lf 10134659219) (lf 138551887888456) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 1044920335768289302) (lf 34638307581975) (lf 34638307581975)) (node (lf 123159866687700) (lf 828752496758816804) (lf 123159866687700) (lf 123159866687700)) (lf 1144050111280365782)) (node (node (lf 8191210140077751713934) (lf 138549740404776) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4094074909) (lf 135250333057072) (lf 4094074909) (lf 4094074909)) (node (lf 1990885) (lf 8707836089169320017990) (lf 1990885) (lf 1990885)) (lf 3195149)) (node (node (lf 57727112224777) (lf 131955086458956) (lf 57727112224777) (lf 57727112224777)) (node (lf 126458200121478) (lf 1099009161364930670) (lf 126458200121478) (lf 126458200121478)) (lf 1080992019110232232) (lf 3342663))) (node (node (node (lf 11342520455) (lf 131952670539816) (lf 11342520455) (lf 11342520455)) (node (lf 11216124826914795126824) (lf 85221681004558) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 134704738771093) (lf 7969885230639977381902) (lf 134704738771093) (lf 134704738771093)) (lf 62129454063665)) (node (node (lf 954862087049461892) (lf 7379481341585722294300) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 1130512369127571492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 2056403) (lf 1107975676206120996) (lf 2056403) (lf 2056403)) (lf 8389566557)) (node (node (lf 99517413531813) (lf 117659287601196) (lf 99517413531813) (lf 99517413531813)) (node (lf 4362592303) (lf 108862053679174) (lf 4362592303) (lf 4362592303)) (node (lf 16443613413) (lf 9076870068527682142312) (lf 16443613413) (lf 16443613413)) (lf 3359007)) (node (node (lf 1044936279962468516) (lf 85221278965768) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 119310502125705) (lf 738665111048454152) (lf 119310502125705) (lf 119310502125705)) (lf 59930162339885) (lf 3473755)))) (node (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 59926403915789) (lf 85221278613512) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832738445) (lf 8707754990291166740488) (lf 14832738445) (lf 14832738445)) (lf 139104127393965)) (node (node (lf 9887797121271134789636) (lf 138550143057966) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64325255864341) (lf 85222083657748) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610110881991) (lf 7969732112650693017622) (lf 122610110881991) (lf 122610110881991)) (lf 68727329169461)) (node (node (lf 963870385950048390) (lf 7527046293573482151976) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105565532897460) (lf 972868789379727398) (lf 105565532897460) (lf 105565532897460)) (node (lf 16980353229) (lf 1044936275599491120) (lf 16980353229) (lf 16980353229)) (lf 8523849793)) (node (node (lf 96218610196615) (lf 105565196386356) (lf 96218610196615) (lf 96218610196615)) (node (lf 12953559225) (lf 130852286480464) (lf 12953559225) (lf 12953559225)) (lf 15638257831) (lf 3408175))) (node (node (node (lf 1006706695) (lf 3359103) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 1130484879725854732) (lf 61026184060967) (lf 61026184060967)) (node (lf 7583965261) (lf 8560027917512914272268) (lf 7583965261) (lf 7583965261)) (lf 140203907735783)) (node (node (lf 11745222795) (lf 109964048269376) (lf 11745222795) (lf 11745222795)) (node (lf 134702322458773) (lf 738675561106538518) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798001593970114710) (lf 8707610890496253411364) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 69826975031351)) (node (node (lf 12684861589) (lf 8855355982071061905448) (lf 12684861589) (lf 12684861589)) (node (lf 1466539) (lf 10402529328) (lf 1466539) (lf 1466539)) (node (lf 1843297) (lf 8707755016679445807160) (lf 1843297) (lf 1843297)) (lf 3293443)) (node (node (lf 57727112241189) (lf 116561118134336) (lf 57727112241189) (lf 57727112241189)) (node (lf 1630279) (lf 1130534363923857512) (lf 1630279) (lf 1630279)) (lf 13282160193960214593576) (lf 3473723))) (node (node (node (lf 13355835527) (lf 92369580261406) (lf 13355835527) (lf 13355835527)) (node (lf 1071961176664260750) (lf 1071941932861472780) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 64327135158293) (lf 6789140487533087719438) (lf 64327135158293) (lf 64327135158293)) (lf 62129856913457)) (node (node (lf 7748434236364146507923) (lf 138552693194836) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104703966975552176150) (lf 1130534358420930582) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 778323) (lf 891802891542118436) (lf 778323) (lf 778323)) (lf 1144050110474928310)) (node (node (lf 1581213) (lf 7527055302971760164908) (lf 1581213) (lf 1581213)) (node (lf 95509714830349899516968988) (lf 101165472284728) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 133056612319460) (lf 1044953867785797712) (lf 133056612319460) (lf 133056612319460)) (lf 3244303)) (node (node (lf 57728185999369) (lf 131955623329876) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453641) (lf 1130538762775740532) (lf 44535120453641) (lf 44535120453641)) (lf 7315742795) (lf 3440975))) (node (node (node (lf 13490266249) (lf 100067101294636) (lf 13490266249) (lf 13490266249)) (node (lf 3557187603) (lf 891797947900542990) (lf 3557187603) (lf 3557187603)) (node (lf 9003002018649834406036) (lf 6125057704176870785044) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 132507124990184)) (node (node (lf 30238650327059) (lf 6420223629252828135454) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651826838) (lf 137999715794980) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956932425629850) (lf 8781695104366632828964) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 1139548161054703804)) (node (node (lf 99517413499013) (lf 139649520484396) (lf 99517413499013) (lf 99517413499013)) (node (lf 4228309023) (lf 1044943975603830854) (lf 4228309023) (lf 4228309023)) (lf 16443547813) (lf 3490079)) (node (node (lf 1400875) (lf 698136016694919176) (lf 1400875) (lf 1400875)) (node (lf 15638012041) (lf 6789149491433807593480) (lf 15638012041) (lf 15638012041)) (lf 110016824881924623227781164) (lf 3375457))))))
set_option maxRecDepth 524288 in
private def p28989 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x318c337839b04f608740658c3a9d931574343864b0aa217746794ec399da337c2cf8ec303d237fc0d98c9d05d63b1e24384bb12953b0e66f804519da335c03987550f8e1f5c7628cf70ea61ff43d687b90b3e3b0c6318ec7193a0bd40da823704aa331c6798659019609dc10e8c3a9d8f318c7628cf7090e0f1c2c78cf304aa396466382cd07360c4a761ccdf008a33b466b80730eaa1f1c3eb8ec519ee1fcc2cf8069015e3b0c64e82f5036606d435a8ec701a100c609e80311c293b1e17a859f0ae600d41dd83b908ba146c05184c70032120406b80dd1ba611fa762c593090a0f1a761c0af19be011467680730e9620dc3b287550f8e1fcc0348487098e117466b859f0ae6034466f8ced090e00d41dd83bd014600640698109059a06cc35a81b49d373a6c3cb4ec1859e0a7c3da8e749d7f00342be847307753af600680151d7711d40794eb98ffa1e5275bc5630b753ad62d086e11d6715743284eb18946127427f4eaf9c3e202a001c0611972018c66f859700b6318c0018001047a3a140cb81490f2e1f1c3eb83c70902121408e82ed19ed3ab60db83d900e53aa611f81968d6b06840ce81b7080615cc2e68bf707b20fc41fd8cdf19da1ad46798cdf0b1e01147548eab9c960f1a754ccdf0902121c64e843118c63a9e0a8811c9d4b0a7c07346b597ee33b40228cc715fe2bec127825300e61d543a987c70ffa1f5c3dc8ea7090e121464e8cf71d4a1a2c3498cf506960e6c18a8293053e321401c813f0d693a9e1e3859319ee3a946cf86c911c13a9636c86450abd12f61f98e26897712ec27684bc9d4701946df4ea18d1615f42af4e9f8afa11cc7144e9d85b239d274dc7c7102a16da74cc021003a30ea74bc59309260f1a74ace6d008a204c0388e938ffa1d4a748c05501010bfe2d3805907a90bf617e833705fd3a3e2b885d49d1b011c042800a9d1708dc3264e8985a207240cc8e879c6616f2742c23d032e02ec741c791105a1d7a740c4a707a939fe008800d023139f6006811a9cf7071c73cc1971cef38fc0384e758b1601340cc4e7381aa0b3c0cc8e7182121e4c737c8210ecd0b2e02f83d2858f0b2c19782c68fd701943f5482b894a0f3a35cc5510d82201c41c882a824313a4271838d0e290476090801502390c2e18588ac860f0c1c18588b08d6b035c078462b8d72155c35a46278c561554313479b90461e6a736c5890b7539ae2c0818a9cd311b427f4e6787160bda732c0d70235379e6f383149cc71f1c40a4e61804a087c0b84e5f81ae03da72ec0d70112006272dc68b0d6d1b6e36d855b0dbd34be6968d2f0caa34aa72cc5a90369395e28a851707791f0e19587cd0f851ec641a87b09cab114434a4e539c9e1f42728c80d1c9f20e44124e4d840e0062725ce2d00e5392616881989c8f01441e34e45850a0d2a721c03901e539062d2855e9c7f193c3a54e3d83ce169402b81b09c7701bc3c2c78510721d3271cc80f0f5720b43d54e378b7238d60cb8e338c9e202a718c8370f4d38be0378e2d8f9e20dc3a54e2b87d60f7450e4e2987fa389e01783ba9c4b157c377869109fd388e1fd85ce9c4316642e84e1f906e1f3a70ec2590c95386e377868d09fd386614d85671c2f009c0b947b586221e3441b87b48d5f1abc3804e1581ae03ca209c4070a06104a38bc53d07261c5a709c6ed0a721b4c38a4e1182520e0405c814c9c1f1aac352855e9c1b178c7044e0b8dda0e2438b4495892a1d0c3bd47038a3e1c0a704c6eb0e021c0c34585770abd03d607a801101f5381e016857f057207b40c44e0580720eda39cc00b0e721cda701c3910e3138062b983b49bff0ba40f481b29bfb197c2c285bc9bf7159c0b84df9871a369a23cc4a507a911ae235847909fd37de2c2865b0b7937d6362854d0b7537ce146834a9be3146c2114def807203da6f6c4a707ad37ae1b5836d03151cf639e87ef098d37a606b811e8e331bb438c4de790221ede41087b69bcb00ec00c42bd855e0af41a54de388ba131a6f0c3f11b9d377e2bc841d0779377641c8760951f2a4454784fe9bb737544064dd98b0200ec1dc4dd78b460f5a6eac8390f09374e34586dc9ba30a4c18f4dcf8b3a0f4a6e6c1310125372e41087ee9b6f0e1c1d047779b6e1dda6e4c7450ef9371e29c8dc58dda1c5a6e1c5e30c91370637681b50b4a16a438c4dbf8b560f4a6dec5a9036536ee349855e9b73035c08c4db790821ffa6dac20504bd36ce2d583d69b6316ac0da4759905a1d623edc8410fb51d8e4108762903f20b440f4daf8d161ac2423c82d108d36b628c836b1b571bac38147eb8b5606ca3a2c7450fc11d0e3a187ea9b531ebc41a876e9b4f1bb43894da58bc6188a6d1c20504b536862cd85ce8bb3154c36c45d78bae154c2ec4d9f8ab615743244d9d8aa615543244d9b8b421b62131c301067e098a6ccc2050461365e20584fe9b2b1bac1b6861f0e09364e3e5876d907a1db26c8c17706ce08aa6c7c2a91b11363603183d29b170a146c4c20506ce0d2a402c1270a2604da3d2c57d0775193e41b878c8c9b19342ac864e8e931d243d247358e6a20142a847a190461e823cec8410f39361e06b80189b0b113c23f483b907a20ea6c1c7c91b0321043bb4845908a1dfe401877e907f210441f477386ce08b23a3c7470ee535fe222843d13ad35f62f6834509fd) (q (ReplayFast.packedGroup 6 0x11476242f38a963b9c187869d08ee3b9c187859d0e26335c66380010ea61ff43dc87ad05e51b0e347834a88ef152c773830f08ee1a7665c80431ddd11de187859d198e3bac18780010ea61ff43d687b90b3a0bce1798ed51dda0c4e11b81b5059a0c4a179c561061e167477142ef85de0bcc1a5430f8a96337c022830f0b3e16642cd8cb919e6392c36f806f0ea61ff43ca8ee5032d0c3e66f830f1c96011477386df00de11dc65c869d198d11de67b80450dbe01bc3aa87c70fae3a5c64e8dff19ae1d4c3fe87ad1066152c77385610a9a331c711867b1dda33cc11b8639036a0b34361430f99be3b9c2b0830f08ee32e40228cc700021a762a587530ffa1e540cb8237047e33cc2c7c67b1d5511de7758ced19be0114034858e861f011477385610a961b7c037874d0eaa1d4c3a588390f8e1ff441b87370fae21243ca87b90f5a1d941e38481061e32e40cb8ed71c450c3e7758561061e17440d886531daa08dc13c8cc6861f1b7c2b08cc708ee33d471186530cf63b547768cf3046e18e40da8731059a1a7418744778ac21a2c36e82cd033a0bd464e8ed101aa321423b86b71e0f0a4c77bc39b06193b9e6f08ee69deb1d440004ee799be3b9c2cd8e4b07f62352773c04519e215a467a854b1dea33b400087550f8e1f5c7628cf70d16152c3aa87530f8e1ff43eb8795078e3b0c24084871dce32e277ac0450dbe0fec239806f0eaa1f1c3eb83c70902136205accef1dee02d22c9c5931de93c163e38832900f20e44038550905320dc4144ef79dee06dc7814eff9dfe06ca781c59d07e23c062b985d49dff0bac7798cd69def337c0db8ef319ae3bdc77eccb91df7070c6634ef988fa0aec35b4ef5808a121c77a83c69def01142cf8dff0366327416682eb19ee3a5c2498ef58f9e1f4c41b88210e961d9c036800502113b6e23a85731db53bce0ec8cc6816b33bc6f080b49de308f46634eef80e61d4c3fe8795032e3b5c11b859d198e08fc7558cf28e2733dc2b78aff03d206cc2e882e50cf61c4a724c5951c9101d62f18624800301cc00080749dd7335c0f48ee985d606ca771c3f10b9d1ad6149863587360c5205ac0b519de1ad431a8cb89daf19ec7728cf29d57178c325463599be165c022856f1dae335c31a801b003e3a6436f8c8519da392c21083bd08ba3b8c7558481090e37a464e4ee3808a0b341768ed9193a1e5c24387c71dc518d62cb804500de1d343aa875310721f1c3fe88070fae1e541e38ed9032e08dc7748cf70d7a15442ed863519e619ec2cc864a9dd3165c0cb82371dd13b5e66f8597008a3b3464e8ed7003e321406b80730eaa1d4c3e387fd0fae1e541e38ed909020b3408f4ed78b2e0114037874d0eaa1d4c41c87c70ffa201c3eb87951db2065c16882371dd51ad6677859f016a15bc57f86b519ae07a40d985d105d60b9433d8cf70e271c4c679870912b11ad6677859f19be011405a856f00d23b5c676858f80e61d543a987c70ffa1f5c3d6858f036606d435a8237198e3bb42e7458f9d8a33dc2cf856f05ea327424383c70b1e33cc33d85e31c4206743254ed799de167c05a8cdf008a15bc36f806f0ea61ff43d68ed7059a06d411b8cc71c463bb632984909daf337c02286df00de1d4c3fe87b91dad3bae67b8ee98b363b0c2ae86870aa218d4679867b0c953b9e36e82f5193902d66778de101693b9611f8cc69dc71fcc2634ee18eda1de276fc59d07e20f5276ec59505b20662756c6870d1233d42b886b6816b33c46778cdf016a3ab276dc0390bbd3b662cb81989d93167c6ff40b5808a1b7c03787550f8e1f5c05a8cb91d9233dc74b8c9d1db2167c6ff8cd7008a1b7c03787530ffa1ee4166831310f206741368cc69db302d465c859f008a1b7c03787550f8e1f5c7648cf71d2e32746ff8cd7036a08dc66380450dbe01bc3a987fd0f5a1f82764c0b51972011436f806f0ea61ff43d687b91d920b341758cd71daf0c4c76ac39b198d09b646a889d0b9a09b44734ed1820a002c0a480830166031c6314ec98b3e06cc0da81e9046e331c66b87e18cde12461cd8278816b011436f806f0ea61ff43ca87550f8e1f5c2cb80b519ee3a5c0cc8c9d059a124236fc01b003e1b7a248ccf70b2e2bfc3a687550ea620e43e387fd100e1f5c3ca83c70332065c24086bd046e04742a885db0bba33cc2cc8651072614f438a40b58b2e011405a8c9d00e61d4c24887fd059a1e540cc46df990a11d42b985df87f60eea248c59b0b2e2bf457c874d0eaa1d4c76488390f8e1ff43298cc7100e20943eb88490f2a0f1c7618199032e120424886870d160b5416b823d047208fc36f855119ea1c1c2ef84370fc21bd441186a10e621efc1a6832a9d9b0b3c76640b58b2e01142548ed105da047408f80d301ae321400f806f0e9a1d4c41c87fd0e6e1e540058197016a3b4e0a88c629d9b0664766878c9da3063403481f510f13b2e11e81969d87165c0cc83c7059a120436e4ead99da337c0228cf11d8632e42cb8ecb1d5a32742438eaa9d5b337c7618cb91c963ab443c4ecf846e031a756c2ed11aa166c02285cd1d5a3b262cb874d0eaa1d4c41c87c70ffa201c3eb8795078e065c24082371d921b72725ccdf19da011467b8e4b1d893b3641b874b00e53b2e66f8cf11d8632e42cb804519ae01cc3a987fd0f2a1eb40cb8cc7047a) (ReplayFast.packedGroup 6 0x21c10e827b072a0e6418f832b05261ef4073883d08ba1f7426c8481020e14bc21b45fb99e22bec1dc83bb081e119c2398cf50dea15a42fd80190bb636ec06f470d8e1a1b6a189c31319bd3b0e01580809d4b11cc26c48bf8f1a20dc3a5806a862733bc2b98312904f1e5c35187c7104d1ee60a8811a86270c4c65c8cd7198e07042cb805100060f6467787b918c608f40cb878d106e1e9c77685cf1083166445f47b986261ee43f7ccb919ae331c0e0805100060f64677806903ea175c2b986530baa16642cd8cf319ee08fc72483c58f1a20dc3d384908627000c3f78ced078a0c4a3f7c00319de0f8c7758bf680e7331c6778cd700060f6403486df03b201ac2b9874d10721d8403983bb0f7700d40684313998e33bc2b983128f7303345fb431399de000c1ec859f0baa07ac5fb86df0b9e194c0db8cd700d61d4c3fe87b90f5a0e6c18982788e7f21043dd832a81271d9c410875080e7117423a8473190a33d406a8ea4800733bc049800300be318c02c8bf700ca32e401e800d198e01cc67681c3047a15cc000874d0eaa1d4c41c87c70ffa20743f987950f5a164c2a7854b0b2233cc1f883b90d3a0eec20786530cf6117413c8cf10bf61cac2654073998e0fd42ce81c300e61d4c3fe87950b2616544158cf68d3b167434e41a3838e3b320cdc23d0002019e71f81928007024c6778cdf0346000c02b8cb900a6318c663823d007a015464e859703e6019c6768487078e1f543fe879503360b6467b80b38b363b9a033c0571972014c6318cc7047a00f402a8c9d0b2e07cc20080cf1876019c6428f0b03360b34191815f1d79019e06a80230e7d000e677809319be02cc65c859717ee068c0338cc700b6318c01e81c30b261e3441b874b00de1b7c0018cec8b27070c76540678166327466f8cb90b2e00f40338ced090e0f1c3e788370e96331c5fb81c300010aae34586d680cf2fdc36f80b300ce327466f8cb90b2e00f403687550ea61f1c3fe87d70f2a0f1c1558efb007a3b6408180c110bd0aae01e8c9d19be3a5c67b859b016632e42cb83c700ce06dc76c81971d86331c08182370aba08fc679864b0b9a030443340b397ee018464e87ef19da017463181a303d2167c66f803d090e2bfc57d80b3190a164c1908323035e0aac15983870696093c45fc43119e5164e16682eb0b2633da3f7c1a30dbe01746318061193a07a42cf8cdf007a2bfc57d806d0eaa1f1c3eb8e97086233dc67982eb06420c8c0d78361070e093c1a582ab0512321436e84810167007c06a80b300d9068e66f81a300ae015403c8cb919ae327416788bf1dfd068e66b8cdf007a2fdc78e8ced034632e40e3826d193a016c6318cdf0b2e2fdc01e80010ea61ff43ca8ef1032d09b62438f1a8347337c5fb8f1d19da018464e848719ae003400a81a3003e3a64642813d01e6117426387ef198e20840ec8ef48347337c5fb8f1d19da018464e848700ba318c66b803d00da02cc0d18bf7198e076443c41a380c232740d1819f198e22f413680ff11963c860ad88689e3b335c01e8f1d00c2016c65c8c630dbe165c7904f1d8dbe335c01e8c9d1e3a32e464e800d002a3c8c23a80f307f63c92794c56f1e4f178c33d86249e4b058426e4f238dbe00f4036803d0e9a1d543a588390f8e20dc39b87d70eca3a5c67b83fb1e4502ce3a588370eca1d3441c8737020e02cc0054f23990a035402e8c630b3e00f4451800b1d1e1a2c0d1819f0dba225424080b1020d3c867788e7a9e3f15743254f1b838e3c6a78ec1c700e238fc05a4f1b8b2e37fc05ac2cf1db1024e05a8bf719de024c78cc59d07f20f4a78bc6c51e0a1e5a786c0cf187603346638f0d18c53b460288ed09e231da43e387f29147321466b8cf5058e0a7c4514093816a2fdc677809307fe3c3e0f98e8d805e02023aec21d19e11cfe2cb8051010a08f474687410e7e1cdc3e387fd10721f5c3ca875d078e066c08180ba9e1b07047864dff9bfe0f1a785c59700a21e5c3e387d7078e1204784c47509b1024e66b8cdf019e3c2c64e8f0f1e12024c65c8f11198d3c562aa864a9e27166c2e84f11838221e2049c40119da337c57d859f036606c417a8cf7090a01f4470810f003202fc105809309ea13bc25a4f099dd632e4784893a9e1f07ac65c8c3b198e06dc77e8f0d8b2e014411e8085032e3a143c78797029220e43e387370fae0f1c2408e6502363214069802300153c2e66b8cdf01fa013c45f8eeb1972165c1678eff080233b424383c70faa1ff43ca8ed91e1307046634eff9972335c0668cc718c6070411e8931124e399c1c5833f04b13bf60668c62917f013c66b81b703d632e42cb82cf03321e5c3e387d7078e12042438ced0802331c66b84db02ca0e6c45f4ef3832e09e4718ce310f193bbe19882589dd7167c0f58ee787fe3c02772c8370ec93b8e16781988e6300d43984ed789520bb408e4ed585da0c8a768cec51bfe3922755c4810db53a0606a81089c97167472544718a8e11c426e4e4b87ea3a02716c2d91d2e3b646ffceb90fa921262b7803507e21cc621083b88e27107c20c84fe8d3b15cc77144ab895613fa23cc54509b50bce2cd83f508f102d667780b505e63bf417981b70ac2167c0d985d5059a1a7467b8ef319ae37fc64e83fb07e233b42c98cde8d3b167c17981b71dfd11de7168000861f))) (q (q (ReplayFast.packedGroup 6 0x20544198df480e72fdc75880729d7300e400c4eb180060fb40ee8001000607741f687550f8e20540a2854b08e216fa756c04115fa024c7404e71890e0f1a731c06307a1392e17587ea9bdb0ba43f54dbb8b16164a6c6c05f07ad01ce0398cec99df204c3a9c7fd0ea6000257cc6750b791d6e345857d1df1133e2b28e6c895f16a4774407397ee01cc00181dd10f105160a284718cea000a0a2c5bd000501ce00185af03f201cc64e8061028a054e2d58dec828b000c2d781fd00e632740fc806117ee077457f8afb19be16241f2804508e2054c24084cf078e1f3c41b874b19de321406b80391c2a00640378e99028a0234758415388e20114174806115fe2bec08f811d002e004406b80db02923214677874b02a6054441b8c630eb610c467985a5036a08dc12780bb069602141cf8c3b063e05046c480ad02ba0e8c26b4471808a000c1f2858905d2018457c8481078e1f3c41b874b19de321406b804515fe2bec2388eb1095e006c74c808d003133be022800307ca077457ec01f00dd2be626d815d023922fe0328db28fdf1c244f844af800616241f281dd1e121204255ce2f078d01ce03983ef00e60f645fb8041000616bc0fe81f903ba337c2c484ab1d2e0f1c67b84810b520bac36e8dd30db6155c3488cf50aca12bc001858909560f1c24081dd15fe2bec23a803909ae0ef429a8e5709fe106420b8e9919e201c433580878eaa398c2dc407397ee000c2d781fd03f201cc16687ef010d210673187548fdf010400181dd0b120f942558e97078e33dc24085a91ba633d42b28f09095f321400f8e948957000c1f281dd08ed128e33585b880e701cc043cea319bd01ce020800303ba0f9445982eb19ee11dc74b400399de01cc2ce800307b2021c3ae8bf6810f1fbc77d8cef00e6167400183d91082128c3f7804319de01cc2ce800307b22bfc57d82d919ee15cc34e8653198e021c006805f07760ee4631851b047a22fc1e784af095522fe20c841718763a64678806b043a1b7e3a982770ffa1eb2363c0631c95128e6638cef00e6167400183d90d8e33dc36f8ced094621066c68c9c89471fbc021859503321e4c41087670f1a20dc3a5848909451b7e3f780430d8e33dc2ca81990f1a20dc3a58cef0dbe01aa363c00307b233bc039859d0fde010c40e8c9d010e017c631823d03261e343c9883710421d2c3b386c6903b018c25983d48d8f000c3f7804319de01cc2ce83d90d8d1fbe67780730b3a000c1ec808319711ed60268e728ebf146c23f475d80b20f4a386c3d907a51b1e1e7848109470424002806a810f01cc00183d91b9e33ba041c06507a501ce0418cdf19de01cc5fb805318c621040398bf7010e33bc0f98ee6810f337c041807317ee014c6318cef1082331c041807317ee015c65c8055193a335c66f805318c600f40e0823d016a1e3441b87a7010e128a2b4c63d0abd128e00183d919de17542b787e119e1021e041807300ee2fda039c08319be000c67783e319da3b6c64280730b3e16642cd8cb919e633dc66381c3010e327402d84798862318a189c29f05cd01ce66f800307c633b4041800d19de15cc1ec83bb08ce0ee428d8edb190a00f457f8afb0baa173c0db865300e607a46638cb90b2e0c4c67b8087193a016c631823d0b261e3441b87a704ee11e420c841709431d7461d4313810600f40018cdf07c633b467783d90ae617542e78073198e07a465c81b7001a0eec23383b90a363afc67a85970ca6103c36f8aff15f60c4c76c8197059a08fc679867b19e215a437a84a31876106427f84a10e19128e10e806b0bfe1d34237c83910390c4e36f88be80e7000c66f83e319da020c01e87ef00c201740398c9c85cf071c16887b51c91020e66f800307b233bc189808319da0f8c7878bf6823720dc3ad408380060f646778f0f0105024637a85fe81072fdc67780031db63214041859f1972166c67b8cc70386021c64e8583008a1664679823f032e1e44416875f0ae60f6404880351876046c0a4815118c6021405d411b80060f646638bf719de15cc041859f197216646798edb190a166c67b81c3010e327404880110b06011411f81970f2e1f1c419855915fe2bec73f811b059a0b9c24084a3093a1c642378e0109ba151c23c86c7082e198c38483190d022552363cead0d8911be007846f0762103423c409183862bfc57d83b90776146c2338479082e33c432c8090810f011406a80868107331c5fb808319de000c1ec85730baa07a465c85cf0ca606dc0228091006a30ec0688011001e32e42cb8653198e054473f8ed702360b341738cf709023b643cb878d0f8e20dc41987a7018e08dc13b821d19e219ec679825b041a1c242af86870d8d02462cb804515fe2bec1dc83bb0a36119c23c8419082e30ec678821d0122318c11e85930bf738c413b409182a217ec3c688370f4e02443b2c0c70ec308dc13b44799d6211e427f45fb8b2e3b640cb82cd046e0464083c017018d020e677800307b215cc2ea81e91972165c0db86df008a01ac04187531d72164a043c2d9092639c476c4083808a000c67783d90ae617542e781e91972165c64e8edb190a035432981b70dbe2bf457c806b0e9a1d4c3a588390ffa20dc40e87370ec21e543d6876500163b640cb8083059a0b6416a82d7047208fc67b8cf30cf633c42fd80351876) (ReplayFast.packedGroup 6 0x536094814c8df71b9437d4139824e04e209dc1270275053e094814e829704a40a5470b8dce1c2a3c0c7cd0f011dd63e687748f83200c3e047418f8e1d023aac7c70ea91fc63fe87f08fab1ff43ea47f590461fd23ecc8230fb11ebe41a87ae8f7f20f43df473b907a1cea3fcc821105d0d7e416835e8fcb20b43f2475790721d5a399c8370e65178640d85e08fef20642f047f5902e17822a8c8090aa113863fd84e08f8b1fdc27047c18ff213823dfc7f509c10d7e3e2835e86571f0419547bd8f7e0caa39dc7bd0655002e39d800a8e671ccc00547418e82002a642c5a3079d318e0288ed8861f0f8c1874c3b8dde395257fc56b1cc11c0e375870295f714bc708483383aa386206fc12f01bd1a5637786948e231bb438847158dda1c520a3c12b028d17b637885ec8e031bac38046ff8dd61bfa37ec6eb0df9055e09681568e0b1bac382482580c236f240ec5a7103920560308ec88f1b0e3470947178dda1c5a250c0651b6108d628f8d9481c3012c0288c5a8007000c66f80e100961e320a2c11d018a06b2001c07300060fcc642400380e60fcc65c8073046a015400183d107a612b425885530b4633cc0a284a10f1b3be463144a180e6000c2c58afb15fe012412381970f1a20dc3d3802f097a0ee428d84ff198e106420b865f094209da3cbc1e71bd915361768dd2817b02f400c43a98b1638cc0cc423580e6153402b8c9d046a013c66f85ab07a601cc64e8235009e0fcc66f42358f2e01cc2a6805701c20ea42d5870c845f08bc19882348f2f01cc64e8797008e3bf23cbc54d00e6079c07083f31875153664e8073000632e42c5804d01c201644128ced198e071467a8e750f2e1f1c40a883319e2335c2a64cf199e2038267ac073009a038402c82d919ee169c1e98cf187e601ca418c4e1065620c43fc454d87a6000c2d385a319ee33cc32f86c50a9a16da61dc0e100e60164746482580e6013407080030b16228c67b82d9198e071473a87970f8e20540398825000616dc32f8c3b19e5335e039848109120bfc67b4c858b561d7403943a98752335a360c1c50d8130ee1fb805915f3168c1e948a387ee129417f47318af21cc2437c38b1b1520c640187c08fa3079c02b8e3d0b4a093c12987d0904b01cc00185651d3e33d23e7c05703ce12ba251c1db094511c60e48ed281c3000c66f882519da0f8403984710006337c4128ced07c201cc070802b1972015c4188cd703ce12bc67b84851d8a23843e784bb106e21bc3f68de2906320940018cdf19da0f8465c85891062327424383c711c21f5425d87fd0b52204c6fb81db198d20c64128cdf19da32e40708cc701ae20c43ea87fd1026000c1f0858903b62be2437c2e91c2a05646dc483180e6015c00183e10b120f1c762848119ee0bd408f482580e6038423a8e290af233c400185af198e19ac34288e68fa306cc3b4c2e306950ea60398003198e23540ed83a88ecf07146fe823f1c6911c666388d5038a0ea603f887881c3337c1d480e11972331c039800307c216240e28471101620dc3c68197047a3bf2238c1c515f10ea600180e1197211c41d447378d12124c16c876888e3000c0398ced19be3a7c67a856501c232e42c481b7198e3be4631823d032e1e5c3e3881508e216da360c23f0cbe38da23cc02f07fa3a421d4c879028b071466340e181c232140018cdf0b1201cc02b81e7095e33dc0a28ced07c2121476287d50fa61ff4410881310621d9c1d482cd05d23a0464e43a980e6079c02b84af19ee000c0d985a519e6196c38485b50a9a1b020a2c07301c2079c02b814507b23a320a2c0e1190a337c03981e700ae12bc67b80030b12051464e80d509263a5c3ea87d30ffa2084409876702120b340d985a5075233ca0a2c07303ce015c001858905d206b40d985a519e6051424083c70faa1ff440983a9875233d42b2865b0b690ea674f8072828b0474062847881c3337c4378ced19ae3214001858901c232e40e48145193a121c739414580e6000c67683e119ae038465c80551e19038600183e1190a1624039805701c233dc2d48145193a121c1e387d50fa61ff441088130ece3a041668ec10365051664280e119ee16a4039805700060f842c48dbd1bea0bd40db8cc7028a20344058839106e20943e783c70902047423883a91d6233ca1d4c00319ae321439b8cf5058e159414f84611156229c351863d0d0e157c1d488a28e6f1a2c75086450dc1038600183e100e6121476287d10f9e20e441b87370eae1fb4263845d08c233d42be802f077a103c03980cf019a30ec6318023010a002c070809a9d83000c0db85bd0cea331a437c86f1df5379e0e48ec08ed304243628f050ed121be6428cd700e6000c74f8cf5053e0b1c2d78de7197207240fb886e9bcf000c66b807319be3a7c67a8565005e0f642c48057010206dc66386750736379c2db4eff83923924719ce330b7536f617a8dbc9df701cc74f83fd11453be606680729deb3c440844ef185d60c8a159c2eb027f16a40d740fb856604fc07d4eed8f9e20dc3a5806c9dd3196c2db482b8b4e20aa6c9cd9307393b5e2d482eb1ba53ade70d84ff01ba116a734c47b1cd137de00185bb1d6e15946788cf51d42178c6fb8cf280e701cc6634ed38b163b8a766c36b06953ac62188ed29beb018417a8e5897ef162c0cc87970f8e)) (q (ReplayFast.packedGroup 6 0x12243624a6d8ab21882423c0e100ae36ca045c5eb0116083a141c1c10169038653682ff01c20ff463240e194da316c00182ff07e631840708c5d05060ffc633428387b219e42128429084e07142cb85bd101a202c407864f1c3e211c0cc8197046e08e411d8282987f07047684a6d992a0bfc53683f3196d29b600182ff07e60ffc1ec8a6c95eb052429f816694e316642b7867b0ba129b657a8a6c915307144544a6d998a22a4671499d87fa0fcc67049698a2e15223fbc38d06951f066e587d28def3b1424286f68e5f146437e47078af20ef237bc7d31b961322238c04d08e1120e03f82fe85070b341e38c6b14da29c4762848318de168475a8dd30e0e31b42b285410e5e1bd437c86f70f820cac3fb8283100d22a64d086770c9e33fa41bc2d3106b122445c482f8bc63a8240dc5650b750bfe17f88d48a3737fc0cc44d588ea0eea1eaccc90912334a17fc00309aa0bfc62d8057105a20bc4b4439783d6020217fc39709aa316440d800305fe33cc63083d51dce166464e43d5872e135462c800310360bfc6798edb18ae31842cb81b703e6317c1e087b485ff25a4633805905fe0f542c5802f1d3e31bc635808118da0b6432e81b70aca3a6c73a44d58a36015c26a882f83d63a3226ac51b00ae20b440d83970006328401780470102079c067882f010a10ac0018839115226741cd8003019e20bc74f883509aa38a40b285790d0a232241ac99d187e117423a8835106d26e61968300906b0354011829f106a039a28dc9cb1372146c63f4c958856000a63fc00319ce16647734c69805e30ce2b983b88a3726e440d851b03e632d474f8edb19820b1c63f8af1853e22b228dc003139626e40f98c3300060e5c4e581b7137207cc5788047059e10ac662823d0cf20e6c28d4af19936326464a8c9700962bc24dcc9cb000631a44dc842b15e926e6663800310363a7c61f83971942011c454823d032e110c215864f19c6202c4dc4cc78b16165c6714c69996e0f7465e4c3f9a020f74674482f987e0f7461c481b800620bc634881b18ca33cc1ed8c60905f00bc02b882d010207ac4174c69800631a44e5882f03e615cc67385990ba9327e2cd85d498d3000c1cb8cc7193e335c6348d8b0856011c65b82cf047a064c3c887ab08861242663c02f00b2208c66380809b633abc2df4d959302040c4c44d8b99920f6c66242ab8b360aaa643cc8719b632d40e28cc29afb121c2448cea99ff202c2dfc5bf0a9616f267bc0d50046021439c4ce7885e10ac67347a588fa1e924e5c05907a1243e48789cb020626b267ac541099533ce02c882298d3335c63483db1992070465d4cf18a7a055a676c5350a91335e66a83db19b1327e64f83db193532e65798af709fd328665083dd1935002e737800a84c70e2c1314397805e0e5a634ccb719aa07046624bf79972335257acce3196e0714662439780aa000c1cb83d115ea02040f98c6895eb0154040805507a20e5c0018af517ee079c634cc5f186710ac66a4bf7836e30cc2158c5d18ce316c33b858917ee319426d815d023a0b347438c6297ef316c63380e103ee06dc2a089cd02ba047416682ed18de12145fb4c3399c6318465b8cc51072162c74389a095eb06dc02a83d1072e000c4178969133a22a40f384430856338c65b89a10b16193c752880b19d226e62b285b69343012411e858b032d0f562d183d4933b336c1ee8cd492d3319c1ee8c60915333141ee8cca903731941f38c668ad319dc3328cfe872f015400183d111520e5c74881b703d6033c40d85690856327462e8679073626746198c5d137219ec1178c69043a25a24cec16509b515a66308cb7198a012411e86790ad1206e02a8e9103d606dc1e883031036110421583c118ba3a7c76d839b18da0b1c62b829f134205944ce4af18cf2165c11e88ab87363bca40dcc61196e3314024823d088615a626d815d023a0e6c166851b84f238c40c94397800622a402a83d10102033c0db81eb072e2352216c7930f6e3bda1cbc0030ae60ee41dd839707b610ac6324397800603f46308cb7198a30e4024823d010a110c217842d19ce0e5c06b8e65023e052416680bb1d06064a1cbc23d18722bd4578840f19060e5c67585691906146c18182c708fe33a427a829f084619ec45545698b3215cc34585cf0ad222721cbc023010a08f40248e4905a216543c7879310363bcc3ab87b706f2052c1cb809d06221de410a82970e7522a602a808111aa06dc02a83d1060607dc6768443088222a41ee842b18cd22a6417830319063a7c1638ce9053e335c17a811d02ba22a266bcce319d2159467585870d12335c26c4ced905e39940ae84da99af16dc22e8cd699bf15e41dc4cd79ca21a8a663c1f7105a20ba65cccc503b6338a64ec42b085231aa417c82f19c20f7467c4c87990e332c0e08cbc990f07240ed8cb2907b16940d84839998a19dc6714837990e0f7464148358ec6002a417c3e707b6338a416c5ab07a9208e2ce83d4904302c439c414580c205120cdc1c30335206e0248e849033162c7444817808639ea404c3e51d291b062c586c08947158c25147678b161d9a401c58b1dfd0b9e02182e684db014413647fd8de235f23fdc03f1b750c4e02183128b27010c2c947cd80a238b205ac05101691abe37586ae882710f420947c78ae6388a09bc127026d) (ReplayFast.packedGroup 6 0x15cc1dd883d87e220f2437cbd517a207ac437803301a138f60f58c31007e0e6c71e8ec180ca20f271ec1eb1862076421685a517aa2f440d8823704f21eb47498e190036008471e4eaf8ca607ac618842d0b4a00fc0ee8ec11d5e340c0108e951aba0f4c761c3d91d513abe01d842d0b4a06c411b865303d630c40ee8eaf1aba0f4c1ec8eb09d83194c0f58c3100ca35741f28eb199060002757c1dd07ca1624000874f1d261eac40982770b7208442b081869d5301bc641ce9319053a963d582769d2b16241f280211d13159c0434e838bd6083a041c3d907ca020c6ae4e238aba155435b4d79803a00fc037442d9c4635d46bc8e891d2a3a4c4098e831af2388c6ba8585085a16f274ace83085a3a460f5800118613a2632f8d369d0f00ec1dd4e85803a161432e8087810e01ba741ce231aea07ac73d8c30893f127c24d84fe9cf70fac6b647638ec605ca739c1eb00de30c2738c247107103c615b80f09cab11f415f83bd0156062a711cd791c4639546ae4e6180721e9272ac4291ad939460f58c3107d23b6c6b84e239c46017c6f04e3d9a0621be0f2886e9c7316447544e239c4631f271bc10909020f5a71ac1eb1862006c010801f1a06324c719c1ef0aea38c615b81889c5b0fa46b64e13853a384a711cd79085e35b270cc1eb00d630c270bc0631b9d378e2c8801d1bc5384e2b681729c2310242f647638ec6039a6ffc1eb18620f7c7818d5c9bef16741f88e8e9bc7091c73c4dd39c7e065a216c42d03d630c469b81cf0076340a6dec59d07ea17526ddc59f0ba936ce1f883b89b1716ac0d84c9583d630c463fc3df1ad910b60f58c31085a340c0e78d36885b07ac618842d1a3212ee0e18d36885b35e469b81b703d630c45ea8bd103ba35d4437806500ba35742188c7c83d7033c25d807f097606dc0f58d4d03ce346469b842d196201340f98d750b1607b46818c55004a085c6fd87830c9e3b2c63e8053032e08fc6bc8dd5101a362c57c8d5d1ada211e33b83dd0b7112ee6b684bb108e00bc1fe8080908f01640298c7f1ab91e262cc8680885b315425d847903d6353425d8d37036e07b40f981e71a0635d468c8567042e162c63287871baa1eac4068d6d0cee16e413b83d907ba08fc6ae8d79094e32120f5c4bb03d634644238d75080210b42cb8788885b10b464a4c65804a085c0b8442d897615842168d030ada3192216c8471aea34dc0f58d19038212ec01681f11b6606246588293059e10b46334c95908e35d469b81eb1a32070464a8cb1059e319c3c787931baa1edc6dd8d03005a07c42ba8f07031136ee4238d751a6e07ac68c81c109763a7c76d8d7b19260a7c70b4c95908e35d469b81eb1a32070425d86c71aba01440668c7d1d961e3c6ea8c949b67100401681f11d2132564238d751a6e07ac68c81c109763a7c76d84791af6324c0f8829f1c2e340a633c04d1dc5211e69b81eb1a32070425d858b192a357402c83f718ce362c2db880b0c9e211c0268cb1094e272a6c5c4bb0aca3192423c58b032e08fc4234c959b16325264cc64f101619d42db4c9589763a7c6bd856503d634642c58d37038232642dd41eb89760ff425d8c9503c6340c0f5829d18cb3a7c6bd41eb9dd635d464a81e31a06159c02b8c6503d6324a632cc9503c6340c69b8eeb1aea076c2b38057106637544068db31ada19dc2db858918c936ce2c185a50b6e197c6bc4d7d8afe062264ac0571d1907ae0f58dbf1ab907ae02b8d031a6e073464a81eb1aea35f46c5c3dd1ad935f6736880d1baa05cc0128c550192328264acec307fa12ee64a83f30975340613b8cff9c7216fa66bc55307a512ee64a805919ae12ec6818ceb805a0202674c5a30cfd339e1b38d9899af12ec6818d7103e235d466b83e71ad9335e69b8c9500b201fc25d8d0303e235d463381e31a3206dc2df8c999016193c4d08c98998f015c0404cc1907a35b2650cc7d085635b264dc575030d325664a8d5c9933033463e4c959ada033463fc42b18f912ee0668d6d097632c463e805518fe10ac21788471ab9320e40985be8977033c25d4c7f87e620f62158d5c897705a469b8c55045e085c07e8d71107a0fcc6ae84bb090e222241ecd6d107a220a637c0510b2e3aa2633c65f108d31961e98d5c98c3121c1ed83c698b719dc6b6486f8b3e15d40d981b1031221bc0c34c598b0206225fbc581030d267602c8f188e7b1cf43e94183805a060a423caf91af120f61f383db1aea1e266ae80591b9d1d8e3b187889073162c0e581968fa3185c33f448384aa16940da42ff84aa20f2082c0d5020903860278e708017002c4238c6101c2316417f8c65090e238217fc3fd05fd038617f83ff00160384241882518de211c630800305fe0ff4632848500ae317464e8c670b4a06cc1748c5f03b6252a005c00b07fe0bfa005c0030856002a3e7c385074112463cd87bc81f719dc32e8cce804716a40d8400b85fe002c260899c8017038402b82ff07b2000c24881e70f9e033c03e884715e62bdc6718ce1107233ac61c8587010a316c2d287d103660b341748c9b008e35f40058c8301f611f467485650d1216d436287f91021002e01180d500163a02248c0e100ae0bfc1ec800318b616941eb8ce319aa331441c8bf70b7e203c3d5807f036208dc2484c6d851a30ea635c20d0abd316e6d98ce698af)))) (q (q (q (ReplayFast.packedGroup 6 0x7c216809b028234642cb80e51a9a090c40b823708c6005c16b4463885a026c0a08d190b2e07ac6188043057a324c00f813300e21d2c70f83c70902193c63182cd048603940a8812285ff0fec2ea42bd848a35d421680e50136050468c80371c66090c06b859703d630c40218133013605443dc8db909020b3428d4245848a0af46498037056e316215ec24503d630c4099801f04060ae46bd856510110916216809b028234642cb80e503d630c4021813317aa2f446a68243048a324c00f8071102e1d2c74982370c9e387c409858118c60f1c1668481103635ec17f8017057a055409142ff81360b5e0a880c6857b003c04782bd031109160728133013607ac61882bf01ae35ec2b28809003a31540448de484071604073c03b0311039604d805b00be35740f58c3101ca35d41f28243085a050468c85971962010c0998d6d048a0adc649801f00e21d2c327819701aa318c1be81eb18620f940998043056e324c00f8071084e1d346ee82b91af60a4c073845f040509160068c58840707ac61883e50b2e010c099809b015e10b43168bcf17a60a4c15b82b9192635ec00f856500e21d343a58e931bba1ce4327881301ce065c423846304061094125874909c1090e216809b028234642cb8cb103d630c402181a31a990396216809b0282346402f8d5d0b2e016c65881eb1862010c2cc857501ca35342ea83d9034503960068575030e084404d805b19620624149842d0b32050468c805f1aba165c0f58c31008604cc5e78bd31c6a3b1c15c8c931af6035471085d50ca60f646b68d3700e21d343a5874f084e10946ee864f0f56039c0728c63032e09ec231845f06a20b5416b8239106104ce04d842d036e05040998d188283017417f413383d612ec618409b8ba6050468c81eb186231f401f8bcf17a600e404d846d026635c476d8d7508f6340c0108e2d0ace00842c5803f0e9a1d2c6ea864f1bf605cc3fd8839033209f41aa8243048a1cfc3cc822288f7174c01c846d026635c463e858109aa3302236c5d3028234640f58c31037a071c0e58d031a9a38cc6ba41338ba611b46ba8d6d1ca204ca236c1eb18620fb4099ce91028234640f58c3118fa1d2c32781331aea1fec69b41338ea2372c2e9803918fa10b42cc85731ada39442158d5d07e20eec22e83cf0902131a04dc5d30072050468c8c7d03d630c42368d750396162c41087a51af6159404d8d7107da35e442085ba813711b46ba85d3007220843d28d7b0aca050468c858b03d630c40e58c7d010a11d41dd83b70b02103c681809b0f1e11ea04dc1eb186200743ab8dd5013605cc099829301e920861ec8820907b156c78f4821828234640f58c3118fa11b46ba858b039635e43a5864f08f7164c69b446d88da32846ae446d8ae6174c76d842d0b3200e41f883bb08da11ec2778dcf079e018c25c447b8ba615cc01c83f1077611ec6d980950845174e0a08d1903d630c463e803f1926007c2e98d4d038e01ac0828cb11042165c2c58d5d107a35d2410cc7d03d630c401f81411a32324c00f85d31a9a071c035874b0c9e3b2c69b41058e963b94327874d059e03540c98821020939ee14d816e8ba7324c2e98d751cf634da743c5811d0d39ee0a08d1903d630c40e5801f18fa00fc4d087951d2638b673d806e8ba7050468c81eb1862174c68181bd003e31f401f806b028234640f58c310ba6340c0de801f18fa00fc3a6874b0e9e375432787ab0fca34dc11e8ecb1d5e064c2a585971af60b3463281731aba15c462a82931da635c47168ec89da710b42cc83f50b9e194c13c8395063d3b2634e80350ca635b46d9840f10ef150422545d39a6e31f40a08d1903d630c40e181ef0aea007c01f806b0e9a1d2c3278ecb0b2e35746de8d710ba60354658883d80c637822e9cddd03d630c400f8c7d007e1ce40428c550066062414982b901ce11846bd414183d630c463e803f085a34dc0a088771aea20f46a68e3503d23b4c6bd85d319263abc76c8d029d5f073c2b682a31d5d174e43b8d75107a35340f48815028234dc21685a503d630c47638d03039e174a763c0371c65174e2b98edb0ba60fc4763483d90ee35d469b8ec91a0631f40a0842d0b4a20f2764c8771aea0504764842c9d8f35746588ec71ae13b662ba8e209da715c40f48e20907b07ac61881d9004200fc035874d1baa384c6bd85711ada20f42e74ec98aea07947104ec180c20ba40d94083885a16940f5808318613abe0b98dff8f163a4c03542bf806e15fc15f818890ef37fc0f58c311a6e07740a0867510ed37fe6508d5d1bfe34da71ec035076d37fe21685a500ca1c340f58c3103ba37fa26ac3ef09a937fe6ff8e931026094e33a85be828307ac6188c7d1a6e194c0a081b704a63abc6ae83e51c793abe21685a500ca1c340db86531c7b320c6ff4e1989620f5a6ffc1b71d2121be2b38c64862b160401d83bc84a706dc32981eb186200fc6ba85cd03ca07a46818d4d00420e6c70c874d0e9e1d446ea87ab0f6e384c13d8d7b042e315401a87a519260a6c18a41418ca607ac6188c7d1a6e10b42d28eaf1aea35b476081b10c7a21bc68181cf01a210b42b98e4117aa2f4471e8d4d0b4a3b040d982e30362094c127834b046e38d40f58c31007e00d46ff806f0e9e1eac13b827904220e540a08ec91876383c15a83709d93) (ReplayFast.packedGroup 6 0x1c0257cc52315f132860ce81f499270d3c1338c92992b2fec67e81cb197d098629c871484bb098419c825c992708041114c7f8c86315263ec5750315316e29a8c5587223712618c3651b552f5627284b8829f14c41c186bf029d2f4e02e81ac908b14e470547a38af6061a152c2130549053e081870b108a053a125c24b0efe1e8a5e7c20104d2088a57cc36f1b551056203841480eb15dc03a48438d961b4430888218c0a157a3dec36d0f79205e05280a10031202627784228fd315e41dd47dd8f621dea3dec5190bbd1ee62d281ae8f4b190c1c8825b0f43017412f479f8b4238223ccc1bd1a151d263ba87e8886f101c21b470d80ba00622efc6151b55172e30b80ab046112ae6e48436891b168436b447b8b4e0f3a236c0b90a5e1b9c31c84370fba1f8c3a287bf0f02210c0a7848d0e1510b622f86fa87f30e1c12f439586aa142404c80e302750c463ec8770861b169c3ae42bf881a13fa15ec7d9082909b60ce825883d7010c1f18597095505562ba802d030d04ce1fc8cf281cb00fc035409b8f0a0002041c09b03d630c4099847b02aa09b4041846d057a34da041c083192611b4188856d1cc235ea041c0e5085a026c18880e71aba020c0aa826d08f6166409981eb0b9630c2072cd3708da039409981eb1862194c0aa847b04da01bc3a787ab04f6085c15f40e5885a026c18880e71aba0394041830d1a9a07a468c85971a6e0554236826d08f604cc0f58c31072a01bc3a6874b1baa193c6318197059a099c6e8816e8b9701c43a5864f0b9616f632585550b9d0c360aa846d02d209b4216809b08f6039409981eb18620a6c03887510f6e0c341cd8d36861b0c0c18682cd097607d2236c42d01360c440738d5d03d630c463f808301ca340c0f78d4d03d630c4216809b0622039c6ae81e51a32165c136847b026611b440b874b046e193c70f85de84db10b404d831101ce357404180e503d630c400d8021003e007471a8d03192631546a681e51db6022464a8d191ae209b4658805b1b0d0c4618883d902663a42188c08307e235740728133013607ac618874b0c9e0c44010801f003a38d46818c9318aa35340f280891a3202d4658805b01ae3792188c08307e235743a5864f0b96387c6b683fb1ae20f6423d80e50266026c1888d4d03d234642cb8c6318c216f22e5c47b0266026c216823704aa346423ec597032d0c46041874b1c3e193c1f88d5d01ca17341ec847b085a1664099809b0c9619342ae85eb0622340c0f2870d1a310c460f5808306061d443db874d1baa03942e58133013610b45ea8bd102d2384c0fa8d7b09760b341c6874908fa324c14d83108e931adc35882851d991c362cb85df816a318c2dec3c70b7a32c215fc2bf18a9174e71d8c648b7b0b34240812288f710b4041809b03d630c40228d5d04af0fc40734083826607ac6188d7504ae010c68c808308f5095e12b8d5d1aea10b42d1809b00be1c3409981eb186211ee69b8c5b1d61095e6ba81eb186216241f2847b0036007c00e8c9318aa095c6ba81eb18620f940998cee84af095c68185811aea04cc40d8e551af5146e741834a89770174241412382a2041e02d8107024511ee0f58c311aea0f942368e93102634dc6ba81eb18620f942c481331ada19dc2de42438ace00843a6874b1baa193c6fd817310720d54100824288c7008471d886e84af07ac61882571aba01146ba81331a6e316c74a42578136118c12b446d826639ca231cd75085a168c04d805f0e1a07ac618802102d203940998d3710de07f40fc878b09063a4c174806f008232c2121c58b008620e4121819881cb039469b424384fa0df412587a10f7903960aa81eb186210b404d81411a32010c09980e51a060084037874d1baa090c07382bf18aa21bc1f88d7485af0e4c29e871484870b5c6ae8463048610b404d81411a32165c0aa81eb186203946818021008604cc057862d179e2f4c037874d0e963754327817102e6318c0cb835504fa0df4100873b0f3e092c1348e9507f635d216bcd5d085a026c0a08d190b2e05540f58c3101ca340c0108043026635c4037874b0c9e387c63183c701c20b5a231c24301ca340c2b38d751ada0fec6b8842d0136050468c859702aa07ac6188021008604cc037874b0c9e387c63183c718c20b5e166848119623a9c04d42bf8196026a121c0e51a0610b41218d750b320afc2b68e8f1af50afe2168d370136050468c81eb1862010c099815501ca340c01082bd80de1d346ea8c6504af032c62a42458a6a1c52121c0e51a0610b404d81411a3207ac6188043026635b41218155026619cc49c42438ca63a520aac09b085a0f640738c951ab9039e02f8af881cb10b40f58c3101ca039c1ec8af918fe3572073c15519260afc6bd81eb186210b404d81411a32039c6ae80e515f20fc46ba85650b1604cc67785ba82ab03940738d5d085a026c57c81eb1862050468c804302660fc46ba8afd1d26204c2df8c5b1a6d039e072809b048a35d42ba824302aa039c158803b030e379472680890461039e1228d750aea039a0aac24303d630c415e8c93003e09146ba8575085a166404d81411a32165c072804302662f545e8801103120aa415c82b102aa32c406f845300e21d2c70f80e10bbe35c20aac01701ba1a542af85eb0696095c0aa80c6848707ac61882bd1926)) (q (ReplayFast.packedGroup 6 0x2a7c1998345046213f4275834108462cfc700841108e62d4c16482a312c1026e0178a131686026c1ec83e307da05d204dc02f14262d0c01d8aeb043e13cc27c809b036e075c0e981bd168e2cd458784af102a2d5c25c8ac50912222204dc09b15fd05d65a38dcf1675021e6b68333068a08c40438a5d003600ec01780391aba2c1c5158ab3039e05d41d583ad175e18dc56d869d1772000403583e500862e0c0a98b268d3b006c31b8adb0d8e2e0c022806f07be2e6a31bc04100d50eb600083e917350eae52e81cf0e9a1d2c3a78dd50c9e1eac0b8816f10de39ec2a585610ada0a4c5dc8b6b17960eb45d783ab170637dc34e81e90ca62c9c13b80431d9608dc7168a8c875b0ccc23983b50e0618aa1d5c3e3110505d60178a2b00762c1c0e7801b075a0eac048874d0e96375470f817102de21bc2b6829317722f2c1f883fb17062ebc18786b70d162f42048c3d90001021e6b6802f010e35b40488175120917fe042809c82eb288c10e8333068a08c427e84f309d6108c50f84110a9215044b8408786660d141188d6d010e0244482821d003613f4275802f0846287c338841101a218dc2b58039140625cc4b680e702ea286c3c383dd103e289c2ff8e0108e61bd451949738ad60fec1f78a27143607442c488471bb62bfa0bac56b02d2087457f8175036e35ec0e882a30b4a289c7478a3292cf15c42e7495f87b216fa048c12f026237940488a550ce201a46b6801b1aba290c2b581cf12be35740b88a428363165c6e84091812208740348d6d036210445cb803b0cd60774001886f12bf1e1c3d58277046e38b406841b1836213f42758423012201a40438d6d00360ccc1a28231026204b4068895f172e2ddc0ee80e707b2031c12a8b1b0086162c6e8495f843a257a337c3d907d6039c5bf41b189fa13ac2118091043a35b41998345046206c4337895f8ce2246634289728cdf01140978131172e19ac0ee8e9504af379400141b1808a10445cb803b0cd6077474a80028123021c6b6801b036215ac0e78c650f163a4c048804500d5024633781cf0ad631943c3881f043a01a400d825707b203440738b77171619c4208809084af073c2b58c650f163a4c3c38759043a174c6bc8007013a1044541825716ed19be337821d06660d1411884fd09d6108c4ba47fd8ffa2ddc1f48b7a8ffb0f7c1f18b928cdf073c2b5801b082219bc1ec83f10ba601145bb466f8822103c0e7856b18ca1e2c7498e0108e62e4c00080e507c62a0c0738b768363021c09781310362379410e806906660d1411884fd09d619bc211800301a219c44b985cd01ce25b41ef8af28cdf104400141b1836208740348333068a08c427e84eb1c2635ec21180030822247a0d8c087030a04c40968255018d061603480d0810f0ccc1a2823109fa13cc19d84eb068213e43fe81b104b6021c0db866f039e07740ec891916122ef45b785750b3e12bc0c2491989d613f46b684f309f21ff41a2833b0362096c04381b70cde073c0ee81d9123106162af81850d2924661a084f900762c0c577859f0ae612bc2af86951bee2bcc21480028cdf021c0db8345067606c412d825f09d613cc27e84f90ffa35b41a0866f123218dc0e881cd144e285c2cf8573095e157c34a8df7143625762148a1e92330d1419d81b1019a097a337c0cd145d021e0d882371ada021c4af866f120b00bc4fe466f8cb2087413b87a91baa2bfc31bc03b005e282a043c345067606c412d825f046e35b400d8e131aba021c2b581710f0e1eac33782768bbb0ba473f4087803613f427984eb09f235745848659010e09dc3d68e93000201ac1ec80450bb906c670981b10c6e0ccc1a282311aba13f4275842300061e0e20888848bbb0b2c65c40878b0616ac2cf8af3160601142b183e5010d06c671d8e130bba06dc6bd81cf03a206c42cf8a268bbb18dc1998345046235b470989050bba357432c856b15fe1e1c40f85fd08221eac71a8131025a031c54146379c760ccc1a282311ada384c4828d5d09d613cc27e84f90ffa006c52189fd0ad6073c0b887830c9e246431b8a45008638e231bc5dd0cb2290c2b5801b039e05c46ea880d0f063b947288a590b3e07a40da8a4d14860ccc1a080390ae628f4160855f05361a1c4ae87350b1a18dc53286cb12cd39462c285b907b20f941f68a5114ae00e40a9882d094228f45208481059a28ee0208e8092330ccc1a28231026204b451d89189c7700bc6b64e35848209da482cd5d161224144afc02f145d241652f801b039e2bfc3c3875914be13f42758423173e104427e84f309d613e4098812d12be241404e80b1018e2a3a51dc241018e28ea6aece351aba297271ac217043a2c1a719ce33048208f45954e3389fa13cc27584f914e608fc5474e2d826204b40634e21818e29da709c12f026237926eecde514853746098812d018e08dc73c4d879aea0ffc6bdcd7b0372073c5074d7b95ce070c5054d759aea07440e28ae69aeb2c0c0dc8b229ae3375440685b69adb04bc09880189abb086452146af8a3a0dac357473d890a1cf47624185857206126a6c09902711056301860f0abd0c4621e8503013204e418884149a6f1bc4089c5e909fd043608681130031105628184149a331834300855e9a071a9c356855e99e7156c2a986b689eb13d427784b89983067412e4cb186de) (ReplayFast.packedGroup 6 0x73c199834502d208ac4418885025e04c400c8333068a05a41158093039e007404f812b00720e9c1d888f512de03442418aa501c600043c2816e8907073c00e8131025a011421485d300de152c3a68dd502de031c6e880e315362adc0ce8482910704bc098891f0fa624722ffc09304a6027c0a9808709fa0d1419984f309d613e4709822b197215bc21485fe855713cc19d867b1b8a2f5c1558bda8ecb167c2e844478126085c108808704a6027c0a9856f088e10a470985ff9612177633d8f290b3204bc0988019074e173a223c217025e04c46f28af282a704bc0988a59148629645138b9716fe04bc098897502a601141ef801d026204b40e7842900de174c5de874d0a961d5c2ff8a891ba2031c12a8b2282a701141ef801d025e04c40968de51606073c10b806f0e9e1eac215843f0eca2a2204fc2530126021c1a2812f066604c454f80190036378452c8a27172e24145de86650af2379401c822b16062abc0e78217013e054c2238bab00021d343a78dd50f5639ec13b8b67046e128416682e905d62b5c5e284891d59111e1f7888282a7103c098812f003200e45578de516060ccc1a083d907d2111c41683b5175611cc2668bc105920a8c4b1409f94b204c40978de51606085c0e7801900722abc5cb801b0bba0fa45d5815315ae010431b8eaf0e9a2f043ab8dd508e6027c0b780e3110d177652c8131025e37945818217039e006401c8aaf003604b44bc8ad700021d346ea8e7b0bba2d9a4bcc5ab12f218dc166874f036a1eac3b0497980820354036874b1dca38da482c0870bc6094c6f08a59026204bc54f80190b56024c1a2833309d615e46f28e4104562c0c10b89050c5238245cb84f309d60d0427c86951c1e0ed41f78bab0a9215044bc4905874e24126aec33306760e84632c4eb09e62f462a48b6f825604b40b34b318f560e6c13d4aff80de38fc71c4aef80722aa254fcde1077e094c049812f026229645138b97164600740e18043153e2ef46f28b0301a219bc2e9854b1ba12a7e02181c3025e04c4332823f1c721e443d582771487085c4bacde5160525ce097812b006e03c24b8cb2b162e10c4539496d839e0764577496183d217420bac33309d605d2437c021003a290a3c3c0451c5e0c3a129c78704a60f644378a1f07ba241450d486f84a61e1c1ec83eb07ca24145bb4787825e04c46f28253012625841f681dd07d60f945c98a551d322e7c0018b770cbe085c43787870f161eac7498277047e2c6c0a989678c6e2b4a4b0c9fd145e282c32f85850ace07446b8886e920b039c06848d3808a3a52360c0510d811f5e0e8886e8fa70e9c00c4253812604bc098825313fa379450581d110de37544068131025e379450581d10b7e19dc50f4253812607741298cef0b7e19dc52a425383ba1f4c4378dd504a51f4e098812f1bca07740008e93102616fc33b80028eb31d642d285a116611d665ed85a916550eae02283c684a7203412943a98bc63902049c093168e0eac1d48b351c76284c0ef83ed00021d346ea812f02621f4c00c43ad837e2baa1d4c3ab01262d1c097812d075a046416682e9161e35b4482875910660ea402188d2875b35b41d58093168e021c1d68b0f0fae24161f688d28faf1d642c588330b76204c749802f0002284a3acc1bf03962bac0168a12875b00bc1d68b3b0b562d1c5628a1300820fb4419801b09e60cec01d803915d62a7c0eb8afd0e9a3a4c6ea881302e60a8c5a9881f16ae1a2c1758ea10db2178c6e243ad80362b145a3858907c2038402787d70eaa00bc0368a128757024c5a38d6d07560eb459d875911a700bc5094759836e077c1f281cb166a2c3c2578b57008a006c09685dd158a3bb474b43ad8756024c5a38759075a284a3acc3ab1ada2d0c0498b47005a0fdc57581bf1b7e2c3a1d6c12f0262075c6f28aea8757024c5a38d6d075600bc50983eb167d0eae6b6802f01262d1c6b68833075a006c5a18a130eb20eac03748338ace00ec57543ab8e9a37544198b570756006c01d803915d62a7c0b982930546396c5a943ab9baa006c01d8aeb075605ca419ce931026207e2c385ba82ff05fc11547d3807600e45758833153d1d66022804300822cec587815315890eb62bc8086875711d42398a9f05462d4a049c12f0262024c00c417592ce1c0204dc25b018d024e00d80870ade0d1419984f306760d0401d802f007208ac5758a13153e026c0ba83fb07562cfc0498b0f075a173c6e285d503d22cd416083a105361a74239862b0c26380234ec33309d61c044cf89a70e3e26a21d6c56f05e719ec2e740938086024c59d859707be10ac6e88a768127010c363882305e62b142408b5701aa18dc16c809302110eae1a2833b026204b42cc859f0b3a2d3c12d8b3b086238820bac1750ade0e9c1f88b3f167610a47938b4e82eb00bc5098b43167e0fa459f8b4309e613ac2a0854911a5026e27984f9036e074c0de8b35161e12bc40a859f03662d5c56282cd00820bfc5a184b909123a0473787d3061e3b7c59d4087868a0ccc1188d6d010e2d2c524803b005e2bac509809b02ea06dc0eb81bd168e2c3c2b983fb1b7505d61998345046235b40438b4b1492026c01d8aeb043e00bc509801b15fe1e1c3c587591d2605d45a38b3f08220fac04e800700dd05d601d803907f629245a58aeb043e))) (q (q (ReplayFast.packedGroup 6 0x23c404b873884871e8c515801d008601bc3a58e1f0c9e041c4438a8d025e04c4096858b0332379402f805b17062b6c1e3810310d1041e3d18a2b003a221c4fd8125160e041c5dc83eb03ae159c4558b2700863a140378463048522ae4438a8d012a01740434107910e2a3404a81070e672c9c02e806a820f2c1c08d87a3145606f4083411b8f4628ac04a8732820f1e8c51580430ae600744438a8d09fa13ac04a842300de1d2c3278e1f020e046c1dc4107825a0fc41fd8b83175e165c6318c61078e065c1668adb090208dc08347a3910e2a3404a87a2910f02544438a2b08562e0c02c8086910f02bc04a8184910b20542cf84f309f2019425783d307ae0fd425c473389fa13ac21183df07d62e0c5dc85731b66046e006808681ff0f7c1f583e917062ee43638bae8177046c3278193017603fc3994883818601aa3ebc53102991e8e02980868cdf017c71645dd87be19ba241c563039616e2223c05d018d053e22385dd00d6016c02e833b0682053c1ec8482829f1774223806b00ba017c029813500b602bc0a786830ade17043d147c3967e2e7c3d6ce39163505be5c38add165605bc5d947a3825613cc275812d02ce0bfc2a4478389e60cec6e247658eae070c58d8429162d1d5e59f84291675086e0818756829f13cc1a2833b04b60d0427c812d0d0615bc64f8dc5060212fc0a7821b0ea618e44848981131236543abc6bf15c51d4e5a781c31655053e4938901127a24c449b8639029d1be649380b912011b7e2f08687885e10ac5c345ff80ca362a2f0c4fd09e613ac27c8a83151e10a453f45dd80d6177402b80d08bbb03440358055088e0cec1a0807909071a0c2b78c9f06020c8a223c06b001a120c63280d116de01e41928399088e1fa22e9ca89038a29ca241c4f309d62f44035805d00b600342f1833306760d042bc832507322dbc22383bd0c2e0c8c0c3830104ae0b22223c57906660d04269847307720b2430b8186873304bc0958eba86bf0d7c58781dd16450d7e0e181cb168d086e4c689bb04d62c3c0c789ae83d7017406841b183b22c4a0bacb2715b62e0c5b58b9b0b2e0f7c0d1413594260ccc1a28135046227f4515821d09fa13ac50f84230f0504d65098175026a198c5174135826a01ac0d881eb13fd05d609a806b036227fc02f8a1b00ba283c2cb89fd142600f4006839906be085c0ba8a0b03de285c10d8a0f142628bc11f88aa8733286c0db8a7112ba28ba1afc13500d606c44ff805d141e284c01e82a1145e07ae2cc81ea843704d414183d904350a8611f85fb1c710a0e2b782538b320bca10dca1f026a01ac0d889ff00b6281c02e8a0f00be286c3e68429146e28bc2cd81eb8cf6178c061864a826b01ac0d889ff00be286c02e8a0f0b2e016c50389f713fa284c0928a27038a07ac11d823f047228bc50f83dd0f9a28dc2d082530bde178c2bc8ea10abe28cc3438565108e2034405880f1baa201c32787d70506318c5058a1705aa10944b985e114061f0c10d813505420e6437c835e84a7289c50f8a130cee27f427e8345066613ac1188a2b08460874208891883d727fc02e8a0f1426289c0e2805f1436165c02d803d032e1e4432787ab101607ac51580c304a6287c0e28597108e10a42b28a2f14660a762f182578b423a82129ca07141e286c279833b068213e451b8301097e124c16c898283d70874335827682eb08440ba41b1815e03420bac2170f46282a0b7c48703d503c6097812b003e21bc0788a3c82a712e44e5409f87e6039a04ec4fd09e613ac27c8a51042e32e2035ce3b00d5026e066825880d70d1419d8131025a0274035809a8127031c068406b80d6287c04f8b77008a111c0498a5504a6054c1a2812f066604c40b78e130456000c10b817503d23ae45af8aa91bfe39ea0bac003042e2ddc0b7859f025e13cc27c8131003205d440a84af097e2b4c5d38493124105d6001821716ee0114199834116be05d41ec8e8f17460b0c14e891a82eb085c037874d1baa39ec577416f825e04c40e78256813b01ac50f80870126094c04f81530ade19ec04e81b703861d9458d409d813a021c2f1809304a6027c0a9867b0b32192c0358a1f16ee01142238345067605bc12c81b1163505be04385e30126094c04f81530cf61664325825501a1027604f809304a6054c0438345025e0ccc09883d9013a3794115406b82de05d4223843f0876024c2078253013e054c04384fd068a04bc19984f309d613e40988de504563ca424185d319722e1c0e7821700d61d4c3d645d389fa13cc27584f9026204b4022842908562c2454781cf042e031c03782370dbd120e2418a50888f04bc0988de510dd05d60b7840f0126094c04f8153010e0d1409783330262286c6f2822b1e52111a0b7c12f026205bc0ba8de5141505d60b7809f143605d4223c429145d026e04d80d082eb0ccc1a281690456024c0438253013e054c2b785dc813b15bc04e416f810e024c129809f02a615bc27e8345025e0ccc27984eb09f204c40b783d907be29446f2822b1972073c10b800700d62e1c04ec5e30cf616640ba862280d704c409686651c6a09dc7678a7e800f00743d487ad0eae3a4c04e800700d505be0498253013e054c0b7844714a1120e2148a5e888f04bc0988ddd010e15bc1a2833302d208ac21485dd14bd05be22380930bfe) (ReplayFast.packedGroup 6 0x49400e8a59148229141f28589034603c45264125805601ac01e81b1030a017402d8653010e0c1c2ad85e3024a0ccc09584eb025a0eb45a389f904862c8c56b8b9700de165c3e68425084e1d2c5e2864f1c3e38240cb8c63078e08e411d82d50206122c1af43ad8ca601ac01e802b06eb0f94754435f909621ac289835d10610c1e5bf8a5116ee00741f58ea885f70ccc27582b39c1213cc19d8714833f067c3254279905e2f020f5c1eb07ca090e1ef8b9683d72dfc1f58b76836301ac03480968337164471c8197048e29da04bc05f01a102165418ad314aa2c6c0cd801d010a08f404b419b80de35e40784175963608f4541402b810e06dc0ba802b06be066c059806b00ca06be0db81750056066c059806b06be01740d781dd15122dfc2158b96835f05d4015835f036e066c059806b00ba2cec53b842b167d066e0cd8b4703ae2baa0cdc1dd039e2c0a015c175005606dc09a8a13144e02cc0e88a0a82eb06dc0ba80b300d600ac09a819b03d606c20cdc19b0b3606bc0db856f02ea02cc035800d031213cc19d84f914e23c4c64f814f1b8a0c5c36d83cb05fe12da0cdc19b035f00ac0db8175016604d4035806100c6016c538875312e2070c53b84311675066e0cd85990b3e167401581b702ea02cc09a87650ea5066e0ba81b7016601ac0068c9b0ade06241a084f9035e066c6ae41b1848606c458742438386071c59a41af82ea06dc059806b001a326c2b78189005604d419d834104860bec0d78a710baa1d4c1fa8764835f0d1419d805d035e29c412f42438ade0d0427c819b85721a5441085d0816700cc05941758ade00ac0db84f30676066c1218a131416073450b881514e228bc13c8dc5143e05d46de8429143505d651b8a0709e613e425c81751445090e015819b036e090c575896d102a2afc2b784f3067613e453882791612371458682b31b7a12e40ba8b008567000c58484fd09e613ac27c84291971090e0db81d3039e2cd4538824304f30d1419d82b30f4212ba121c33b09e629c46e28b4f102a2b142cf856f068213e45ab8885048616343848b3b16a61a5424986890ada1ae42ed855e84872d5c40a8ac50b3e15bc27984f912c23a3c33d8b4f04260fd45a184b902eb12240ba42138eae2d3a0cdcd7b161e2bac0de8a1282eb1c244f3415593c218bc4ef40e582aa0394513415582aa2c8c0de8b0282ab072c0eb8ae681cb283c0df8a0a816715ec1148186805700ac02a8e3a805702cc0158399005603940db81050102014c02c817516be29ec2158b5a820b01e471d40b382aa15bc07281b7066613cc19d834109f200a408284010102014c02b805905060bdc74f82c50312066c05984be83370ccc279833b07423714005819b060e1a720cdcb3503722c4a082c3ff01ca04140bac4f306760d0427c80cf00d6015c02c82f7096e066c10981751582070456242139686070458f419b962e070459d4175890e22e446882cf07b62c6a082c10515922d8c1a284f3067613e458980cf019a2cd412c806b14f608f402c84b716b6121c44d415582aa03945b38105168e0704591415581ca04140aa8b0f03922cd20aac1db038a2c4a082c0571c750326064806a81cb06dc0828e3b00ae01545608ac5038a06e456b8abf01ca0552082c10500530034014806a82370ccc27586270c4a15dc3804105820a38ec2bc80fd036e13cc27c805300ae01640ba811b14e2327c25f800b032606e44b84193967e1a1c53b411b9aea046a0bac3ff1b0e046e5a383ad161d04160db834509e60cec2bd8e070312061c15b822900d6014c02b825901ca04142f1811b0c2e193407f8714823713ac27c8dd9062a0ff423f410580d6014c02b811b020a0164343411b8ba629da082cb3f163607145cb40ff8b42192a072c3ff18d2185c2eb4087810e2e6a05dc56d05461d8a04bc0bb0e95019e0e1823d059e019c0724087812e021c0678a5c812f28ac5a58105012e2a3401f80ff160e00840438a5d006a0f641ef83eb07d22e0c5dc8baf0ae613541dd8ab308e63abc5e541058262021c52e803502560d1407f8333045a02b42078b071696073c04b8a8d007e00844fd8125067601bc3a6874b0e9e375432787ab0fca04145c186790896041c593825913423b2c11e8bb90a96064c13c827707e205cc13e834f06ea084c47b873f0a0e1dac09c4107825e04c4032801881ff04bc0988de501fe2e0c082c09708562a3207fc06315b6017c5468059145600f407f8107164e0d1419d812d020a2d2c12c823d038623fc49383cb1252040c0cd4105951a2b6c07f8107164e021c52e8033036e04145dc858b03462dac5a5823d0ff619dc3c887950f563a4c13b806f0422007c73582b71565041656d8a8d164e0d1419d834107e207bc5a5825916d60bdc11e82cf130103fe0838b271c2600f408d8a2b07be0fac1f480ff17062ee45d78adb00be3b6c5468ab3003e05d40db81ef0c6e04145b541758aea36f208dce1307b2021c52e803300b22e0c1ee8bb903e2326c0558c68820f384c02e8065151a10ac5c1410183be000204bc08701962972043c095110e2a3408d87330f4628ac04381c31695021e08387a31456221c546809504862ee4043801d008601bc3a58e1f0c9e1d340c684fd09d60254211812b025a017c02d8b8315b605d42cb8c63078e07bc08181011206)) (q (ReplayFast.packedGroup 6 0x61400d802b010e2944141801d00de1d2c32780f8824b103c035803d01c2061400d802b07e20fec5288b7b003a01bc3a787e50cf221da07cc03d170e38e458b805d0dbd03860c2811b003600ac097812b01c2007400f812510de28f47638a4d00021d443db819f0d6a03e20cfc01b024a038400e801f147a3b6c52b802b00021d446e58a5508ba33d2092c0870236038401081250006032c21581a282df19240cf8620824b021c08d812b02620492070c0e102de0efc06585e10dbe10c45cf419b83ca02ca070c16f010e006c2b785e30cf6038431080ab0c45038600d80870b3219ec2f180e082df021c00d816f0bc619ec2cc80e10335067e2f182fa833701ac043801b02de066c02e856f0b32178c33d8045005601bc3a787ab0e96193c0c283450666188c108822b0c9608dc13a847d14e207bc1cd8b12833716642f1867b068a0cec70e8a710b3219ec2f1819f00d505be0cd802b030a006c0b784fd09e613ac27c81b1151e10ac5cf41b1885210c4541416f808a01bc3a5864f00d601740b784290f5905be035805d00b60efc1fd816e83370114015806f0e96193c035801b00d2021c14180d100ba016c3e184291c3e193c022812d16562b742cb8c63078e040c4334185810e006c2b7819b169e16640c282f28337066c3ab418580360fec59f808703362cec00d8b43030a01ac2148b4f0bc619ec2cc842b0c96030c53b4185967e021c08d819b167606c4022801b0ade01a4015812b0262061421080ad042208a4575806f0f0e1d343a58b571baa387c2cd81710a9615b463083c716a62b143ab84810d162d3c2a682ab0ba2178c72081f483630f7c59f419b83360f640d8805f14ee006c0438283169e10bc59f419b8362017c53b833b0236041c1a28259161e010c00d859d0056021c0cd8a491bc6084a0cdc1b10676046c083834500be0964587804300361674043802b030a01c43a5864f0336084e2c78b4e8363006c043884900d5046e006803500d503c6065806a81c30ccc27582b30c91006e04380e1003601ce1ec87308037038400d8b470056021c097812b026215e401a84210e620ef4056821104522c0c01080731646041c00c8b7f007a0174030806f15122b5c3a6874b1baa387c0b884311d2e15b45de8bc50eb209e2039c02100d2010c037874d0e96375432781710a9615b42c9819717822a2411b84730cde100a00dc0e100d2021c0958131023603c400d8021084201ca078c11b01e203840d88213006a041a0d8c02b007a019402f8b3f03622c6a109cb1b00862cfc015858b1ba206c65418e770ff5046e070803501c2021c21080f1020e06c4070802b025604c40568211023637ec3c58e9300de010c01f80cb14e5046e0438131025602b4114810700562bac573804300de1d2c32787fb023620e20d8c0f101c200ac043812b0262006c0108185020e19dc21080ad042208a457388a91a02046e0d182370cdd03c60708069010e03c42f1811b0362006c010801f084204ac09880ad04522a642bc8731077a11d42014073815a08a403941b1836200d40158087025604c45bb804500de1d346ea8421015a08446fd8242836300d401581b10e9a01bc022803f019629fa0d8cdd500d200ac04384fd025613cc27584f9026215e42108731077a02b42018473042208a46fd8cb9161601142c4856500de2104423411b8056021c0958131167601142c4818500de1d347498dd5102606c421080ad106616e4329811a836300ac0438211045237ec5754185825604c40c240f181c203c4109823b03622e1c2c2865f0056021c0978131006a00640f5803d1d1106c60158087025604c4022806f0e9a375416a8035036210846fd821101590b5601580870cbe10a44698035048710840958131015a08a4001423b810e04bc098801b004206c40f584310e1a068a0f5c4fd025613cc27584f90262049465c41b1825604c40928b08834704ac098812514dd061600d818481e303c4109418580422bac092c421045202b2078c12501c203c45c384fd09e613ac27c8b9f0856032c54740f1808600ac043812b0262197c71c82a10f2a0844749806f0036108405640e180d606c40c2805d01c203c4092cb17165610a458d40f1805601ac0c2805d01c206c40f580f100b600f42c5823b003a007c5248a511482049452f8a3d0d82068c2b28a4d0eb6298a11dc06b007a00ac037874b0c9e20e411d823f0ead08ee035803d0056162c037874b0c9e06641668e1f0676016c2798b8715ba1f341e38bdb0902371436d40f180d600f45a38a5916462ef400e8afe81c303c404385e300d6061402d805d036200ac121888301c22dfc5918ad70f9a03fc5e240e183620614121806b00b600f4006802b04761e5474987d500de007400f8a51148228f41cc858901c2295a11dc02b0362061407882431106021c2f1806b00b6017407f823b162e2b3c74e8b8e847701ac0c2805b00ba00f4015812504760074037874b1c3e0b5433b8b1b15a61f345d342d5958a3a5c5ab42438bba2e5c1f28b7681e3021c2f1806b030a016c02e81b1007a090c07880870af2157a121c6530056168411d8b7f14a22c5c5678b77171e00741f58e771d3908ee0158125003a0dd41218b2315ae1f345e2412594b229045228a6507ca1f32078c65300d6061402d805d036200f4006802b060e) (ReplayFast.packedGroup 6 0x2086160857f0589207e38f89c2900b08043d647fd8c5a1a0a2e9c5d306951fee28f86130e09088e34382228feb15ec6d247e58b9a07ea3e1c05b02311b662d386d88f5b18c412547a38d0e08823d0c1d51a151e7e1c483a08f332ffc5f781d518051d3e2cc874e833f1134296819e8f0f1e1c665879918191e1e3c381cb03ae32ca3c8c22705851e2e16b879f0e2d1356375836709aa08b427582b90e091e1e5f881bf17f91d961b386ad0c361bfa3b1c1d903ba070c686435d86ba20123adc53918a91d662f184d48eaf1d4c50c81db14511d4e50a8b3903be2d223a7c59b0e311d3622d84fe8e731ee409f8da68e67015c011470d87b216ea2eec3910bb914f61c78d88895f12bc4f5405d8a7a0e4c02e46d38da61c6237cc36b0d711ba639189e88dbf191c70145dd8c8e19142ee46278c2e08ba24ac61515f1017602e862709291ae630987028d6b138c404469d8de208241a54287825e0a1c6c4469999261a1e3cd877081db1ac416240e981d203b400c466f8bc608b202ecdf51b82017407c46378aa63c52313c4bb1b8201840ab462185121a5230fc2c3058a00dc0c345e1850e00622eecd890512157a125cafb0702092a2edc6430d05120e36884828ba71024205820e8ba30e4437686d10d9631ac1a545938066326a2c8c3230b1f05dc0fc458d85120d2a2c2c5570aa61b7226ac36709a915b60308dc08a9b0604117454b9b060e72289c0350779142600b811e835b015c0d644e1840a0d9c00d8d8f0455023e047820e89ab08b4154c2a9069512be39489e8892b14f41c987188917191c2af44838d96157a23ec3790299118e3228e10884f040c296814a82fb05f40fe43cb840a1dca1d6c699100d0e66102822c86eb18f4320855e86e7009c757435f8b16120a188c35b06210cee1f18786864f162442343078aca207a17fc01f0c6d0bee2b982fe85e7010c73842e180923b2a16fc6e90fe90b561ad821a82eb0d740ba42b380a211f2155c5a31c310a0e01c84d484f307144d04275809e3a5a070c57b01c109b601d8bf684a7148c658424387fe31a211dc065105908a601d8e6a843714446a642138a22364c6a641eb833a399a0d8c535071a1c520d1c6430e2d067e24a814a83370e2c1364193880e1424270418584b6097c044870c82eb144c09c416f86720cb40b4c617046104d602e8e58824b187c381411b8722190c6d341058a5e1c5438883730c5a12ac0a640f9872633c2070c0330452062a064c417083a13fa04ec5770751025e170832705bd01ce021883880ab01546f44067894a1b6a01ec00d07a500a602d80c68037021c00d803d026a00a403388491435019e01e801b143e019c0704029807a006c0148135010e01cc201873080e7006c01e8a1f144e284c33b806713fe04d40158087025604c40398107141e08f44d0879108421eac056821104ed01ce01a813480cf006c039803d807a014c064403d805238ec02c803d16f62a1c2158b92807b00f471d805700ee015402c84f309f200a425b833b068a0964015806716ee03e456984871251019e1ec808707b60f9c53f8b7f050610bc5c3403d805638ec03c807710e500a601e802900b238ea01ec09707de00a608d8e3b0052019c082802b010e0ccc1a0805700a605a401e8b1716ee29fc4d0823d0cee1e443d582770af23a7c71487310422027423a8187031607b4162403d80560414033833b00ae0d14029825909e613f402a808709d613e4096803d150629cc53483dd08521f345478a930bc6168432885790abe1b24365890e807b00ac082806702d20cec02b834500a6096402a803d025a0494015808707ba2c6c56985791c521cc44d0847514aa1e3c67b8aa882d30cec02b834500a609640968b3b167e29dc1ee812580ee1be2033c06716fe006c5138b97024a38ea082c10502350496029842b1511046e00d81351436287c21580cb13fd03e60ba8b3e81c310ac4ff406787f6019a039c0cb0269019e0338073012e01dc2eb40978036021c398813480e7025c0434067803600ac043834509e60cec1a084f90cf63714033859f0b36170c12d80e100d604d40298055097e0c040398e33032501ce09688ff125a24a410d892480cf021c04b80870e62021c2b7801b026a01dc2ea401b810e019c00d806901f2017403980d081f30f6404bc73100d5006e043801b00ce0f642b7825300ce025c3fe808700ce025c07c83d9030a006c034802b0e623b6c035803d01a2016c09287951d26046c00e801f1479049671c87c307be2c5a08dc96707be18dc56740f9970e0f7c5cf409780d203e404b806a81f3019c1ec80e18e62021a042c709130d019e07081850236006c043806701f22ddc092819b15e600840428b870cca00ac043812f025604c42108019015a00f402e821100de29fc3a782411d490216043801b00ce15bc2f1867b08420212092c0e101f2019c08d8087024a05a40f5412581f2038458b8043030a019c043801b00562bcc010806f0e96193c71c8b870bc619ec2cc80cb068a0cec70e40f980ce006c424808680cf01a403580970056046c0c280e100d6019c07c803d010e006c2b7806914a20074037874b0c9e034402e8b171c722e1c2f1867b010b16640b74067807a2ddc52a810700c6017c00e8b1b15a60214541806716bd03e60358069024a025c035803d01c2))))) (q (q (q (ReplayFast.packedGroup 6 0x120425384c71641012e04f804b00fe2072025c1b703c607b40a880490c9e012c06689ac8097078c58c804b135f033453a409f836e078c0f681510092193c04f80cd135a2c640258a74935b09e40288a80912b2d740288b1483232c740288b78813f033404f81b703c607b40a88049068e0cf412c819100fe22520c8c1910de21bb453a8241165a1f862d18650813f01fc0f181ed06860cf417c89ac8093193c19e834316222ce42c587e105f22d641688e4918c606540248b3d14f21bb41f9809f135e18e45a847e18c9e387c3f08b3d14bb169c52f47e18dda0acc6318a17046e0b342408eb516a210c40668a7882a307b40f181f1036e202c0a88b4916222ce43f08b590b16206c5aa86f10b7e3a842d08b510cba2d023f0c58b10362d542df8a5f1d3e2d145a08ed10fab197459e85a316a1054640581ed03c607c40db833d068629345b48b2514ba2e0402887e10d761f3472482f915b21e543ea8a17090204740a88a8b08562e623f0c1f103c606dc0f6880b149a29745c08bc714d216843f08a6494d32efc2148b9894cb1bc4377855e8fc307c40db81e303da202c5268a6516d21e9c2bd87e1177529960f88bc703c62c9437886ed046e08fc5df8a638b42194252fc6f10dde16042af4a5d83e2078c0f68a59964a2da4378834709f61bbc1a484f1067a13a41a1858107e624042af8bc705f2168c168825b177e08fc4c04a4d8de21bbc52685810abe168c52444a38946206c5e64a4d949a292252bc5890b162c6252ac5bf0ca61932526c6f10dde16042af85830b4229342df8677163929365268a550b7e19dc5d48ed116f129562df867716c12936526805114aa2d945ba8e9f060e2dca52ac81b14aa2e545db86771031295674f8bdf1032294633b8ba4949b2df440d8e9f171929266fe8ba1148b19dc2df4a438c9e09e45968431163105c610c81709483086461e4a3d8afa280a51bc58b0b7528ce30b8680900b02e440245dd8dda1772019c2b9006528be33282a0945710242114a27859a193c6314a1f803a287a511c043143f070c0374a178b2e391a509c2370565283e0c781031949282e1c483610741281e1b286fe940714542668d8486bb0d74770814a93ff0d9435c49fd8722369a4fdc59d079d27e63038e1093ef02e425547ad81721eb23d7c357026d1ba639286e888c7083423142ab851e1eba031c06305550d161a2801b0bde0ccc11849ed8042000a236c38308d91cde028873684270d6c109413986b604e24f5c1db03b207345fc49e9981606f468349798ae625e24f0c4730589270e2d5855e937700d41dc45138842144a4d0c825096926361b587049313010c40c498781b203ca4c1c1b9039e300248fc3a50abd1d5e3c382a9169228540e58b108ea71d5c3a946a985121aa23abc75703b207745b447638ec6247a4bcc035077525d61a8813892e7086410b8c4e92e315cc1dd417b82f600e4163426f86b609bc109496f86d6340c38247638ec625bc0e281db17fd25be3b18c03038230524b6c0f30581259e30686130779258e053801892c3047406f46a98d5230ea4aec6a90c3d24f66a78d5f07ca308249bc38d0e3124c62bc83b48a2715e4289492d866e0cb416449298eee052a154c2b105511fde37682850fed1e664948931125a06fc0eb8798926324a40ef81c90f3124b65f981cb196924a6494892d0376074c3cc492d9a1a06f460a492999b632f40e38bf8924f238426188dc92430cfc19882c8923f247c6828d0b03be2ff248fc91f181a0724603491f8396071c68f49099212270248ec575193d246e1b4812b0bc317841a549198ab6154c358490f988e087c6644909898626fa262c8e1098a2352076c2c50d162084076450980261422343c52d05bb3b84213421b813217d410d42a5824e038c152852c84a704b416e815680eb094c03a8af8805713ac343802a920b14747078700905f124c64b46b386960b8c12c451b8a463822178c57f0d650b76148834a8517005c145851a852b0dbc417429185e2036c349829084430dfc16e413b824e0a54110813a854f09f4153490388aa13fa16dc23905b524062d38e248df708041aa873a86b30d6437d48ff8ab63aca347c68f0915152e182854a91ef15f435b42a786ae0a9c29648f58c12186c241478b9b5618243c548f1865e08c2469c22d0dfd1ebe22c86948edf0db409242a781c60a9a39fc6130df91b4e2e686848d0f17bc618449186ca1c021c2c38d0da50ca61c2831b07410a6e2ce855e84430a6c14b849104410a561aa829484372f3c343821a83d7066c19f81ea854b1dac3b7873f0f5e0a9214ac76b0ee21cfc3cd8329052a08820c4c57b03112346145834a9173075c68f4189805a0622455c5ef0d091f760ff873a8a5b0d5c28680e3026d109e1bf842685bb040c29682dd0fba052a153cda9054d08b6118822d006700cc6be448b8c8a122a454c5cd03f9226e70a82c0910f0dac6818885858a00dc16148838a620e0c0a547d787061f5a43bc3c9080521ce2ae85590db921be62a8da70a7221262d486dc908f14e438c48399a42330c10f8c4085830b0441081868c4715ec311411183420972085c11102160062419c3611b6d1636377858c906316940d944af895e270a40fc81f13d520be2918af90f16178c38b481f903e27b22ecc68b0bb21ac2416c45709fd) (q (ReplayFast.packedGroup 6 0x1bb418683c50b46157c324857b0d090f1652f81ef1702165c5a4802d1452010c0db85a1178e1f3456c803b078a288c3a5864f1c3e285c0cc848109270b3475343c580b6007400f8a5b1cba2ac2186c6f1068e0cf437682591516194421585a31701062e1ec804903de00b4514818b061a0c4e17b8b80861b3a1c02481ef164a00b451481b709d213dc025822905720adc120847e8317297c2c0804903de2c945a486f1068e13ec1a484f1067a13a41a18ad9061a2e0448085a306022f1c12d8bbf05b2062a186c1ef005a28a417bc3df173107b670f8a1703c7120475341978cb20a82025ca5f0b462efc108804316920a843328b98809300b40fd819703da297c2e1859b0b8a166402486eb0dda27444e9871b139d01261a1833d05f215d414d8e870092012c5c8404986860cf417c833507c60e840f18edb08e60b14186804916222a7417b8b2e861b2d6455e8bdf05ef0e6c14f899e83c72edc0248b20832f078c0f6802d1452297c5088a15068e0cf41a1859b0b320be451c825b032e28c214dc6f10dde0a6a169c01d003e28fa05ac5810dde1bac05a405594be160437884fb069213c427489010b4601545ee86550105015652f85a305a62f2459685630086200c1ec83ed1d0e0154042847315720c4c5ec42d38caa19745ce41ed94be1bb40f18b690b86166c2cc8b3916ea2dc433187ee83c700b42d781fa82a7278474340b588e61ac202acb7d176a168c52f404b868e0cf412d8b3d1632065c5c4404985a21bac37689ab136a1c7c4db402d836e078c0f6804907b2012c02a802d061a02d41a1833d05ee13c437684f7096e1b6a05ac3d91146297c7438e9f08ea02d45ae8b1909722b4205ac8a308ea3a7c1ee81510b42295c1a1833d05ee1bb436d8481016a2c4459c8aa10f6a2b1a05aca5719320cd41a182c502a602d454e8af1165d054e58a8b71112a38e205ac051016a2b1c71c8ade805b0154025804907b207b40f181b7005a054c27884f7097e3a1c74f845d08ea0b4c5ba8b3315ca2af46f38bde85a70cd41a182c514ae0cf417b82d3162a2b345ae8aa316e6035439b42d394ae0f145618b19153a2cbc1698493053e26621e2c2d1078a2b8454b8ad10aca0a7c344882718c50f1623887930ff20f1424984b9971a379c55343c585a21bac3da89b313321b1434d8aba82a713c427b84bf06860cf417b83c516fa2d7458c8ad117220b3c41a402d80aa01241ec84f109ee054c02a8059005a0d1c27d834309ee033c0668dcd0032037c042c5810505015602483d900aa0214120c4a71cc502161a1833d03c607b402483d900aa207417c83470dda297c2d1825b04822c845a28b65176e2ed4168823f010909060f1805514be168c02483d903da207402583e7048112ce4bd899304ce2712120c347067a096c1a182f917522d0458e8b611742065e168818b847e261202ac04b009207b40f181b704820f6402a8e87095211d40c54055867a0d0c0cb82f900aa09040c5ca5707b200b41a383350686160474383b91d3e1174162818b0b9612cc1ee8ba902a22d840c88b1d15562e94168868903320a7c41344b3866a0d0c162833d05f22d7459e8b1917222a9c5c68b7905a20a7c33b899a832f065c120c241078b0f841ee8b9484832df41f38b78832f295c376819716ba2cf458c8a5f0b422e2432f823f0db60b341e28194832f0f6437786ed07ba1b5c01683350686154c2d084d91682064458e8ba10cbe3a7c23a82a1058a08440c541518aca2e9204fc2770f4e1eac327880f056616dc2b28b2e809707c40258b81173203342158a8a809f1bc437687e0809707c40f186f1068e0cf437680cd04b21f845cc8a8b085e2efa024c1f10092013c0258b80809f01240f881b702a2193c0f18b251692387c37680510b2e0acc6318a171c720b8411b82cd013e120475a8bbe809707c40f181ed009229645a4404982a2387c32781ed03c606dc378833d0dda0d0c024804b05ee013c2c582790482065c37784f10dda13dc5668a6b00a612cc5728a5d15a212dc02886e11c72168456f44b395aa13c427b86bb05a23b4425c819515a208fc6eb8ade848309e42c58241159a29ac2598ae505a2318c0ca8ad1047e0fdc0738ade89671bb44518ad100a20acc50b8e39046e120475a8ade8483162c37886ed032f01346338e9d032e38e45b88b75046e298a027c1e306860cf40f6804b05ee054470f86ef0dda2b0c1208a571632013c13a83c71666120437085a1165a10a458e42418096078c56181ed162a0d0c19e82f7036e0544024834709e213dc52f85a70b462ccc12d8b2d05a6090459084b9106d09061fb8981048226ba025c04b0137160c52f404b836e078c0f681510092193c37786ed0096026c13c8199059a027c4d685a709661b824d6ce1f036e193c71c8199059a09e427d86ef09e213a437684f7135a1b842d080cd151d26b624083c7098f0334540409f83da027c0668a7c813f06dc0a8864f1c92033454a409b809606dc0f181ed02a2012470f833d0686027c58c83c7090226b404d82f9098d026e3788347067a1bb42d0809b0ca126b652189ae898f078c02a8a9d163207b458a81b702a20124526880d1c9e387c5998ec5164201fc7438e9f08ba2cbc2b28689053e1a8a04fc1e303da06dc0a88049149a20446e58a5f0aa60fcc25e845d1cc6) (ReplayFast.packedGroup 6 0x152425140338b02040401684fb09d213dc6ec8e871272108c3a98033006e1d7a251c6690b5e0c9c034802d040616041368403032a128c25c894d087a02ac49f44a38bde00b4251826c88ef00dc23f4327805a11dc193826d0bde0d1c19a823101960ada25cc069068e0d2419e875303ba1d5a193c32707f622aa251c347066a08c223bc32707de0fec2f7802d04da0d1c19a82310cfe11dc33884b903ba128a25cc02d04da02ac18a893f09a610f44a644a39702124e2148bbe88ef0c9c1f783ad967a0eae2148b50864f17bc016826d09f613a46ec80ab08450c360e5858b0cee0c32189c23f05ed0c3e11b823f0bfe284217bc1c30086374c51142b78de20d1c19e86ed0c9219342d28258828b0ba40a2427b9662203a13cc71f19fe09ea13ace1f0c9e318c50b86bd0d7e1cd44ad85f1128507b64a885c10abd079649d84d3129d06960678230834310a45e44169890a2cca0a8c6330c5e0eb44a2412380a2200a01bc0371c6104061ec8dd9020200b41ec85d70246164c19a83470b95048e016826d068e0cd40b4410182a2040409183131451054609181011c5628841f28b788203040409183d9005a09b46ec833d068e014c02b8259066a1bb42e5864d02a22de4540842f1711054619e834704b21bb43268151150a10a454841518dda1934218842b174104061ec810082470f640a8809b0245062e11f892a813700b404d415182a2012e0278581032a2c94016826d1692070c025415187b20fac1f68151031607740e58581032a2c420c5c58114be06542d18b1d1742297c2c18ee90086202c32783bf03d905461ec86f109f60d2427884e90ac216cc0ca8901163a00b419e834304063a1c0a882b908e60be45b28bb705a224ca091c04f07b200b4514826d1bb2048c2d985630b6228b430b8950824716040ca8a1114be168c51884f109d21bc427d8349120228e40278a2914420f64743845d14be160c016820305260f9c32e8a2508e628d434486a31c9e20342db81c5142901265188a11068e0cf412d8a15038a0122080c02d19d5026e02c8cea809f15d414d4049847e2492016c04901360f64751809b009e01240f2802d143a2e041f58b788137026c02780490b0206545bc409b8246013c02481e5036e026c2bf819517022cf433b8eb081370124080818b0bde026c091804f009207840f281b716ba2e0459e8cef0945062e04d8123009e01240db818b0b0206545c68cef1035065637886ef1385062e027804903ca1bc43778b81177616ac2bd855e8247013c024802d143a04062d58a5e809f0124016804f0de21bbc2c08e41146210a4510408988ea2782027c04903ca013c17b81b708ee013c02481e514be16a45e386f10dde16047208bbf034a06842c183ab086209d42408a8b02462b62027c049036e1bc437783e50b02390402780738b7e019c5a08dfd1741019e33b865d16a1013e02783e510263a4c080404f80921bc437785811c8207845b8842916c10126016804f14222c440c581b700922c6458e805b87d6297c2d18b2d19de37f2024ca5f005a013c50880491622062c0db83e500b62c8458e867708522cb42d08b331b620c3a02dcb1d01122cbc2b283e5008a297c01d8429064e2cb440588130b42387c7498b3304ea01bc561801f153a0adc23a8e5e809f06dc016818b0b1601cc50a84b91016193c02782cd1c3e016c5128067143a06541f38a20832b297c1668279147228541a3833d0b46096c5188195047e0f244c542798dde1bb436c40678dda01441f08ec5142e3aac51c405b831600b40398049036e162c50a84b91016193c13c8a01009e387c0338a391d3a282402d8a1d00a2124c24083c71c56288202dc05b094e375c0caca15068e0cf4376825b146208fc4cb86bf1321013e0ca8c63046e08fc50e804f1461019e03382cd05da39d450440678dde1bb40338d9b143a31bc51844b980e600b40248a150316162c0db82f10b6e15940448a3485e319dc510407383160bc41f280730c9e202c02481b7011212e42678b54897301240c580730c9e202c17883e50112062c0db8e6d0b7e159452842f180e6193c405818b0b1601240db86ef0dd60bc41e2ca5f06be15940a88b5507d629121afc35f07d616e433b87d486bf2d045bc85a31742197c2db40738086062c0db807307b20fac1f281ed968209e471c8ba116f2039c54240898dde1bac1784073831601240db86f109f61bbc1a484f109d21bac2c0807301120bcc4808b59060e07b2179c0890dde1bac59e84cf03db0bc45aa408994be162c0218199059a202c0448b510b46168459e8b591d3a2b1c0f68a7908562d02044c2f314f2204c749804300de00740658a4a80e7010c0c5858b009207bc0db8e3900e62e8433b808905720adc5ec8ab90aca007c186c5b91082288a044c0431c7216042c58199059a1bc427d834909e213a4376808917ba24045c4800101c31d2c70f8eab142d02260218e3904f22a4452f86ef0dd61aec74e85ad15be017c0448a61143e3a4c40983070619022602180e101122f246f2835f01ae204c55c8e9315f901ce0c581b700e608dc00086ed1d26204c52a42f185720bc2186c2f117b1062e0c5804903de00b45148b2500862d240db8b99061a2efc71c86650f2a0a84749821100de007c55882b704510c3602481ef1732062c59286f10dde))) (q (q (ReplayFast.packedGroup 6 0x2d745be8b91150212240a28ad080ab2e245ee84851769014659e8b59090a2d12019c3150b02012425e804b0b5e00b4136803300ce1f444a883ad009600cc2c08049097a07140d28b1880670c542c080491c52012c019802d04da01445d88b451642185c33b81c512a101462788581009212f471484f714be168425a8315009600cc016826d02020cf4376834300a201a402a803705f2026c33b806f12a2252c49989590c2e1afc041405189e2160402484bd1c5213dc52f85a1096a0c5402580330b0600b4101829304da040437786eb0d620142034c4f10b02012425e8e2909ee12d418a804b006600b413686ef0dd61184358806881372cf459c8b11064e2d62037c1c503b62c5202acaa715422ad455e8055153901a65c68bcd16aa2f7c59780558c2e19dc24281c5129101460288bcd16aa185c02a40518aca01a433b80550b6a185c4058b851652020c70f80511d8901a659e8b1116b2014402dc6891d8a394c35140558cee25144ec81c502d22c62025c049006600b42c0826d09d213dc025805507fe0ff45dd8bad00b6381c01b8bc308fe2ac418a84610c2e01a403780cd056d01be5928b49068e0cf412d8bbf0cca08fc4c7406997021bc4377806880b7012402a83ff16920ff45d6804b1702297c2c081010de21bbc5b4805b164a01a6720849280b707047688429178e16845df40559bb20124025802d04da00ec1a383350102014c2e582b70bae2e045458431177d012e1f9809a809316040168069009200dc02a805b0096297c2c1810117022a9c2cc859f003e2cf45c483131631016e02a802d0b02012401b8203057201a452f858304da084408086f10dde016c5c68aa70aca007c59e81dd0cee0c341af8b19101e204c72087ab1d262e2413b8e3505fe08dc5408ad105d22f4a02dc581032a16bc02a802d040612e4037805b162101be52f85a300ce00b410180550b0206542d784b909e213a437884fb0692240402482b900d200cc2c18101008608e40378e9310260f1202ac02d00d209b41088a5f0b02040450e804f032a168c50a8a291422019c51881c5061e3402024c06914be160401686f109f60d24278833d09d20d0c02a8a1d1432013c0ca89010b4628a450882f914720b44024405580d200b4136821114be160408086f10dde01542cf85ab1c821d4c5c08b3d16ba2e24033827b1bf90156034802d04da084452f805500962e0459e8b5d163216640ec8043145e2e2202ac0690066297c2c18101005a16bc3a980550166027c5298b3d16ba2c6400e867705ee010c40c823f172216845c4409f8b5e297c2c1802d04da08442c081010de213ec1a484f109d224042d180670316027c59c8b7106262c5204fc09f162233bc524409f808620645ac82a117b90156016826d0422297c5c28b4d16da2ca42d1805500860a845e44069813e1bc4377858100d2390452f859f0d060eac249802d04da084408086eb0dda019c0ee895504f2254a04fc6f10dde16042d9806994be027c0348a1505e219945148599146101a604f86530066297c080802d01c219dc33281a1177e2f24034859b016609d45ee801d067611145da83fb03ca3a1a0d0ca5f0b06040401686ed0b322eec59280b314b6007474582f681c3011404f86530066297c016820302021bb45a68b110166292c00e80e11692019c25c806f0e96193c509864c81c316643308b50813f297c04f80e1169216641d540e18202297c04f80e1008a00cc01686ed034216642d08bbb164a2f1c05981c3031601bc3a5864f1c3e318c50b86bf12b106860d280330b0200b413681010de21bbc0e1842917922efc0f68dd90c2e24e2070ca290b32133a04fc09f099e16bc1df8a5f0b5a00cc016820302021bb402284b9034a0384037801d04ea02cc0d040e18e96289c0704275885229820d2c4291659027e2d7803314be00b410181010b42027c02284b9034a2ca4059818b1d51069601682030b5e12e40228a5f0b420efc0198101047206945ac8819167239dc17941a58202069451142398b5e1604080802d003e062c0598083156a206401b8b6c834b0404641418b8b020404016801d05a600dc251409f94be168431680330b0600b4101829304da08442c081010dc627d450a8a1114720714028881914320ae401b8a35140a1a241838565013e203440582391c9e201c70f86a10d46285c285845f091e109416f87c48067297c2c0802d0bde00cc2d881a5145219a40c582751439062e50a8a29068e0cf40ca85a3142219fc518825b038a062a13ac02d04da17bc1a383350462040452f80330b62069451486690ac628542c186eb0dda0efc2db8a110b2e07142d085b91472202c05582748b6f00cc0d285810de21bbc2d9ce41099d0696016826d0bde0d1c19a81a4832f065c13645b1805a09b42f78347066a08c40198a5f009e16642cb80ab0485165e50e84cf885228c2193c1c91da100ce2f783270065128e52d8a4714ce26245274327805a09b41a383350462297c34285c1032f02ac6ec406996a2070c5964033864e01a42f7802d04da084452f84a30096133c0cb84030065065e2cc859b0b3e165c2d8819708522cf22d8c4291631065e02181c3032d165e27884f7096a2d445c48bdd176a2cb40e18575890a2522267c6710cae2d242cc8b5089470c9c03485ef09e213a42d786690066) (ReplayFast.packedGroup 6 0x21ba236c12908d90aa601682a88b730db43c545b78a72380c25c84a28b6b14e425187148b6714e42d8c36507120da2146c28d0d290da622f8e0a828f0da40a345ad8156189a2d1c391069509ee13d81b9039e2ffa2a5c3790a96109a0a8c36d02a10d461c58300826f0d4428881368b2f2f542a44191889a06422c1c267073915d628f873e8a9f099c109452186ee084a033c4cd00cd051629181448a1b119c38941c59976071467c450b99ba348410b8c4a89ef09ec60381bd1a09019e28a806689e314644b486131011139e29a8c7e8673180419c8dc509c613bc6d583310bd90ce619683391b56139c2f644e9890637e2267c6cf09250a9e18282a6886f10fc21b44c784be0ea412c44bd89121daa25cc20d13f1117e22f871489471b3c364855e85e308146da82591b320bc411544938a721c42247c36b0e0112266c08afa890b14d428c871508be371223fc9f715f5064628680e3032111de17481ac88cb14d4326445f8b4238346d5444580be0f42218c5e30b46157a212c22900050f1629489290a850eb636e87f70dad02362f2808d081900061ef8000875707bc48e435f87a61564206434988ea37ba1a3c02f076d0d0e0168b5d03aa2bda19ec04507c61bda19dc02d03a2077450643278df61f2a189c2550ca10c3e0dc81cf14210c360168b1115da06f450a43078712211a17cc03b04da339c62c42f78146258a179c909118d0bc62bd83a88023004473e42e78a6a1c42172c38d1b890b861c4827484f3321c13c81cd03a206e4686427984f206ec3d042df8712369a169c21f042e34b2168c2d10ce6196c6b742d19ace19846bb42c18c521a0215bc003130627a2150c1cf03720744601427b996a330c0e18bf284f334140df8d1e82470d84091421b86b6086a13ac3650741092e2fa8310847f0a14160423986fe067e081819e82a70e440a9421195f607b63bb854283cb0c5c50541db95f6101c05c843d095506963098af883430db430a86fe83270db42ef41918a5a1d24232418b84ce05c610081698172092a0aac51d0c2a30c20a9c64304bd054630a8398828f14840548146828b0dbc0a34123862e1f3a080c1e7036503863ba8192816b0de4109409f8a3233b204dc1d103723452042c533096d01ce6948cc5043e310a037c56b02e1019e299854880b7085c6284055863a282a028c51f0e01013e29a896880970b943b440498bc6179c12f40378aa61564312403385c2153c2fe402d89ee13c437786f1005a040413685810406297c149803300922e5401b8b610096117418a8b41009e2e640ed80510b5639042d48b7917421f445d484b50cbe15d2028c6f109f60d2427884e9163a014425e890114420b9c5d44051963a076c5bc81911da21d9c5d485a11741013e0198b41006e2d840248b9514be0404027859b0b3e2de45d48c3f1639012e0198049172a297c080804b1732013c2cd859f00a1012e0198049172a297c080804b1742168c2d285a100a32de40c8873d1751012e019803716c200b41018293020218b45a081db00e620443db8634806f01240198b95005a080c1498a5f0b0209b408084e909ee0ae401b8ba508fe2aac18a846100962e642b280550fa201445a040558b4616942d08b790322016c5d4405193be251c32f81c51742169458e404b809200cc5ca802d04060ae45d28581006e2aac23084e909ee11fc7438a5f0dda16642e0815517410126024803300962e62024c049005a080c19a834307f63b6c0a9404b806602d45d285650b5e01240198b6114be160c01682030b0209b408083350dd61bb41a18697058a021423a8b79062a38a43a98b410b7620340258ba10b4a168458e81231751012e2d7862d0cbe1f444a9815112a90126019802d04060ae45d2804b14be01242d48ba90aca1a2437886ef0b0239045d0859f0b060a4c13681010dda196c38485b5101a393c351845d062a38a43e88a2112aa07745a0404b94be01242cf8033173101260198a5f005a09b40248b990b320fec6ec8a330bad01260248033005a2ea410182b9174a1a2458e8581006e2aac5a08293020215940e28a37101a204c7278e930d4611747438e2907de28840c88afc809300b410182b914be16842cd85a7006604045a08b79174a2c745cc8ba10aca1b02019c02d04da00ec0808347066a0124025803307fa376404080530b960adc03389ce8067012c52f80e100a216a4034803280a3297c016810109e213dc0288055129624ec1e484b480ab014402580e114be01542d784f109ee019c03485ab096a1a0c4f1406980de2c440e48b3880ab03840258a5f0202168c2d2806f01362d12028c0e10096297c019805100d200cc070804b0b020152034c481013e01a202ac05516a2065403740518b4616940378050806700cc016810109e213a449d83a31282152421e894e81c300cc0248581005a13a427b8e0708ed027e02483f3139501a604f80488067012c2d78049005a09b41088a5f0b02040437886ef09e21bb427b84bd062a38a40198e410b52019c3e884b500d225544a4805100aa18e4680406989e2160402484bd1c5213dc52f80330b5212d4016826d009616bc18a86f10dde39043e8806700d227640708b51176a076c5b88e07006e2f642308ab881c3160402484bd013f10a421784c680d313c427b84b500a2076c02a8429085e)) (q (ReplayFast.packedGroup 6 0x232c0bcc72d11cd02860ad80a082a301fc06840a190d217740508413072214e41df875b0e2a1c9c322864702a2146c0bc88e6877f35fc05085390a52140c393878d0eb6057c0a885b30c5a1394308876b0eda36043ed88010a8613042038433077e12dc07e814b06fe22f22eec0a10c12104e47687210e4a02842ee88cb02be222c42d861101321dc43ec84128c971db4308c88b05aa216a2eec7251196047c130458d863a36da088c641022113861c58e4489ab1904325424b83560972116c0bf018600620c2c52315f200dc15741798e5a25ac12588f882a30e4429c8c550c8a16d438a86c90c8e1bac102836d02a21cd40bc88d2830314fc3d586e90e5a27c20a8c36d07220814143815109d6006c1a285ef014a1dcc382818503021a9c2454151872208142ee8ce70ee602940c08756823f0d946db8387040a06840a88615023e08b40f78684898f0a1c26a85ef0c36006c270858d102e030c263411f8c2a135207fc8bd04fa22b2050c89d11b60284326811f0b66148c30880ff02b623ca07fc611023e028432686f10d8a086c07f86708d8b056c48946118142184408f40ff8a720e2438a86cf0d9216cc2758e0b0f1a1b141b2873501fe281a378c64d0142047c29c8e0b0faa18342b886f0823f047c476464d8c9a236a111c2d50132088a326c64d1e420282338c15b120d193605082610c2314e4705862d03b714a40ed411f91b602840ad811f10d11536308854c851b0a3425a464b8b821a0a07fc0ff0c9a192c0bb8e228cb319c432c462f8c221dd2257c7b1095d11de0f3862e8177079c23b4027804e02ea28dc36f0a3517ae39689d689270ce41b582af1a06139437f860d1a32128c31040a191b610f405042af86d6340c3804113887a26f2050c89d0142044c46542338a7e0712089c11302af1cac47541138e5a0514434853911b6239c19c8afb020a1de436786c909461db468c811315f2187446e885b0a5a22b2050c8cb0e5623ac46580a1028b1c9447640a191b60a54465872d0142227416b86c90d9e0ddc3c6885b1116239c13384931a32084c30e869481430b5c36486cf0e2e0e4c096836d014205142dc87350dfe03fc28e85eb1c461a741578232828b02841c98339028a06842bf85b481430e4c05280a10196055a30ec36b0d5a1bfa0a2c61d045d03a607481448fdf00bc0fc466f805e0ef2325c66f0c950cee19d8a148e4323b439088e68fab18ec3ea47e18c76157a3acc6170da519361b1864d0dda0e241d080ff064208243ac47d5871216d2337c2090cdd0986476871d11d503fe32680ff04c11c9e473872711d51f466d586ff0a3a33ca115c2a904551f3e281850113a917fe3b185ff08051f3619f80df1c990e1629c83848f8b12ec0fd41bf88aa06fa146cdf5096d06fe366828c8137026c6648d09037e34c2335c55314d9197e69786591ac6197c6b446598cb219ac6b247b98d0618cc328433b867628a23dbc2310af608aa249c3390946157c31f8492820b101c05c81048f631ec4396872b13dd1ec64e28727138d1eae4e4872113891e8601784028c1314e463f45dd8a72182430d85dd0946380a3c5c4a309251dee28f896e8eef122c2db47758b9219fa3b4c02f19bd1d9e097882c8ebf100c2b983bc8b471bb410285a28eaf17740c246958d2a22f23a9c117021e00623a7c99f138e1a7c4df461d8726181430885b48b1f17342c7460b850a0c0222bc61d0c16157a183c455097d0afe00b8457057d03de00780f7028904fe3dc813f060d1d2604684fe8e7f120c08d473d802a003407b473786ea1a021a8c1a906a1036e06d82588e6b186c304855e85df0bbc34988488e131bbc6f9463195f626421d6c58d0759149e2cd868285b71de43bd873b0f620b6a21bc52f086d12ae20a8684886f18c405c8afb1b9210da08fc527087a101c57d80b90c7212aa06dc0db00c2047a089c539089e147437586fd1b561aac19683330b6a044c6e245718ae21a1237bc5c70d091bc63068a068dc7147470786fc8dc30c5c41946d988aa18822f2c6ed1b8a1e0c1968e0909fe17946d543398c760ce236bcdc90871055e29d810d02ad030631f84ce817b030405e46c58a3a16c2361c4090abd1b063a785ce8d7b0f3c1e88553001a0ee2359c3b7076a003466b46a3876a24c42be86fc890b0e4424246a188621a0a0e2c81f038a1a6e395872513e5071640f869b138d026e04d81c48d371c744e4430b861621e2236c40708d91a66303855e8d2b22b418288ca80bf017c41142d392e60b4a1d5c3ab0e290da61c483650a3e0da2331c3911b4519863448c56809b013476e465d8d861c022fec03b0bf90736458887f04ce22420e0c1c1039a2fba32dc53307ad195e64a86571a2e06f4615465783ae06fc602465586d61ada2a5c34d0a95180604c869905a90e6628a860082f305e41cc46498fd6268231ac7b9027e1c42319c6830bc61a12317c02f07fa331a313c481147518962b8856f0df9180626985488bfb0ae46be453d825e205c1a242f192b2255c38f8934834f0e2c1028259034e1bac1b682f1102e04bc46842f186da1bac1c58205068a37cc17842d385a6311220dc12d0a7909a61348804811b106c04645f1805a2ba22f3c02d1419177e0168b048b8b00b457642a586b60a9209dc35b027516fe1c586b2851704bc14545bb8722) (ReplayFast.packedGroup 6 0xc5e39589a68617239c04788ec8613141c28088fa842b080c2d6417582520dfc37284270ef21db439d821502e907160d181c486031054177cdf1075e1b0a152c32f13710a8e611893d07c23062145c03907710a06007861c84ff01f403c801881af035c721426f8eca185413781a084eb16842af40c189d613cc22f8782811f04841b58717018218fc047426f8d021a9c1ba40e18c260ce435c86e3065a18fc0708da684d7147437e86810d561a941ba42498f960a2a111c76705ed086e35a8ea10e29084e321819d0a4e046a093c3390726049a103c38704e907ae00a800d12d907360e686070c321ddc25186a70db1073628f898d08c61dec35686470b6d01b61ec806c834f18643bd419d8672046c63f84e31c11049e19c86e31c1e18340938d18826f0c5c57d40c18182124a090c3390a36048436884e881e308141b68391034e032c06180f10f6e3664384848b11ea37e2093c48318d9041635f88bc81c3166c33e40b5824e0e5422680e0816302c40b288e48163239410d80b1016a232c27387bd033502d646d80b5119502de18488bc816b239410d80b10f7a041405b867102c21ef447588ed026e025405a4137913a21e4135816110b60d4c1bc8345026e0d9c2a6819d061222f40d8838d050a0bba0cec89d10f209ac1bc839d09121f2209bc3530a1e0c2c19288ad073a310468e87cb040610443b6883b19860d641518136820b04143de80b6820b04143384149890606c2082c8ed0a6a04a40a483530a1e1b940b0889d10b62bec203852f01721de43be876d10761efc3a28137033a235421d847f020a10d431683c10c5e1a040f588e0833b1b4c1cc85ef085a23720a4c7bd11de14243de816110ba227c0ce81490a6a1ef444f840715f614bc05c87790efa1db43a281cd11ae10ec23f8105086a18b41e0862f0d02238c0f5c605094507363de816110ba01fc1cc80d111be14b44578d910b1e081c22340b5913a02d442d419d812a02d625e843e8163239410d80b50161066e05b88ec82771a9c68c40b591b6232c05a888a822324c47008684816b04ec05a80b78e3e23aa05ac1610a3204ec1bd86e702ba21a442d86110ed6360444187d701fa02bc05b8111060602d418541118a3202dc45680fd02ba21a4109826f10f2044445e80ff02060a94470806711b90446088838b033a33040cd863d067e0cc4704830082db34646d5413b89ce23b205bc36b0e0236ac35686a706ea3464341859f04b902d60f5869481632394058815d11b6058444e80b5110202dc43240b5911617e4300885a816323940ae88e50436236c05888eb0a32058443488ad113a05b41b58dab0bde216c300888a816307340b08869016222741c0813b016a232a09dc22311022154467809904021444373813a8447222c476885b04021b9c2dc40b18162227405a816d910202de2c18854816b099c44540b1816a04a41c0832711022154467835504020b5411185dd0dce14c43b587470bde17dc2f9816d0656360441f879d0d020a0413f87d70c5a02dc05882490e161d042ca8550864f0e041a6839d0c961f2a05ac89310f602d442741cd82c20734193888d113e21ac2c1885c864f21a436283390a32058419382af0c7e149c1734327914221f444788510d2a0c9a0e6c1cd11d50c9e1bc854e839b0a4c0b086c50d2a0734432886110c6099c29041cd85260c7c34a8129064e07341bf88cb1116153c44e41cd91620de40e688b1042621fa193c855109a213c4298267166e0c9a290c86510c2212c29088628d8b0ce428c81b10d961b442418d190d3b189434245f58c1203aa2eec0990f460b52193c377060a09f4193828a8b73144404c813b0425160e25e82d48437086c472448589061c6210dc1650bba16e410d42bd84ce152a10dc8e7057a121444088c11126086c0b08854890b236c44582bd090a160c44e448584e60af42f58295113a08043d68868857b0af42f5443f8a2225d215ec8db090a0dbc445861110b617d43b885110132101c21f82bc8ce3057443445b991ce16e446d44e1864a13841914093801e0034049464d90aa230c07188a08b7316e42f546318616232a30ec00d018d17ae465872311d9133e31684ce813b02742d482e68b73177428c85b906da121444e843710d1177647281650a79160e10d885a8a7b23ac465872911cd14260ae886a825704ac38d84958e462332095c8c90e3e23a2045caf90c1a1254291833906de04ac376838d0a361424045408f85ae023c36e451b86720abc1c9c553072513a636584831a3218721c9c63f09d10d3e4d88d810a3618c218bcd8305170d3c1bb858282171c5c31f863b05ae18540d0810b0dc61a2c2b886b6811f1c5c31d81a305ae0e4c09686ed0d161a4c0d0834b041e023c18b40f786c61e7a045c4e90c7e0a2c4828d190e12022c07b820e858321cc2c282c0842310f4108451b8672190c63f873f09c61834312867c8a130ce439f860d1b55139643989fc896f208424140db8726036c07c43178a1203e2177c69d0905054e1b0811d00220a1418b83291135042e0d0833905ae1c5c2d08d0281df1bb41c88287040a0d9c0a987a5017e14f440b817f0bc103ae102836307121bb432186630f06369c17785a2817b03bc075810b017a03e21d6c5a1075910ce19f83310589104e2f589bc8143236c2ee80a1077f)))) (q (q (q (ReplayFast.packedGroup 6 0x1db429687af05aa236c0908879063608a429f88eb11ba1b941d186fb09b6131414c829719b1048610081b702d609940908425017205a462e84291b1a33120a2c14510d2049c3bc88ad025222f444e827d06fe23ac44586e50df505660b58265040208aa0a2c15b0169049e2138afb112102d605a8113828a232a085c317133d030e20a8680816b02d40458af4816b02d40d18868816b232c0458411011e02d4093851d01c21a540c980c5111622743b68248816b022c208853f016a07b40b340b581ea1204493853f09ae216c292886911b62374456810b01c6222c55680b4817f210c340408b82be0efc0af808b028a097c12580bf034a022c46788931182140c089846c817f022c0ac80be8117097c291819304960a5404581270d5e21a446588ad1116227415e88bc8117097c0d2824b0a4a022c047827f01860ab40f281c5114e09bc45241e583ca08144488395113107161a68129052a1204045811d034a0abc081830504fa152c21381c5063e2b2a15fc63f0d050abe29288b504de22da156c48103ca14fc17988b102260e7213fc25f052a21a2137c4c30423140c108424b8496097c137815f077d09be1b7821284bf057c208424b828a057c4654205887a225a0cec0f107220db410280c11b561c042d1819d0c361a3c2dd8662842b1d6410a42398c2e0f8451942338c2e16b409080ab19cd060e0db818284570d6c2ee409d8ab60272105c60f0ded07b637c832a8243085413640a5814a04820f2c7cf0161030619980c0839b15641c9408f8526023a0b8c29302e107161be82da835706dc2ff41a9825e0afa0cfc5e50e210676377865c830b0b4c001405b80b6243c10e8a4080b733ec02d8d3283031fac3c341798c5a062a0a9c25f035231aa091c5a71b1903be63585ec80ab0a4c02a40eb89fa0cba074c5ef0036032205ec467019101d623981c480ab023c02a8075077e03bc137823280eb02f403a82610e4e028407540bd90660e1c1b382050dd6131a03ac367040a0e1c41980ab068a08aa02ac293011e01d405e811b0c86015405080e90822079416040e98526023c03a80bd0236190c1b58527033902fe436872510c902f602a80a1017a09840a286af017e048c46540bf91c214fc26b892710d21b6c08e80f906f622f202ac0750526023c02a86f904c2054c074405580ea02f4149808f0df20984434860902361aec208805503ca16140bc80bf0bb505e646e88e1047222f20a9c60906a903a61308609124d02fe2cd83a30ba9026e0d4860a80eb1c9c149808f00ea1b841df407581361c8405086af124e02f4149808f017e061403a84e4817f07b443485291afe150c3ff88011b021db405f84271179030e1bc837f116102fe05088d902f2216204dc293011e026c39386af0356249a04dc7270526023c1b587030a3e181c15780a30136057c054818101d2191c061824a81370a4c047836b0e06181c28f82af017e14fc35784dd0e021a9c05e8167033e1b842eb838707420ae439088790c8e16ec04d40bf87461c9c0a98293011e028c03c80cf017a14fc07480be82a70a4c04780a30a7e054c0af80a9095e03a406180d082a71c9c149808f0a7e02f405fc167039a054c05f8720839b0a4c04781ab839a1c8205fc38706c20e8428f87010b62069c35382ad057613b424580df03560bdc051827f01a2030c3e940a3841602fc20580a31b9906ae06181aa834f154c2aa81a683570fe412e81ab18d507b6283850310ad07161368475058d05fe45f8762820b0f7c6aa40bd8526023c05e81a3028a0d4a07cc10511d9036e26a84150dee1cda062c61111b502f6149808f017a067c1df40bd82b20a4c04780c5038a0a4c04787170c8e191416b86ed02b605fc240838f0a7e03e406d8ed5104a106c12c8331041602f444d8887095d02f60f680bd096d07b62c2895d0db907160ad818081b70cfc14280da82ff056c0bf419f86c216320bfc17f031f0284470417f8526023c1df80c50a7e07141b586130ff61ab435383750972097433f859f1a050486102836702fd023e1b4808f113a05c4240818f04c21c8437986af124e21a41c0812311ba22f40cf8120831f12041c480550246057c39c811d086a1abc4348377117a21e4081818f03da150465141ed870207b41e288d5087a0e8c46d44358902047402a853f09ae249c43488bd141e21e2209c10310e10dde282850710b90da60b8889d011e0efc46583770e561c94090c48110d223ac476836b0d72048435788db0f9e22f44938103087a0f120b8c8e102e20da420980a113fe09820f6c52915f611040f643698e42028429c83690e4d104e05085391c161f5430785730d0905c6470817101410a36250828c82e3104c0b8442d8f8a1a0a209c6f90823055c46544078b9a1ff21f0c6510b321a120b8c89d011e05c44f1872d138105c61f08913014214fc257836b0302147c3b787030c0e25ec25982af099e05c21f0c53f095e1cb448683e1086e104a1f0c76f04d225aa1cac4c30729067e35f819e873b0dfc1cac10307890dee0818cac86b326a438e89a6830709e40c1876286ab0e8c262408f811e0d4e0ad88ca865f13ec2e9408f811e22b2195c2d70a3e15d407086130d161a7435b430b9d0e16b20bcc2d5111105de0bb85ac811f0c2c0ab808f02f10c9e307868486171a6c39687250615) (ReplayFast.packedGroup 6 0x436307841514ca240a039c073021a30e410c8c4c821b085c10e8ce482170be411740b790f202dc46541058806041446a410182360eea056c49909be125a051c6170d09025e2998596811b1ef404c40618e5e026202ec0970202017453283a50055017617488150146025c201810b02b612b42588061020206cc0f081b500ba02640908e7f1b72046400b816102ca0c7c04680d10976094412685e106d60ad450180ad01921c1a056c67f0129023638980ad0796144c046846b1405042e0968e7f020d025e0518815028e025a070c3b9147a0eda04bcea30132025c0ad853b0271025e174806102b6063407e80e10d7622cc18180970f661dfc433837f0a5e052a080c0a302b62054174806110ee16ac2d481050242038608c80dd096a14cc07040a382b60ba40f380a30c9202fe29980988177197c08586730cda34d2051c06103ce3a34174806101ba04640ad844f03ce3b042a980bb0f2e20543d0810d01460ef202ec15b05d2018429c805d017e04040a1405d8a72018402e828d01ba04620a3cea30209050e090816905d201840ad85390722067473f8db90232050c25d8dc482871bb41c88287002e14e40d08167028e246c068820d028606a20d0c53901a205844b480ac833b14e41748389063a15b405f8ec082d3056c0b4853905d20e242b686ed00c20e7c62a87150976093c1488253069639fc6b6416985d20c7a0adc2e9024204720abc47103923a6a082c15702b604140b48c1a831f063c4ab40fb81f6332a0c9c5f10b8a070c2f341918a3202620c7c9470d3e24ba050c0a110710566375815880730ee401c8a02826b07e40fe82eb026905e6191827882eb186434c417191961ca4475416f82de34440de8ce282df075c0e58cb682d717a4211416982b60f74613415f85ca18d20adc157020a0f9c1ed8c1c820b0fac1f4810482b31bb404a4157854624f41f683e31aa105561fb89ca829b0b241428322828b0fec2eb413f871a1212060c0c11bb104e64b4802a82531464247412182ba026208fc1650131046e2b985790d09044e48c8e8e8217196432f86650cee35ca058c3ff1c4d026e1c586d5013500ae01580b0820700ac19e40ff8056132207bc02b089503c601584ca81c700ac4ee40e180562732062c0c503a2075c50a40c59452073c5a440c189a60c52052c00f001a029406340bf8d9e1b7a05ac391048902862858219043a30da04cc02b11c9025604a80990e521c7c4f84099938a1c6c4e4409593de12544f9408b80562692038c3d900e1015620a8422805700ac390808b00aa02542d9851f01410156393802b811600ac06082610116015404a884501421f542e4832680ab02640458055016a0d644ff80a1017d02d602a8099125e022c04c80c501ee015405f86090f1a02d2062c09900aa02fc3c68320817f00ac4d14099817e1c84062809905c2022a062c727017f022c01580bf018327fc0c740bf84c221e401580bf0f1a238205fc08b013203dc14980950c1202d6422813f0faa15cc0c140998526026419087210f1a025204cc29301160254050832113fe1e34130400b819a002a04ac02b11c1022e0458112811f186430384a281170efc015808b0e560254047818f0df21ae40f6876f1346242c19689650c12371c0bc889c811f042c04789e4812b022c0158293016a0ce40c780e10d7215d40f6876f034a184c184832d0d2e33cc10d80950132276c488897711fa04e4153834f0ed502d60ab808b8056104419c89c101161ae42ba8613065a02662b885b4811f18240b8408b81422312015c02b0e42040c05a839109020a4c04780c101fe031405a808f02b60a4c015808b090214fc49380f509ae02fc1b2886911ba026407180f106523224445827110f1026604c868711b903fe045885a818302fc1b280c105c214743808dab033a15dc352848b05be3b5c12d825d067e31ac06685d10b360c8411481f8818b00ac47340bf80561c9a05ac08f00561c9c0ad886911ce227421b826911b61dbc44540998a0e149445d88b7098614b40c8876d0d2e200424885430a3e112445a408f877e00ae02a88ad011602d405f89ff011e0d94109885b02b6047c0a2832910d2081c1ab88db00aa0d9437585250902222c47680c510f202641c1876b0ee200ac0b58d810f36053405785bf03fe083411285ef140e1f44371869701fd02fe04780b5017e17d413040bf811e022c05f826110b6222c0e6811b0c861b2c34085ef082a0c4446d40bf84c2022c04784810bb6068c08d86bb0b361b74345811d10b621a444580bf0207015445640bf8a4a22f41ab827d06fe040c11088eb06ba05d414f8ca6811f02d4045808f024202fc0d081550d2e22b424080ff924e216c0c888dc817f02d4047812102523c8407f826111b622740ed862d017e0b7a094c363042a172c05586170b5a05bc10486b50d0a0e841d5823881ff023c45680b502423c84094808b06c6023c130812710b6227447580ff0ef20d5c1c081590dca1f742e54159816a0484790815b011e149424080f702d20c8444e88db03b6101c2624121811e02d4045812106ca057c19488ad13fe236c42d888b113a056443c4169913a21a410888da82bf02d4090815b13fe022c0a2c8bd10d20b740624121915a02d40a282610116216c445815b10d204a40e68377090222741c08afb0ef2)) (q (ReplayFast.packedGroup 6 0x33cc74740f58c9a03d43a78c8a825315541d7840c81ff081438a409b8136031a07dc5c902f903c60c9830f0619038e34588f680db1be40294063865a3bba02ec7231125014e0cd88ca808f04ec0944045829218ec17240438c822992018c1250cd5007e00f8c0b03b6349200fc1c903ca3022002c1b517e2002c6648031192e010400f8cc3008a332c0fe81bf000a0b341678cb30fd633142438134800b06d45f8801f1986011466581df001633240df8031192e010400280710e961d443278dcb08e203fc6598481090e22fc6624005836a2fc400f8cc3008a332c0058cc9037e00c464b8041000a007461a80430902121c6628003008e06a422e8513199a158c3348157117e32ca023c1bf03be07b2021cef501fd007e0da8bf1001633240238043198a0fc40da8bf100a6320400f8043198a00c464b804100163324665800300ba0f5403180710ea23a4c6e5881301e2257c230866901f6334414e8ccc80bb06d45f880531902007c0218cc50062325c020800b199203fc3f687f31dca1d5451d805d00e1014e0da8043198a0114001805300c6332c0058bf1199206fc0aa81b501222fc2031c1b70331014e029845d036a2fc40058cc9008a332c0df8043198a00c464b804107aa03fc3f9875500c6334415d80f5027a30d400e806c80c706d45f8800b1992332c0df8031192e0f5407f87f110261fb44148cd30b0e1594330870d00bb0b340db818080a706d45f8800b1992011466581bf0086331407887f1102600ac1d180e30a2e000c0da8bf10016332466581bf0a9219cc0b3878712bd01160058cc9036a2fc4022804783ca000a022c04307e23312021c031192e002c664848700560264470853312d100c60188ccb036a2fc40058cc9008a06d45f8803119960fc466280030086002c66481030122334c3a587510c9e372c023842b01fe078c62e4043805600c466581b517e2002c6648043008b076c70b8cc4808706dc0188ccb0ae606d45f8800b19920fc41d18cc5008632cc0e38cc3008a334c1768f1306460c8437c8daf19a2026446e816308c2035c6404045836a2fc400581031991010e0188ccb07e233140da8bf1001633244128052806306d45f8800b199216bc01881b70f0e077c4128cc319a637b40818cc4806300ac02288130062010a022c045036a2fc40058cc9037e00ac1d185af0b8a2bac386895f0aca158c6688ccd0806063420b841d00063adc03180fa808b06d400585af0b16161c6598cd300ba07f44124031836a2fc40058cc9037e0e8c00f801d00623202021c7f11d2606d45f8800b199206fc0218cb301fe01c424088bf008a3312021c1b517e2002c66481bf008601c20aace9302a900c60188c34836b06d41f98cc5000610ac0668c5c83db1fc40aac81302a906d60058cc9036a33140e48002836b000c0058cc9036a267466541999c961e1a0aac67312bd011e16682f5008d04d60058cc91996162407f87c103d9014e0818cd2808f318c659400b808e332c001867300a6000c0058c5d08560fbc662400b801604d4662400b808e07dc0058787036e05040aa413583ee011c005878700a6026426888be8017066410d8cb303ee2fc4005800300a6011c665801d07de33142c48045085201c4667874b0282095425d8e1f026a0ba40f6882f19a5086e0fb8bf100a6011c6658043019630d400e8ec283ef0ff4029400b80a607dc04c84d1001507de661804719962fc40fe81df10f105560018429199d014e029804719962fc40de800280a7014c66180471996000c0e58cc51d3e00bc23b88a300b233440408cb319a61a240db8155008e332c2c58481094e325c045c04d05b23c5a029c04719960c0c00181cb198a00bc02c80811d4607da023c21b17e2011c05884cd0015011e10d8bf11db63a7c6408cd10006011c66182c7053e022a023c21b17e200bc2008047198a07cc17d80810b32014c64e421b8006011c66283fb039906660658c34808f011c781405f801a0eea023c1b70d8e325c1fa899d043607a4659819919a601343c98e6f05b216545f8804718ba3b6c02f86271901086e75181f483330fd441540478d8e325c02381b703321e5474981f317e20bfc76d8c8081f303e4470421382363672008c11d0022399411f42118d520b144c38620841b11cc08242098d1609d2103c6190afe1bf2102c3ad1b89080601780e080b7061402d81c900e507fe1b3823081ff0f6407f40f787b203da078c3d901e107b61ec83c683cf110c46a41e587d223520f0c3e511a9076e1f188d4839b0f7c46a41cb87ba23520e4c3db11a907161e188d4837f0fb446a41bd87d623520dac3e711a903ee2b480fa82af162c0ab41a987da03c20d2c07f0fc9057e62a815e816315cc05841298252026209bc137132e1c7c4ca4137826e1c7c31c8915031625f209bc97f026e245a079c281028e03ca0d1cdab0caa1bf2019c2190ad608f413b87a90f4e11bc32780328343164418f4169837e1b3470d84f508161d4a01dc0990b0200ec75183ef1cae05a20cec5170131063625684b1019105a62a481678b56019432d40778b321464312854509a6173c33d86fd0dc611a469b401980f601dc00c415b99e60f4a0a5c323016e050a092c36d024a00aa0a3c017002a031a0a1c1430cea19cc68e41439a8e19e468f412d8af238a208cc3c111a9) (ReplayFast.packedGroup 6 0x30bc75f815a814330942228be9190a10bc616401380263812020c1bd037e35840de80a1090203e425284a71d0e020c655800313da3a8c020856703ae344c16c804d0f1e1e4c6ea8e6f02e628ec0848293191e034c1a440a18476344c22282411056321463d8cab010635a412382d9113a04ec45e405f87a20f3c2a9805e81370344052800d00d6003c75180e7088a0b2c12087ef0d06126c04d8159064602dc0a580c90f320284491409981320eea05cc3fd005e02c405c40998fd2026205dc281000e1d8205cc7e91c52026634281570065016e6048c1f04322fd2019c11f0afa065200fc01f005e00cc04289cb013237640cf83b90ed2023c067805b045e1a1402e8079042602ec4bd4099827a007c01b80cf027e01e40dc4085803e02642cc8243010a06740b48dc30162367c0da4085833a19ec042805c813300cc470801f0486033402788ed005e06cc12e8121006604cc44e88690c7202e408c8c78810b033c35a4033803e02fc0198067003e00bc0b080990776035c2a980848133113c4c340858eba0212019c13d02f9007e0f180d1006a00cc00f83bb12e2154c082816d079d00ce0d68c330209007e03381e301a21cc400f8105190a19fc01b401f80ce05c401b81e301a200d4619813d00f215cc398865303b615742ac85d503720264470811f1196078c0688035186602ac63e840f13f61cc400f81190065007e00f888b04ce2272019c1b71a4e355c1cd803303d234ea0dcc11f00a505c60f180d1006a30cc09e80790e62047c0dc817104d6014a019cc771a4e33840198d0e83731a040dc825c825f04bc229871283db04fc02941e793ce270438f89e483c700ac065811f006e04fc027805283bf067435a805c8373167c0e041b380ae0e5a0c6c18d012906c60c886a281bf1f3447880de835b067c03386bc833f38041da8347076e154c01e810481df157c1ba80ee832b018404a418383be073c0dc8c04826306740988d9682db02fc09e403b83f600ec0fe409982da02620abc157013106066d6809882fb080404c4045808a0262042c085013101de03b80988293052404c40e181c2026201cc0390131025e04b80988183030404c40b5816a02620b5c2e7013105a6676809882cb0e6404c415d848a02620a1c4e70131013e0278098827f13c404c413d92d20262083c1b1013103e62668098813f134c04c409d89a20262047c515013101e629a809880cb14dc04c405d8a920262028c547013100de01188e6806300c401b4023813200ac011805d02ca014403288cb03ce09cc0ae886904d21ca444e88eb013e02d44158d250cce0464696808f11c1019604c805102ca008c09588cb03ce09cc6954051813205943298051111501760f1809880a3049429e4023813200ac0118165033e25a2011c09902ca17ac0288099025605940a580230ca614f403c81251b5a21e4192818280a302642a284d309a20594011812b0056145c329807f03f207ec02880bb0a7a36b437e8207063e388c10481b080a307ec0fc857b00ba0684028405d81320b942f1814880a307ec0fc831f03020ae402887f50c4621cc388402381320174011811f09a6019403cc0990056194c29e813d0c32181c0a488ec80cb0264015812b0a2e194c05d853d027a36b437e88ed1c46095c0d8405d823e019418f80990056194c29e813d06d60172032c099005604ac08f814b00fe0e941d3865303fa050c34a853d027a37ac02ec0511b5a23b43538607013a247a024c5450131008e04c812b00ca01fc03c8107004606b40d985a913fa04e429980f905a1008e04c810700ca01e403f804900ba008c29a893680930264015812b020e02ec03280cd02ca0e2c02485eb013214d41d2813e820f019401583a5020e033c0b34107813200ac28b8653020d04e609c809882cf02642d28517075205ac2af4107813233b46cf4065813204ac01585170ca604141d383a502ce16ac45f8065020e06540f6817d107a11540b482550e260544418417d8132145c218855f0bd205f421141ed813222fc0b3812b0056145c05d8421082e03443b3822d00ba0e1425041e582b202f20f1c8ed02ca04f2095c09902ca04ac0cfc5350bd504ae04c812b027105c62cc81c080cf019c04c412b813204ac0cf816518b617aa095c1710256067e2cc86530f8d05c604c86530256119409c412b813204ac329805d0a6a0632095c0990056145c0b2805d0a6a04ac26882e705ca166c36e8691033e05c2095c09900ba059404f8170817b02f43f4405d813223b40b2815d00ba00ac329872310ca09a4095876f1101017604c816500b901a60348ea302320d0a0b0c161013107660668762838315cc2e741bb838200140dd84f6838309ec0ec81c0837706ec0e98bfc831309e40c4876283bf2fec0e18cbe83b70f8434041c78b860afa0a0c4290856348c0a08c70836b033c17741a991fe0bba0cdc5790cdd05b61b5816c8013073c1b98009004d06360cd8573072236840c68710815b1aec056419b8ae61b020b6c51902d9066619c8e08832708745f0418d8b3216f20c0c33306620cb40fc82a903f505f620f822280e300840e7807081171654344808a82c7087c5f1415785ce02d431b412980fe22a2009c28b1cd2154c094801307a505360a6832482ab30a40e68d56827b1c8c465413b88f632147318262826b))) (q (q (ReplayFast.packedGroup 6 0x34427080c68127022c0db809304da025c1f981aa812f022c0db80ab02160e9422b84310b56076412e409381160fdc04e817e8123007c047c02509b1022e0db8f03036e0164751819d003e03c43b180251056022c74384ef08320264090811f01360c92045c1b700b2009426c8e8701ca127a02cc0590115002e062833b001607742ef408b87e63a32043c08713d600140e981d51819021e0438bf3000a077466d4087810e30540e88c06810f073c45c40838236011203bc19d14ca0f5c2af801508121d3203ac0610302038a032c025007201e437680cf00320c04023813080bf00ac35c861306661a0403b868480bb019409e404788aa114426c404189b2007a01ec01d09b100e60908039023e017c03c8165008e171c2e085cd0cf60114192863102d637140af832d00ba01040ce861704da0ffc01e81bb010501760c88198808f01e40b280390242047c02f814300ba02740238107063e1a5403a86350312020c309802a81070474315818f010632a2023c6830c7e18cc02f85ef003601e40b08039023e050c3878041033a183c30b8613082a38941b8869301d5010602e812100be01e40b2814307fa15e42898093077900e6090811f00be01e40b280390b9a01fc341804100ea021c0d084bb008d021e01c85cd0d0618b408f8085828601be037886880eb01fc2e6805f00f2059421680478a260542020c079008a0c6407d40398236017c2f7801b00f2058402e811f02ca050c3768045064601d431d863f0abe0a2401c815d065a01043468e9f008e03440288748808f17bc00d828101920ef201cc0750c7618fc2af828900be011c03c8045023e0c8c02e809d0bde006c376870f04121a4404283670071021603c80ff0f22187a03ac11f00f20114191816100ba017c0b2814302d637143418337065a170420080471b5e03b416180f30166034202ec07900ba013c02f8165028604840cd8ddf0a26024a02fc05f00ea01f43dd4075803a01d2041c8750826217a03ac0790d0a171c0b2804f0779017e03c86850b8e01142e0814300be0b5c14081470f86007403a80971b19017e0a1805f02420a0202fc6850b82017c3648123003a01d603c8165009e03343af40718aae1164147814912c101be465888b03162272035c41501dd01a609a86f90225017e34286810b8e1f82026c0470301010e3c382a100862fd40e58bf8808707340b74041910a084201ec0bf013a017201cc0c90c51009e01380391a7206f469e403983c207346a34029804a00a40908e7f023a12a404c4029804a11e426c80bf093a12a408b810f024200e4068806b023e041c014802501320ecc14080370d0a1a0c02180c880730bdc71e40298362044404a4027982630440e58c14804b027c024802b023e009c23984750762009401485d705f616643408a33007100a6014802b004a0ec423a8473004e047c024809f0d0a028c01cc14f04da02f419a814c8053047c0158025064a1abc19183af0762009c024809f005217bc00d81e4805337c420481490129009e08f802b009203e404f80ab004e11cc23a826d1e060094014814d02b20ccc2864029990a1a0a013c027013e175c01584210f120bea013c09f019e00ac0cb811f0092083423a8025029a0ccc19a850c804b11d4239811f006e00943188075086602ac30b81fe804b009c0128036804f01241d78467013e023c2eb85d51e06166434085ef082e006c27f8b6116e210a45ae40258762047c23980f9013e012434285750bde006c05e86ed16d2079c03482f0803b007401b4021839e0084037878500e100761fd8684802700a4068400d839e0242003c00d002600740128e871c0225c42078035000e07346728c4d024234a403980d10cf2073c05d4007802600944b88035189e3a1c0018e01081e00740908d2d030a03440e78007050208dc0958276804b117400e800d002615cc0428edb08e600946a98c8d1ab634a403086790092047c0138d3f11ce014c004804519ca07bc1914025802602142398edb08ba00742b981cd1ad634b40308049023e0094001818d0d0216642ea81ef1a92009e1cd88ca804b0024647401d801a307c61281c902aa0124043800d002628b460f8c250392055400e812101a22f946078679004a3a1c4b88bfb0502085c11b802704aa10a46164027980a060c2fd82b2804b021c0068013145a307c61281c902aa0074090811f01a23b6c5f5857308ba11cc07c8c2f00c2063434085990baa06dc08c81c503ce011408e84bb17da301406a87b5182e07bc0138bfa803b00d4619850d12e1004e0068013183e30940e58c2a8027004c0de81cd1ab1004e6b181e11aa50036006802501160104751803d1a2e004c0e18d3480273a8c68b8087003e09044158caf01060b64026878f0f2637547378013090202fc24d80f914761c4c7438c9118a633f4141801d0ac2154c0b983d305261cf2009c01f1056020c7518d17048232bc02687951d26017c23a82ff19210036012808b010e1af405f801301c2003c00683d306be154c1da846b0071022e5dd8573053501060128c2b007b15cc2ce8041007a0ee2020c19d0ae627ec6e780bf001a0eec07c805c804b010400f80a101f21acc05080f91d0e2fec2b384a717da1294041849b017e120451685af010e1c4c5f28ea3004a301432b804d0f1e37540b982930116) (ReplayFast.packedGroup 6 0x73c000400b800a016c68d800d19a900260048004800f1a1400286b507f604f2001c005007600dc003802b000a00e408f8003020a17340368631064a304a001c003000a00dc01580390746047c00583a7005a1a12005c005023e00dc01c85cd004e0c92001c003000a00ac1d18011000e35140158005074e00dc08f8039020600b402980751a95002601980368007047c0028037005600e4003800303d9001e0028037007200ac08f80530c260072001c02f1832032c63a803f005602ac01b8d25000a04142e685930842000c0108d52800b00f400f800501f227ec01585730062007c00280250b86299407c801708ce012476d8007006a00245528712800f00ac00280310ae6007c01285c314ca119c02484731db6004c1d880f9002e13040928041008608bc007800701a237c40f780af080a28cc470862d0a5610e43ef87e30e861e0400a800b0022350a00ac01501be0aac07e80ac8017048400f802b009208b400580450dea049c43540098ae600c400f8005004a170c5328467009200ac09883b101f2005c239845d1db600d4389812f06820ccc59d8b8b0032286c0048af303de0b1463e4035808e14ac01a802f0062001408f88810056007c01285c3009215cc53280131be2101407c801701a20484057868110c218b436b847c806b001400f8031004a170c024857314ca00ac00980f9002e01cc0f881ef006a001a023c005003e03e44704043815626ea020c24303e216b201ac0111892087468d400b819606a2002c0311d0e25e40588e010b5a0344005868101ce0014445400b803e047c01884d90cf6002a018c573003e00c426c8e01017e047c02880350036063201ac01f09b202fc0e0855b03460632018c11f003e0704024846702b200c42398061003e01240c64005800a01ca018c0e90061006e30980368017019c00f804900a21a042f7856f0036380420b86130c0604343c5855b0b86002c178402f807a01dc01b803b00f6040401e81f3006a00bc01b4035807a047c01b80350056014c09080cf00821a042cc863b01623b6c180806700e20192020c03d006e03344ce803b006a00442b7867b0c061e2c047801703e6350469c842f18e500f608f80370d061a14316802b0242184c051808500a500ee1fe8035803e00ac09e80cf0d6a01f401b801f027a01e41d1811f005b259c0294011806e004408f802d0c620094357801f0072014a016c11f006a014c0a180110606047c01d8695024200b401e862d005605dc037403d803e01246e28337065a022201dc011060600b400f8049010606e401ac303002200be016805f003d00b604f803a80230c0c0168037008200d40178303023e010401486830242023405b8631050a0584026836b0b4216940f5801105f900d601b802d008200ce01c81b8805f01fc2e68033034a04a436986830b4a18cc01c80c108420c4c0a8402d806e00b408f802f024200f404e81110202046c7438e29006a03440298303023e1be43188ca1050100f605f8138805f0c0c08f80b7005e027401dc07f0b9a00ce01d8104805f0c0c08f8695005a02dc00f80bf0222040408d8e871c52048437c8e7f02f607d42ec86b11d460c1a016c11f0f1a02dc01b8039038e0444017811b005900be05f87110c5a0b5c05a811f00560c2c037402d8d92128c31d80c2805317342e0804d0c61009e015806d0bd6239a002c007030a0734002821902c500160c98004802f04644704013882a011c074400f815600b2005c0370016007c005805d0016013c08f806d005e005c1d1800b020a15cc35b81b7023e18c4192804f0b82015420c806b0aea0854054813701e9002e017800b002606dc0128037023e00e404e8017033a012406d868301461a143dc85a50066123413681af0c26105c48c80f100b213fa005c1b70026005c0178043004a3a1c043800b007a047c014808f004a009c1928ef1017e12fc27c82e30f1a02540d3836b0ede1c0c1dd804b02ea181c0078351041d009e05b8323004d010e0db8013004a3a1c01780170d0600f42d284aa807b010c15b4013823e06dc1fd80130b323c02009c1b7007a0fec780859b0b3e00944b8800f1db625e4047806900ae00bc0dd8323064a0534490892d054a096c08a801280af06dc01283fb1d0d00f60db8144806700bc0db80870ec60e9413680ab02cd00be0db802f012200dc01c80cf023e0e8c029813f0c2600f2017c02f036e01da017c02f036e05b4012809d023e015c0968e291d0e02e401986370e660e140bc4057836e00940968684805f06dc03b811f005e0ff4031402f805e06dc01b811f003e0e941ba8323019a022a017c1b7006e08cc136802f00ee09e402b80db0101022e12e838b02a5018e0b080cd005e06dc00f8081004a3afc75e80571d0e018c0a6827880ef0ffc0588025003d005e00b803680b3025c22d401781160fc4049808b074a01541e485ab002d01560ce855f0812015200bc08b036e016400b80e507460e9404980990d6a33a403b409981160e9435040978646037406c82a50299024e01b809308421a12049c3f10115005e0db826d015606dc136808b074a00b41e483cd002d00b60ce855f08ae28aa00bc1b701160fc404983a707de01646b681df036e09b42fe823504060ac41d1802d044e185c04b801708b604c403c811f0129025e0db8121023e)) (q (ReplayFast.packedGroup 1 0x103c08f802f0d0a082c3698007019602ac053818707e2000c07b87e70eaa002437c86b90052068c192888b065a0cc447f8259001605042158be718be) (ReplayFast.packedGroup 0 0xac004801b006e1a0400283a3000a00dc01c8023033a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28989 : (runProg 6 (evenMask 217) (s28989,get4 s28989 0) p28989).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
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
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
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
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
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
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6251 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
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
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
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
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h60 h64 h72 h76 h80 h88 h98 h103 h104 h124
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have u17 := (R (R (R (R Z4109 u12 12) u60 60) u76 76) u124 124)
  have u81 := (R (R (R (R Z4110 u12 12) u60 60) u76 76) u124 124)
  have u33 := (R (R (R (R Z4111 u12 12) u60 60) u76 76) u124 124)
  have u97 := (R (R (R (R Z4112 u12 12) u60 60) u76 76) u124 124)
  have u39 := (R (R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103) u124 124)
  have good : Claims4 f s28989 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3759,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u29 Z1044 29),Z5960,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1864,(R Z6810 u104 104),Z1864,Z1864⟩,Z2762⟩,⟨⟨(R Z191 u76 76),(R (R Z4955 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u29 Z1261 29),Z6136,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2189,(R Z7203 u88 88),Z2189,Z2189⟩,(R (R (R Z2890 u88 88) u104 104) u128 128)⟩,⟨⟨Z528,Z5198,Z528,Z528⟩,⟨Z1412,Z6374,Z1412,Z1412⟩,⟨(R u45 Z2330 45),Z7554,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3207 u128 128)⟩,⟨⟨Z927,Z5522,Z927,Z927⟩,⟨(R u29 Z1567 29),Z6580,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 (R u98 Z2558 98) 113),Z3467⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1116,(R Z6000 u104 104),Z1116,Z1116⟩,⟨(R u98 Z1969 98),(R Z6856 u104 104),(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z2781⟩,⟨⟨(R u72 Z276 72),(R (R Z4980 u12 12) u76 76),(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1326,(R Z6188 u88 88),Z1326,Z1326⟩,⟨Z2221,Z7314,Z2221,Z2221⟩,(R Z2968 u60 60)⟩,⟨⟨(R Z563 u76 76),Z5321,(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R (R Z1463 u76 76) u124 124),Z6424,(R (R Z1463 u76 76) u124 124),(R (R Z1463 u76 76) u124 124)⟩,⟨(R u109 Z2364 109),(R Z7638 u88 88),(R u109 Z2364 109),(R u109 Z2364 109)⟩,(R u64 Z3272 64)⟩,⟨⟨Z969,Z5638,Z969,Z969⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6616 u104 104),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,(R u113 Z2612 113),Z3540⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3881,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1158,Z6038,Z1158,Z1158⟩,⟨(R u39 Z2035 39),(R Z6971 u88 88),(R u39 Z2035 39),(R u39 Z2035 39)⟩,Z2820⟩,⟨⟨(R u72 Z331 72),(R (R Z5003 u12 12) u76 76),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1354,Z6242,Z1354,Z1354⟩,⟨Z2242,Z7498,Z2242,Z2242⟩,(R Z3020 u60 60)⟩,⟨⟨(R u80 Z711 80),(R (R Z5387 u60 60) u124 124),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1494 93),(R (R Z6464 u88 88) u104 104),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u64 Z2452 64),Z7701,(R u64 Z2452 64),(R u64 Z2452 64)⟩,Z3327⟩,⟨⟨Z994,(R (R Z5740 u60 60) u124 124),Z994,Z994⟩,⟨(R u39 Z1770 39),Z6662,(R u39 Z1770 39),(R u39 Z1770 39)⟩,Z2660,Z3595⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4922 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1199 u88 88),Z6088,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2152,Z7086,Z2152,Z2152⟩,(R u64 Z2848 64)⟩,⟨⟨Z466,(R (R (R (R Z5044 u12 12) u60 60) u76 76) u124 124),Z466,Z466⟩,⟨Z1385,Z6284,Z1385,Z1385⟩,⟨(R u45 Z2312 45),Z7532,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3051⟩,⟨⟨(R u80 (R u72 Z818 72) 80),Z5434,(R u80 (R u72 Z818 72) 80),(R u80 (R u72 Z818 72) 80)⟩,⟨(R u93 Z1527 93),(R Z6504 u104 104),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2522,(R Z7798 u104 104),Z2522,Z2522⟩,Z3413⟩,⟨⟨Z1017,(R (R Z5851 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1826,Z6717,Z1826,Z1826⟩,Z2705,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3774,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),Z5968,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1905 109),(R Z6820 u88 88),(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2769⟩,⟨⟨(R u65 Z221 65),(R (R Z4960 u12 12) u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1287 93),Z6146,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2199,(R Z7231 u88 88),Z2199,Z2199⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z536 u12 12),Z5225,(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1418,Z6386,Z1418,Z1418⟩,⟨(R u45 Z2334 45),(R Z7571 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u64 Z3216 64)⟩,⟨⟨(R Z933 u81 81),Z5545,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u93 Z1583 93),Z6588,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2578 49),Z3493⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3850,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1140,Z6008,Z1140,Z1140⟩,⟨(R u39 Z1983 39),Z6864,(R u39 Z1983 39),(R u39 Z1983 39)⟩,Z2785⟩,⟨⟨(R u72 Z288 72),(R (R Z4986 u12 12) u76 76),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1335,(R Z6202 u104 104),Z1335,Z1335⟩,⟨Z2225,Z7350,Z2225,Z2225⟩,Z2982⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5334,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1477 29),Z6432,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2386 45),(R Z7655 u88 88),(R u45 Z2386 45),(R u45 Z2386 45)⟩,(R u64 Z3279 64)⟩,⟨⟨Z980,(R (R Z5651 u60 60) u124 124),Z980,Z980⟩,⟨(R u98 Z1752 98),(R Z6624 u104 104),(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u113 Z2616 113),Z3546⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3892,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1170,(R Z6054 u88 88),Z1170,Z1170⟩,⟨Z2044,Z6983,Z2044,Z2044⟩,(R Z2834 u103 103)⟩,⟨⟨(R u72 Z380 72),(R (R Z5008 u12 12) u76 76),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1358,Z6250,Z1358,Z1358⟩,⟨(R (R Z2267 u12 12) u60 60),(R Z7505 u88 88),(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3037⟩,⟨⟨Z724,Z5404,Z724,Z724⟩,⟨(R u93 Z1498 93),(R Z6472 u88 88),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R (R Z2482 u104 104) u128 128),(R Z7707 u104 104),(R (R Z2482 u104 104) u128 128),(R (R Z2482 u104 104) u128 128)⟩,Z3339⟩,⟨⟨Z998,(R (R Z5751 u60 60) u124 124),Z998,Z998⟩,⟨Z1799,Z6676,Z1799,Z1799⟩,Z2667,Z3614⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z4934 u12 12) u60 60) u76 76) u124 124),Z141,Z141⟩,⟨Z1205,Z6106,Z1205,Z1205⟩,⟨Z2165,Z7090,Z2165,Z2165⟩,Z2852⟩,⟨⟨Z491,(R (R Z5052 u12 12) u76 76),Z491,Z491⟩,⟨Z1394,Z6352,Z1394,Z1394⟩,⟨(R u109 Z2316 109),Z7536,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z883,Z5454,Z883,Z883⟩,⟨(R u93 Z1532 93),Z6512,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2527 49),(R Z7808 u104 104),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3430⟩,⟨⟨Z1024,(R (R Z5863 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1836,Z6743,Z1836,Z1836⟩,(R u113 Z2719 113),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3797,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,Z5980,Z1095,Z1095⟩,⟨Z1940,Z6830,Z1940,Z1940⟩,Z2773⟩,⟨⟨(R u65 Z233 65),(R (R Z4967 u12 12) u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1304 u81 81),Z6156,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2207,Z7278,Z2207,Z2207⟩,(R u113 Z2933 113)⟩,⟨⟨Z555,(R (R Z5300 u60 60) u124 124),Z555,Z555⟩,⟨(R (R Z1437 u12 12) u60 60),(R Z6404 u88 88),(R (R Z1437 u12 12) u60 60),(R (R Z1437 u12 12) u60 60)⟩,⟨(R u45 Z2338 45),Z7599,(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R Z3258 u128 128)⟩,⟨⟨Z953,(R (R Z5574 u60 60) u124 124),Z953,Z953⟩,⟨(R u93 Z1594 93),Z6596,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u49 Z2588 49),Z3501⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3856,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z6016,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u39 Z1996 39),Z6876,(R u39 Z1996 39),(R u39 Z1996 39)⟩,(R u39 Z2797 39)⟩,⟨⟨Z314,(R (R Z4991 u12 12) u76 76),Z314,Z314⟩,⟨Z1344,Z6212,Z1344,Z1344⟩,⟨Z2233,Z7390,Z2233,Z2233⟩,(R Z2993 u124 124)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5353,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1486 93),Z6442,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2398 45),(R Z7667 u88 88),(R u45 Z2398 45),(R u45 Z2398 45)⟩,(R u64 (R Z3286 u60 60) 64)⟩,⟨⟨(R Z985 u81 81),(R (R Z5695 u60 60) u124 124),(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R u98 Z1756 98),Z6636,(R u98 Z1756 98),(R u98 Z1756 98)⟩,Z2640,Z3575⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4908 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1191,Z6066,Z1191,Z1191⟩,⟨(R u109 Z2115 109),Z7017,(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z2839 u103 103)⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),(R (R Z5015 u12 12) u76 76),(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨Z1369,Z6260,Z1369,Z1369⟩,⟨Z2273,(R Z7509 u88 88),Z2273,Z2273⟩,Z3043⟩,⟨⟨(R u80 Z755 80),(R (R Z5412 u60 60) u124 124),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1503 29),(R Z6480 u88 88),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R Z7770 u104 104),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3355⟩,⟨⟨Z1002,(R (R Z5786 u60 60) u124 124),Z1002,Z1002⟩,⟨(R (R Z1813 u97 97) u103 103),Z6682,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R Z2676 u124 124),Z3644⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R Z4940 u12 12) u76 76),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1214,Z6115,Z1214,Z1214⟩,⟨Z2175,(R Z7107 u88 88),Z2175,Z2175⟩,Z2856⟩,⟨⟨(R Z506 u76 76),Z5057,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1402,Z6365,Z1402,Z1402⟩,⟨(R u109 Z2320 109),(R Z7541 u104 104),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z906 u17 17),Z5476,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1552,Z6520,Z1552,Z1552⟩,⟨(R u113 Z2550 113),Z7825,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3455⟩,⟨⟨Z1031,(R (R Z5870 u60 60) u124 124),Z1031,Z1031⟩,⟨(R u98 Z1847 98),(R Z6794 u88 88),(R u98 Z1847 98),(R u98 Z1847 98)⟩,Z2742,Z3730⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3808,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1108,Z5988,Z1108,Z1108⟩,⟨(R u98 Z1957 98),(R Z6848 u104 104),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z2777⟩,⟨⟨Z267,(R (R Z4972 u12 12) u76 76),Z267,Z267⟩,⟨Z1315,Z6178,Z1315,Z1315⟩,⟨Z2214,Z7309,Z2214,Z2214⟩,Z2952⟩,⟨⟨(R Z559 u76 76),Z5313,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1441,Z6416,Z1441,Z1441⟩,⟨(R u109 Z2358 109),Z7625,(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3263⟩,⟨⟨(R Z960 u17 17),Z5592,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u64 Z1621 64),(R Z6608 u104 104),(R u64 Z1621 64),(R u64 Z1621 64)⟩,(R u113 Z2602 113),Z3527⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3868,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1149,Z6024,Z1149,Z1149⟩,⟨(R u39 Z2003 39),Z6950,(R u39 Z2003 39),(R u39 Z2003 39)⟩,(R u39 Z2807 39)⟩,⟨⟨(R u39 Z320 39),(R (R Z4996 u12 12) u76 76),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1348,Z6220,Z1348,Z1348⟩,⟨Z2238,(R Z7493 u104 104),Z2238,Z2238⟩,(R Z2998 u124 124)⟩,⟨⟨(R Z695 u16 16),Z5378,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1490 93),(R Z6452 u88 88),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2420 109),(R Z7697 u104 104),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3320⟩,⟨⟨Z990,Z5713,Z990,Z990⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6654,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,Z2651,Z3586⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4915 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1195 u88 88),Z6078,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2128 109),Z7054,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z2844⟩,⟨⟨(R u65 Z441 65),(R (R Z5023 u12 12) u76 76),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1380,Z6272,Z1380,Z1380⟩,⟨(R (R Z2292 u76 76) u124 124),Z7515,(R (R Z2292 u76 76) u124 124),(R (R Z2292 u76 76) u124 124)⟩,(R Z3047 u124 124)⟩,⟨⟨(R u80 (R u72 Z805 72) 80),(R (R Z5416 u60 60) u124 124),(R u80 (R u72 Z805 72) 80),(R u80 (R u72 Z805 72) 80)⟩,⟨(R u29 Z1507 29),(R Z6488 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2511 113),Z7782,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3375⟩,⟨⟨Z1006,Z5839,Z1006,Z1006⟩,⟨Z1818,Z6692,Z1818,Z1818⟩,(R Z2680 u124 124),Z3675⟩⟩,⟨⟨⟨(R u72 Z174 72),(R (R (R (R Z4949 u12 12) u60 60) u76 76) u124 124),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R Z1226 u8 8),(R Z6124 u88 88),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u98 Z2179 98),Z7141,(R u98 Z2179 98),(R u98 Z2179 98)⟩,(R u64 Z2860 64)⟩,⟨⟨Z510,(R (R Z5145 u60 60) u124 124),Z510,Z510⟩,⟨Z1408,(R Z6369 u104 104),Z1408,Z1408⟩,⟨(R u109 Z2324 109),Z7546,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u64 Z3171 64)⟩,⟨⟨Z922,(R (R Z5500 u60 60) u124 124),Z922,Z922⟩,⟨(R u29 Z1556 29),(R Z6572 u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 (R u98 Z2554 98) 113),Z7844,(R u113 (R u98 Z2554 98) 113),(R u113 (R u98 Z2554 98) 113)⟩,Z3462⟩,⟨⟨(R Z1038 u88 88),Z5931,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1854,Z6800,Z1854,Z1854⟩,Z2754,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u29 Z1056 29),Z5962,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨(R Z1869 u104 104),Z6812,(R Z1869 u104 104),(R Z1869 u104 104)⟩,Z2763⟩,⟨⟨Z194,(R (R Z4956 u12 12) u76 76),Z194,Z194⟩,⟨(R u29 Z1267 29),(R Z6138 u104 104),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2191,Z7206,Z2191,Z2191⟩,(R (R (R Z2891 u88 88) u104 104) u128 128)⟩,⟨⟨Z531,Z5199,Z531,Z531⟩,⟨Z1413,Z6378,Z1413,Z1413⟩,⟨(R u45 Z2331 45),Z7559,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z930 u81 81),Z5526,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u29 Z1569 29),Z6582,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2575,Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1119,Z6002,Z1119,Z1119⟩,⟨(R Z1974 u104 104),(R Z6857 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,Z2782⟩,⟨⟨(R u72 Z277 72),(R (R Z4981 u12 12) u76 76),(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1327,Z6192,Z1327,Z1327⟩,⟨Z2222,(R Z7324 u104 104),Z2222,Z2222⟩,(R Z2970 u60 60)⟩,⟨⟨Z564,Z5323,Z564,Z564⟩,⟨(R (R Z1464 u76 76) u124 124),Z6426,(R (R Z1464 u76 76) u124 124),(R (R Z1464 u76 76) u124 124)⟩,⟨(R u109 Z2365 109),(R Z7639 u88 88),(R u109 Z2365 109),(R u109 Z2365 109)⟩,(R u64 Z3273 64)⟩,⟨⟨Z970,(R (R Z5640 u60 60) u124 124),Z970,Z970⟩,⟨(R u98 Z1749 98),(R Z6618 u104 104),(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2613 113),Z3542⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1160,Z6046,Z1160,Z1160⟩,⟨(R u39 Z2036 39),(R Z6973 u88 88),(R u39 Z2036 39),(R u39 Z2036 39)⟩,Z2822⟩,⟨⟨(R u72 Z332 72),(R (R Z5005 u12 12) u76 76),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1355,Z6244,Z1355,Z1355⟩,⟨Z2243,(R Z7501 u88 88),Z2243,Z2243⟩,(R Z3021 u60 60)⟩,⟨⟨(R u80 Z712 80),Z5389,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1495 93),(R Z6466 u88 88),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R Z2457 u16 16),Z7702,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3333⟩,⟨⟨Z995,(R (R Z5744 u60 60) u124 124),Z995,Z995⟩,⟨(R u39 Z1771 39),Z6664,(R u39 Z1771 39),(R u39 Z1771 39)⟩,Z2661,Z3596⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4923 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1200,Z6090,Z1200,Z1200⟩,⟨Z2155,(R Z7087 u104 104),Z2155,Z2155⟩,(R u64 Z2849 64)⟩,⟨⟨Z478,(R (R Z5045 u12 12) u76 76),Z478,Z478⟩,⟨Z1388,Z6286,Z1388,Z1388⟩,⟨(R u109 Z2313 109),Z7533,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3105⟩,⟨⟨(R u80 Z819 80),Z5438,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨(R u93 Z1528 93),Z6506,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2523 49),(R Z7803 u104 104),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3417⟩,⟨⟨Z1018,(R (R Z5857 u60 60) u124 124),Z1018,Z1018⟩,⟨Z1827,(R Z6719 u88 88),Z1827,Z1827⟩,(R u113 Z2708 113),Z3688⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3793,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u93 Z1082 93),Z5974,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1906 109),(R (R Z6821 u88 88) u104 104),(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2770⟩,⟨⟨(R u65 Z226 65),(R (R (R (R Z4963 u12 12) u60 60) u76 76) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1292 93),Z6148,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2204,Z7245,Z2204,Z2204⟩,(R u113 Z2921 113)⟩,⟨⟨Z550,(R (R Z5244 u60 60) u124 124),Z550,Z550⟩,⟨Z1424,Z6390,Z1424,Z1424⟩,⟨(R u45 Z2335 45),(R Z7572 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3237⟩,⟨⟨(R Z934 u81 81),(R (R Z5548 u60 60) u124 124),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u93 Z1590 93),Z6590,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2579 49),Z3495⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3852,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z6010,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1984 39),Z6869,(R u39 Z1984 39),(R u39 Z1984 39)⟩,Z2786⟩,⟨⟨(R u72 Z289 72),(R (R Z4987 u12 12) u76 76),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1336,(R Z6204 u104 104),Z1336,Z1336⟩,⟨Z2229,(R Z7372 u104 104),Z2229,Z2229⟩,Z2989⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5336,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1483 29),Z6434,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 (R u39 Z2393 39) 45),(R (R Z7661 u88 88) u104 104),(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,(R u64 Z3280 64)⟩,⟨⟨Z981,(R (R Z5660 u60 60) u124 124),Z981,Z981⟩,⟨(R u98 Z1753 98),Z6630,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u113 Z2617 113),Z3547⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4904 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1172,(R Z6056 u88 88),Z1172,Z1172⟩,⟨(R Z2056 u8 8),Z6987,(R Z2056 u8 8),(R Z2056 u8 8)⟩,(R Z2836 u103 103)⟩,⟨⟨(R u80 (R u72 Z381 72) 80),(R (R (R (R Z5009 u12 12) u60 60) u76 76) u124 124),(R u80 (R u72 Z381 72) 80),(R u80 (R u72 Z381 72) 80)⟩,⟨Z1359,Z6251,Z1359,Z1359⟩,⟨(R (R Z2268 u12 12) u60 60),(R Z7506 u88 88),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,Z3038⟩,⟨⟨(R Z747 u16 16),(R (R Z5405 u60 60) u124 124),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),(R Z6474 u88 88),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2490 49),(R Z7710 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3351⟩,⟨⟨Z999,(R (R Z5776 u60 60) u124 124),Z999,Z999⟩,⟨Z1800,Z6678,Z1800,Z1800⟩,Z2670,Z3615⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4935 u12 12) u76 76),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1206,Z6108,Z1206,Z1206⟩,⟨(R u98 Z2170 98),Z7091,(R u98 Z2170 98),(R u98 Z2170 98)⟩,Z2853⟩,⟨⟨Z495,(R (R (R (R Z5054 u12 12) u60 60) u76 76) u124 124),Z495,Z495⟩,⟨Z1395,(R Z6354 u88 88),Z1395,Z1395⟩,⟨(R u109 Z2317 109),Z7537,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z894,(R (R Z5461 u60 60) u124 124),Z894,Z894⟩,⟨(R u93 Z1533 93),Z6514,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2529 49),(R Z7809 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3451⟩,⟨⟨Z1025,(R (R Z5866 u60 60) u124 124),Z1025,Z1025⟩,⟨Z1837,Z6759,Z1837,Z1837⟩,(R u113 Z2720 113),Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R Z5982 u88 88),Z1096,Z1096⟩,⟨(R Z1946 u34 34),(R Z6831 u104 104),(R Z1946 u34 34),(R Z1946 u34 34)⟩,Z2774⟩,⟨⟨Z244,(R (R Z4968 u12 12) u76 76),Z244,Z244⟩,⟨Z1307,Z6162,Z1307,Z1307⟩,⟨Z2209,Z7285,Z2209,Z2209⟩,(R u113 Z2934 113)⟩,⟨⟨Z556,(R (R Z5307 u60 60) u124 124),Z556,Z556⟩,⟨(R (R Z1438 u12 12) u60 60),Z6406,(R (R Z1438 u12 12) u60 60),(R (R Z1438 u12 12) u60 60)⟩,⟨(R u45 Z2339 45),(R Z7607 u104 104),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3259 u128 128)⟩,⟨⟨(R Z957 u17 17),(R (R Z5581 u60 60) u124 124),(R Z957 u17 17),(R Z957 u17 17)⟩,⟨(R u93 Z1595 93),(R Z6602 u104 104),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u49 Z2589 49),Z3503⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3857,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1146,Z6018,Z1146,Z1146⟩,⟨(R u39 Z1998 39),Z6887,(R u39 Z1998 39),(R u39 Z1998 39)⟩,(R u39 Z2801 39)⟩,⟨⟨(R u39 Z315 39),(R (R Z4992 u12 12) u76 76),(R u39 Z315 39),(R u39 Z315 39)⟩,⟨Z1345,Z6214,Z1345,Z1345⟩,⟨Z2235,(R Z7489 u88 88),Z2235,Z2235⟩,(R Z2994 u124 124)⟩,⟨⟨Z671,(R (R Z5360 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1487 93),Z6444,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2409 109),(R Z7668 u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3317⟩,⟨⟨(R Z986 u81 81),Z5696,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u98 Z1757 98),Z6638,(R u98 Z1757 98),(R u98 Z1757 98)⟩,Z2644,Z3578⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4909 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1192,Z6068,Z1192,Z1192⟩,⟨(R u109 Z2116 109),Z7022,(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z2840⟩,⟨⟨Z406,(R (R Z5016 u12 12) u76 76),Z406,Z406⟩,⟨Z1370,(R Z6262 u104 104),Z1370,Z1370⟩,⟨Z2279,(R Z7510 u88 88),Z2279,Z2279⟩,Z3044⟩,⟨⟨(R u80 Z756 80),Z5413,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1504 29),(R Z6482 u88 88),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2506 113),(R Z7771 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3357⟩,⟨⟨Z1003,(R (R Z5787 u60 60) u124 124),Z1003,Z1003⟩,⟨(R (R Z1814 u97 97) u103 103),Z6683,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,Z2677,Z3647⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R (R Z4942 u12 12) u76 76),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨Z1216,Z6118,Z1216,Z1216⟩,⟨(R u98 Z2176 98),Z7119,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u64 Z2857 64)⟩,⟨⟨(R Z507 u76 76),(R (R Z5070 u60 60) u124 124),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1404,Z6366,Z1404,Z1404⟩,⟨(R u109 Z2321 109),(R Z7542 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3158⟩,⟨⟨(R Z907 u17 17),Z5477,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1553,Z6524,Z1553,Z1553⟩,⟨(R u113 (R u98 Z2551 98) 113),Z7833,(R u113 (R u98 Z2551 98) 113),(R u113 (R u98 Z2551 98) 113)⟩,Z3456⟩,⟨⟨Z1035,(R (R Z5872 u60 60) u124 124),Z1035,Z1035⟩,⟨(R u98 Z1848 98),Z6795,(R u98 Z1848 98),(R u98 Z1848 98)⟩,Z2744,Z3732⟩⟩⟩,⟨⟨⟨⟨Z35,Z3809,Z35,Z35⟩,⟨Z1109,Z5994,Z1109,Z1109⟩,⟨Z1960,Z6849,Z1960,Z1960⟩,Z2778⟩,⟨⟨(R Z269 u8 8),(R (R Z4973 u12 12) u76 76),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1321,Z6182,Z1321,Z1321⟩,⟨Z2217,Z7311,Z2217,Z2217⟩,Z2953⟩,⟨⟨(R Z560 u76 76),Z5314,(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1444,(R Z6418 u104 104),Z1444,Z1444⟩,⟨(R u109 Z2360 109),(R Z7634 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u64 Z3266 64)⟩,⟨⟨(R Z962 u17 17),Z5594,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R u64 Z1624 64),(R Z6610 u104 104),(R u64 Z1624 64),(R u64 Z1624 64)⟩,(R u113 Z2603 113),Z3531⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3874,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1153,Z6030,Z1153,Z1153⟩,⟨(R u39 Z2031 39),(R Z6951 u104 104),(R u39 Z2031 39),(R u39 Z2031 39)⟩,Z2815⟩,⟨⟨(R Z321 u8 8),(R (R Z4998 u12 12) u76 76),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1349,Z6224,Z1349,Z1349⟩,⟨Z2239,Z7494,Z2239,Z2239⟩,Z2999⟩,⟨⟨Z696,(R (R Z5379 u60 60) u124 124),Z696,Z696⟩,⟨(R u93 Z1491 93),(R Z6458 u88 88),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2421 109),Z7698,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3323⟩,⟨⟨Z991,Z5716,Z991,Z991⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6656,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R Z2652 u60 60),Z3589⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z4918 u12 12) u60 60) u76 76) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1196 u88 88),Z6080,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R Z2133 u97 97),Z7082,(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u64 Z2845 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R (R Z5026 u12 12) u60 60) u76 76) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1381,Z6274,Z1381,Z1381⟩,⟨(R (R Z2293 u76 76) u124 124),Z7516,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,(R Z3048 u124 124)⟩,⟨⟨(R u80 (R u72 Z811 72) 80),Z5417,(R u80 (R u72 Z811 72) 80),(R u80 (R u72 Z811 72) 80)⟩,⟨(R u29 Z1508 29),Z6498,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2512 113),Z7788,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3382⟩,⟨⟨Z1007,(R (R Z5840 u60 60) u124 124),Z1007,Z1007⟩,⟨Z1823,Z6694,Z1823,Z1823⟩,Z2681,Z3680⟩⟩,⟨⟨⟨(R u72 Z179 72),(R (R Z4952 u12 12) u76 76),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1227 u8 8),Z6126,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u98 Z2180 98),(R Z7147 u104 104),(R u98 Z2180 98),(R u98 Z2180 98)⟩,Z2867⟩,⟨⟨(R Z511 u76 76),(R (R Z5175 u60 60) u124 124),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1409,(R Z6370 u104 104),Z1409,Z1409⟩,⟨(R u109 Z2325 109),Z7547,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3183⟩,⟨⟨Z923,(R (R Z5503 u60 60) u124 124),Z923,Z923⟩,⟨(R u29 Z1557 29),Z6574,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2555 113),Z7846,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3463⟩,⟨⟨(R Z1040 u88 88),Z5935,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u98 Z1858 98),Z6801,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2755,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3765,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),Z5964,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1871,Z6813,Z1871,Z1871⟩,Z2764⟩,⟨⟨(R u1 Z195 1),(R (R Z4957 u12 12) u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1281 93),(R Z6140 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2197,(R Z7207 u104 104),Z2197,Z2197⟩,(R (R (R Z2892 u88 88) u104 104) u128 128)⟩,⟨⟨(R Z533 u12 12),Z5213,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨Z1414,Z6380,Z1414,Z1414⟩,⟨(R u45 Z2332 45),(R Z7567 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3209⟩,⟨⟨(R Z931 u81 81),(R (R Z5529 u60 60) u124 124),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u93 Z1580 93),Z6584,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2576 49),Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3843,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1120,Z6004,Z1120,Z1120⟩,⟨(R u39 Z1978 39),(R Z6858 u104 104),(R u39 Z1978 39),(R u39 Z1978 39)⟩,Z2783⟩,⟨⟨(R u72 Z285 72),(R (R Z4982 u12 12) u76 76),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1328,Z6198,Z1328,Z1328⟩,⟨Z2223,Z7325,Z2223,Z2223⟩,Z2978⟩,⟨⟨Z618,Z5328,Z618,Z618⟩,⟨(R (R Z1465 u76 76) u124 124),Z6428,(R (R Z1465 u76 76) u124 124),(R (R Z1465 u76 76) u124 124)⟩,⟨(R u45 Z2383 45),(R (R Z7652 u88 88) u104 104),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u64 Z3274 64)⟩,⟨⟨Z971,(R (R Z5644 u60 60) u124 124),Z971,Z971⟩,⟨(R u98 Z1750 98),(R Z6620 u104 104),(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 Z2614 113),Z3543⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3885,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1165,Z6050,Z1165,Z1165⟩,⟨(R u39 Z2038 39),(R (R Z6974 u88 88) u104 104),(R u39 Z2038 39),(R u39 Z2038 39)⟩,Z2828⟩,⟨⟨(R u72 Z334 72),(R (R Z5006 u12 12) u76 76),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1356,(R Z6246 u88 88),Z1356,Z1356⟩,⟨Z2247,(R Z7503 u88 88),Z2247,Z2247⟩,(R Z3023 u60 60)⟩,⟨⟨Z715,Z5399,Z715,Z715⟩,⟨(R u93 Z1496 93),(R Z6468 u88 88),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u80 Z2468 80),(R Z7705 u104 104),(R u80 Z2468 80),(R u80 Z2468 80)⟩,Z3335⟩,⟨⟨Z996,(R (R Z5747 u60 60) u124 124),Z996,Z996⟩,⟨(R u39 Z1772 39),Z6666,(R u39 Z1772 39),(R u39 Z1772 39)⟩,Z2664,Z3601⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4926 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1202,Z6094,Z1202,Z1202⟩,⟨Z2159,Z7088,Z2159,Z2159⟩,Z2850⟩,⟨⟨(R Z480 u12 12),(R (R (R (R Z5048 u12 12) u60 60) u76 76) u124 124),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1391,Z6288,Z1391,Z1391⟩,⟨(R u109 Z2314 109),Z7534,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R u80 (R u72 Z823 72) 80),(R (R Z5440 u60 60) u124 124),(R u80 (R u72 Z823 72) 80),(R u80 (R u72 Z823 72) 80)⟩,⟨(R u93 Z1530 93),Z6508,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2524 49),(R Z7804 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3422⟩,⟨⟨Z1019,(R (R Z5860 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1828,Z6726,Z1828,Z1828⟩,(R u113 Z2713 113),Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3794,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1083 93),Z5976,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R (R Z1920 u97 97) u103 103),(R Z6823 u88 88),(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2771⟩,⟨⟨(R u65 Z227 65),(R (R Z4964 u12 12) u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u93 Z1293 93),Z6150,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2205,Z7260,Z2205,Z2205⟩,(R u113 Z2927 113)⟩,⟨⟨Z551,(R (R Z5265 u60 60) u124 124),Z551,Z551⟩,⟨(R Z1434 u12 12),Z6394,(R Z1434 u12 12),(R Z1434 u12 12)⟩,⟨(R u45 Z2336 45),Z7582,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3254⟩,⟨⟨Z936,Z5550,Z936,Z936⟩,⟨(R u93 Z1592 93),Z6592,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u49 Z2586 49),Z3498⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z6012,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u39 Z1986 39),Z6874,(R u39 Z1986 39),(R u39 Z1986 39)⟩,Z2787⟩,⟨⟨Z298,(R (R (R (R Z4988 u12 12) u60 60) u76 76) u124 124),Z298,Z298⟩,⟨Z1337,Z6207,Z1337,Z1337⟩,⟨Z2230,Z7381,Z2230,Z2230⟩,Z2990⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z5339,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1484 93),Z6436,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2395 45),(R (R Z7662 u88 88) u104 104),(R u45 Z2395 45),(R u45 Z2395 45)⟩,(R u64 Z3284 64)⟩,⟨⟨(R Z983 u81 81),(R (R Z5669 u60 60) u124 124),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R u98 Z1754 98),Z6632,(R u98 Z1754 98),(R u98 Z1754 98)⟩,Z2626,Z3550⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4906 u12 12) u76 76),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1186,Z6058,Z1186,Z1186⟩,⟨(R u45 Z2084 45),Z7004,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R Z2837 u103 103)⟩,⟨⟨(R u80 (R u72 Z384 72) 80),(R (R Z5010 u12 12) u76 76),(R u80 (R u72 Z384 72) 80),(R u80 (R u72 Z384 72) 80)⟩,⟨Z1360,Z6252,Z1360,Z1360⟩,⟨Z2269,(R Z7507 u88 88),Z2269,Z2269⟩,Z3041⟩,⟨⟨(R Z748 u16 16),Z5408,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1501 29),(R Z6476 u88 88),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2492 49),Z7725,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3352⟩,⟨⟨Z1000,(R (R Z5780 u60 60) u124 124),Z1000,Z1000⟩,⟨Z1801,Z6680,Z1801,Z1801⟩,Z2673,Z3620⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4936 u12 12) u76 76),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨Z1210,Z6113,Z1210,Z1210⟩,⟨(R u98 Z2171 98),Z7092,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R u64 Z2854 64)⟩,⟨⟨Z502,(R (R (R (R Z5055 u12 12) u60 60) u76 76) u124 124),Z502,Z502⟩,⟨Z1396,(R Z6356 u88 88),Z1396,Z1396⟩,⟨(R u109 Z2318 109),(R Z7539 u104 104),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z900,Z5464,Z900,Z900⟩,⟨(R u93 Z1535 93),Z6516,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u49 Z2531 49),(R Z7810 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3452⟩,⟨⟨Z1029,(R (R Z5867 u60 60) u124 124),Z1029,Z1029⟩,⟨Z1838,Z6774,Z1838,Z1838⟩,Z2731,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R Z5984 u88 88),Z1098,Z1098⟩,⟨Z1948,Z6833,Z1948,Z1948⟩,Z2775⟩,⟨⟨Z247,(R (R Z4969 u12 12) u76 76),Z247,Z247⟩,⟨Z1309,Z6164,Z1309,Z1309⟩,⟨Z2212,Z7307,Z2212,Z2212⟩,Z2942⟩,⟨⟨Z557,(R (R Z5310 u60 60) u124 124),Z557,Z557⟩,⟨(R (R Z1439 u12 12) u60 60),Z6408,(R (R Z1439 u12 12) u60 60),(R (R Z1439 u12 12) u60 60)⟩,⟨(R u109 Z2356 109),Z7612,(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z958 u17 17),(R (R Z5584 u60 60) u124 124),(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1606,(R Z6604 u104 104),Z1606,Z1606⟩,(R u49 Z2590 49),Z3505⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3861,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1147 u88 88),Z6020,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u39 Z1999 39),(R Z6947 u88 88),(R u39 Z1999 39),(R u39 Z1999 39)⟩,(R u39 Z2803 39)⟩,⟨⟨(R u39 Z316 39),(R (R Z4993 u12 12) u76 76),(R u39 Z316 39),(R u39 Z316 39)⟩,⟨Z1346,Z6216,Z1346,Z1346⟩,⟨Z2236,Z7490,Z2236,Z2236⟩,(R Z2995 u124 124)⟩,⟨⟨Z688,(R (R Z5370 u60 60) u124 124),Z688,Z688⟩,⟨(R u93 Z1488 93),(R Z6450 u88 88),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2411 109),(R Z7673 u88 88),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3318⟩,⟨⟨(R Z988 u81 81),(R (R Z5705 u60 60) u124 124),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6640,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R Z2649 u60 60),Z3581⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4910 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1193,(R Z6070 u104 104),Z1193,Z1193⟩,⟨(R u109 Z2121 109),Z7029,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z2841⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5018 u12 12) u60 60) u76 76) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1374,Z6268,Z1374,Z1374⟩,⟨(R Z2290 u76 76),Z7513,(R Z2290 u76 76),(R Z2290 u76 76)⟩,Z3045⟩,⟨⟨Z767,Z5414,Z767,Z767⟩,⟨(R u29 Z1505 29),(R Z6484 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2507 113),Z7776,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3359⟩,⟨⟨Z1004,(R (R Z5799 u60 60) u124 124),Z1004,Z1004⟩,⟨(R Z1815 u97 97),Z6684,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R Z2678 u124 124),Z3649⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),(R (R Z4946 u12 12) u76 76),(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1222 u8 8),Z6120,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u98 Z2177 98),(R Z7137 u104 104),(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u64 Z2858 64)⟩,⟨⟨(R Z508 u76 76),Z5092,(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1406,Z6367,Z1406,Z1406⟩,⟨(R u109 Z2322 109),(R Z7543 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u64 Z3169 64)⟩,⟨⟨(R Z908 u17 17),(R (R Z5478 u60 60) u124 124),(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u29 Z1554 29),Z6528,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2552 113),Z7835,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3458⟩,⟨⟨(R Z1036 u88 88),Z5874,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1852,Z6797,Z1852,Z1852⟩,Z2750,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1111,Z5996,Z1111,Z1111⟩,⟨(R u98 Z1967 98),Z6850,(R u98 Z1967 98),(R u98 Z1967 98)⟩,Z2779⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z4976 u12 12) u60 60) u76 76) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1322,Z6184,Z1322,Z1322⟩,⟨Z2219,(R Z7312 u104 104),Z2219,Z2219⟩,Z2964⟩,⟨⟨(R Z561 u76 76),Z5317,(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1450,(R Z6420 u104 104),Z1450,Z1450⟩,⟨(R u109 Z2361 109),(R (R Z7635 u88 88) u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u64 Z3267 64)⟩,⟨⟨Z967,Z5602,Z967,Z967⟩,⟨(R Z1627 u16 16),(R Z6612 u104 104),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2604 113),Z3536⟩⟩,⟨⟨⟨Z88,Z3875,Z88,Z88⟩,⟨Z1154,Z6034,Z1154,Z1154⟩,⟨(R u39 Z2032 39),Z6952,(R u39 Z2032 39),(R u39 Z2032 39)⟩,Z2817⟩,⟨⟨(R u72 Z328 72),(R (R (R (R Z4999 u12 12) u60 60) u76 76) u124 124),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1351,Z6228,Z1351,Z1351⟩,⟨Z2240,Z7495,Z2240,Z2240⟩,Z3015⟩,⟨⟨(R u80 Z708 80),Z5381,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1492 93),(R Z6460 u88 88),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2424 109),Z7699,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3324⟩,⟨⟨Z992,(R (R Z5722 u60 60) u124 124),Z992,Z992⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6658,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R Z2653 u60 60),Z3591⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4919 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1197 u88 88),Z6082,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2136,(R Z7083 u88 88),Z2136,Z2136⟩,Z2846⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5039 u12 12) u60 60) u76 76) u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1383,Z6278,Z1383,Z1383⟩,⟨(R (R Z2294 u76 76) u124 124),Z7517,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,(R Z3049 u124 124)⟩,⟨⟨(R u80 (R u72 Z812 72) 80),Z5418,(R u80 (R u72 Z812 72) 80),(R u80 (R u72 Z812 72) 80)⟩,⟨(R u29 Z1510 29),Z6500,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2515 113),Z7789,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3384⟩,⟨⟨Z1008,(R (R Z5844 u60 60) u124 124),Z1008,Z1008⟩,⟨Z1824,Z6696,Z1824,Z1824⟩,(R u49 Z2682 49),Z3682⟩⟩,⟨⟨⟨(R u72 Z180 72),(R (R Z4953 u12 12) u76 76),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u29 Z1255 29),Z6128,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u98 Z2182 98),Z7165,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z512,(R (R Z5180 u60 60) u124 124),Z512,Z512⟩,⟨Z1410,(R Z6371 u104 104),Z1410,Z1410⟩,⟨(R u109 Z2326 109),Z7552,(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3205 u128 128)⟩,⟨⟨Z924,(R (R Z5506 u60 60) u124 124),Z924,Z924⟩,⟨(R u29 Z1564 29),Z6576,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 (R u98 Z2556 98) 113),Z3464⟩,⟨⟨(R Z1041 u88 88),Z5954,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1859 98),(R Z6806 u88 88),(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2757,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3767,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),Z5966,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z6818 u88 88),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2768⟩,⟨⟨(R u1 Z201 1),(R (R Z4959 u12 12) u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1286 93),Z6142,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2198,Z7209,Z2198,Z2198⟩,Z2893⟩,⟨⟨(R Z534 u12 12),(R (R Z5219 u60 60) u124 124),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨Z1415,Z6382,Z1415,Z1415⟩,⟨(R u45 Z2333 45),(R (R Z7570 u88 88) u104 104),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3211⟩,⟨⟨(R Z932 u81 81),Z5531,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u93 Z1581 93),Z6586,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2577 49),Z3491⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3849,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1128,Z6006,Z1128,Z1128⟩,⟨(R u39 Z1982 39),Z6863,(R u39 Z1982 39),(R u39 Z1982 39)⟩,Z2784⟩,⟨⟨(R u72 Z286 72),(R (R Z4984 u12 12) u76 76),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1330,Z6200,Z1330,Z1330⟩,⟨Z2224,(R Z7340 u88 88),Z2224,Z2224⟩,Z2979⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5330,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1473 29),Z6430,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2385 45),(R Z7653 u88 88),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R u64 Z3278 64)⟩,⟨⟨Z979,(R (R Z5650 u60 60) u124 124),Z979,Z979⟩,⟨(R u98 Z1751 98),(R Z6622 u104 104),(R u98 Z1751 98),(R u98 Z1751 98)⟩,(R u113 Z2615 113),Z3545⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3889,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1167,Z6052,Z1167,Z1167⟩,⟨Z2041,(R Z6975 u88 88),Z2041,Z2041⟩,Z2831⟩,⟨⟨(R Z352 u103 103),(R (R Z5007 u12 12) u76 76),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1357,(R Z6248 u88 88),Z1357,Z1357⟩,⟨(R (R Z2266 u12 12) u60 60),(R (R Z7504 u88 88) u104 104),(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3025⟩,⟨⟨Z722,(R (R Z5400 u60 60) u124 124),Z722,Z722⟩,⟨(R u93 Z1497 93),(R Z6470 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u80 Z2474 80),(R Z7706 u104 104),(R u80 Z2474 80),(R u80 Z2474 80)⟩,Z3337⟩,⟨⟨Z997,(R (R Z5750 u60 60) u124 124),Z997,Z997⟩,⟨(R Z1789 u33 33),Z6668,(R Z1789 u33 33),(R Z1789 u33 33)⟩,Z2666,Z3613⟩⟩,⟨⟨⟨Z139,(R (R Z4927 u12 12) u76 76),Z139,Z139⟩,⟨Z1203,Z6096,Z1203,Z1203⟩,⟨(R u98 Z2164 98),Z7089,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u64 Z2851 64)⟩,⟨⟨(R Z483 u12 12),(R (R (R (R Z5051 u12 12) u60 60) u76 76) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1392,Z6350,Z1392,Z1392⟩,⟨(R u109 Z2315 109),Z7535,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z5442,(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨(R u93 Z1531 93),Z6510,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2526 49),(R Z7806 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3427⟩,⟨⟨Z1023,(R (R Z5861 u60 60) u124 124),Z1023,Z1023⟩,⟨Z1835,Z6737,Z1835,Z1835⟩,(R u113 Z2714 113),Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1091 u81 81),Z5978,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1924,(R Z6824 u88 88),Z1924,Z1924⟩,Z2772⟩,⟨⟨(R u65 Z232 65),(R (R Z4966 u12 12) u76 76),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u93 Z1299 93),Z6154,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2206,(R Z7267 u104 104),Z2206,Z2206⟩,(R u113 Z2928 113)⟩,⟨⟨Z554,(R (R Z5274 u60 60) u124 124),Z554,Z554⟩,⟨(R Z1435 u60 60),(R Z6402 u88 88),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2337 45),Z7598,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3255⟩,⟨⟨Z941,Z5568,Z941,Z941⟩,⟨(R u93 Z1593 93),Z6594,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2587 49),Z3500⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3855,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R Z1144 u88 88),Z6014,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u39 Z1987 39),Z6875,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u39 Z2795 39)⟩,⟨⟨Z300,(R (R Z4989 u12 12) u76 76),Z300,Z300⟩,⟨Z1342,Z6210,Z1342,Z1342⟩,⟨Z2232,Z7383,Z2232,Z2232⟩,Z2991⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5349 u60 60) u124 124),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1485 93),Z6440,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R Z7663 u88 88) u104 104),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,(R u64 (R Z3285 u60 60) 64)⟩,⟨⟨(R Z984 u81 81),Z5671,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R u98 Z1755 98),Z6634,(R u98 Z1755 98),(R u98 Z1755 98)⟩,Z2628,Z3566⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4907 u12 12) u76 76),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1187,Z6060,Z1187,Z1187⟩,⟨(R u109 Z2110 109),(R Z7011 u104 104),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z2838 u103 103)⟩,⟨⟨(R u80 (R u72 Z390 72) 80),(R (R Z5011 u12 12) u76 76),(R u80 (R u72 Z390 72) 80),(R u80 (R u72 Z390 72) 80)⟩,⟨Z1368,Z6258,Z1368,Z1368⟩,⟨Z2270,(R Z7508 u88 88),Z2270,Z2270⟩,Z3042⟩,⟨⟨Z750,(R (R Z5409 u60 60) u124 124),Z750,Z750⟩,⟨(R u29 Z1502 29),(R Z6478 u88 88),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2495 49),(R Z7769 u104 104),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3353⟩,⟨⟨Z1001,(R (R Z5783 u60 60) u124 124),Z1001,Z1001⟩,⟨(R (R Z1812 u97 97) u103 103),Z6681,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R Z2675 u124 124),Z3642⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4939 u12 12) u76 76),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1212,Z6114,Z1212,Z1212⟩,⟨(R u98 Z2173 98),Z7093,(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R u64 Z2855 64)⟩,⟨⟨Z505,(R (R Z5056 u12 12) u76 76),Z505,Z505⟩,⟨Z1401,Z6358,Z1401,Z1401⟩,⟨(R u109 Z2319 109),(R Z7540 u104 104),(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R Z904 u17 17),Z5466,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1536 93),Z6518,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2549 113),(R Z7813 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3454⟩,⟨⟨Z1030,(R (R Z5869 u60 60) u124 124),Z1030,Z1030⟩,⟨(R u98 Z1846 98),Z6793,(R u98 Z1846 98),(R u98 Z1846 98)⟩,Z2734,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1107,Z5986,Z1107,Z1107⟩,⟨(R u98 Z1956 98),Z6834,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z2776⟩,⟨⟨Z256,(R (R Z4970 u12 12) u76 76),Z256,Z256⟩,⟨Z1310,Z6172,Z1310,Z1310⟩,⟨Z2213,(R Z7308 u88 88),Z2213,Z2213⟩,Z2946⟩,⟨⟨Z558,(R (R Z5311 u60 60) u124 124),Z558,Z558⟩,⟨Z1440,Z6414,Z1440,Z1440⟩,⟨(R u109 Z2357 109),Z7618,(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z959 u17 17),(R (R Z5585 u60 60) u124 124),(R Z959 u17 17),(R Z959 u17 17)⟩,⟨Z1617,(R Z6606 u104 104),Z1617,Z1617⟩,(R u49 Z2591 49),Z3506⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3866,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1148,Z6022,Z1148,Z1148⟩,⟨(R u39 Z2001 39),Z6948,(R u39 Z2001 39),(R u39 Z2001 39)⟩,Z2805⟩,⟨⟨Z317,(R (R Z4995 u12 12) u76 76),Z317,Z317⟩,⟨Z1347,Z6218,Z1347,Z1347⟩,⟨Z2237,Z7492,Z2237,Z2237⟩,(R Z2996 u124 124)⟩,⟨⟨(R Z694 u16 16),Z5376,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1489 93),(R Z6451 u88 88),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2412 109),(R Z7680 u88 88),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3319⟩,⟨⟨Z989,(R (R Z5706 u60 60) u124 124),Z989,Z989⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6648,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R Z2650 u60 60),Z3585⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4912 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1194,Z6074,Z1194,Z1194⟩,⟨(R u109 Z2122 109),Z7039,(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z2843⟩,⟨⟨(R u65 Z434 65),(R (R Z5019 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1377,Z6270,Z1377,Z1377⟩,⟨(R (R Z2291 u76 76) u124 124),(R Z7514 u104 104),(R (R Z2291 u76 76) u124 124),(R (R Z2291 u76 76) u124 124)⟩,(R Z3046 u124 124)⟩,⟨⟨Z776,(R (R Z5415 u60 60) u124 124),Z776,Z776⟩,⟨(R u29 Z1506 29),(R Z6486 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2508 113),Z7777,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3373⟩,⟨⟨Z1005,(R (R Z5811 u60 60) u124 124),Z1005,Z1005⟩,⟨(R (R Z1817 u97 97) u103 103),Z6690,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R Z2679 u124 124),Z3651⟩⟩,⟨⟨⟨(R u72 Z173 72),(R (R Z4948 u12 12) u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R Z1224 u8 8),(R Z6122 u88 88),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2178,Z7138,Z2178,Z2178⟩,Z2859⟩,⟨⟨(R Z509 u76 76),Z5105,(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1407,Z6368,Z1407,Z1407⟩,⟨(R u109 Z2323 109),(R Z7544 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u64 Z3170 64)⟩,⟨⟨Z920,(R (R Z5496 u60 60) u124 124),Z920,Z920⟩,⟨(R u29 Z1555 29),(R Z6570 u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2553 113),Z7838,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3460⟩,⟨⟨(R Z1037 u88 88),Z5875,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1853,(R Z6798 u104 104),Z1853,Z1853⟩,Z2753,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1114,(R Z5998 u104 104),Z1114,Z1114⟩,⟨(R u98 Z1968 98),Z6851,(R u98 Z1968 98),(R u98 Z1968 98)⟩,Z2780⟩,⟨⟨(R Z273 u8 8),(R (R Z4977 u12 12) u76 76),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1323,(R Z6186 u88 88),Z1323,Z1323⟩,⟨Z2220,Z7313,Z2220,Z2220⟩,Z2965⟩,⟨⟨(R Z562 u76 76),Z5318,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1462 u76 76) u124 124),Z6422,(R (R Z1462 u76 76) u124 124),(R (R Z1462 u76 76) u124 124)⟩,⟨(R u109 Z2363 109),(R Z7637 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u64 Z3268 64)⟩,⟨⟨Z968,(R (R Z5605 u60 60) u124 124),Z968,Z968⟩,⟨(R u80 Z1644 80),(R Z6614 u104 104),(R u80 Z1644 80),(R u80 Z1644 80)⟩,(R u113 Z2605 113),Z3538⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3880,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z6036,Z1155,Z1155⟩,⟨(R u39 Z2033 39),Z6953,(R u39 Z2033 39),(R u39 Z2033 39)⟩,Z2818⟩,⟨⟨(R u72 Z329 72),(R (R Z5002 u12 12) u76 76),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1353,Z6238,Z1353,Z1353⟩,⟨Z2241,Z7496,Z2241,Z2241⟩,Z3018⟩,⟨⟨(R u80 Z709 80),Z5386,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1493 93),(R (R Z6462 u88 88) u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2435,Z7700,Z2435,Z2435⟩,Z3325⟩,⟨⟨Z993,(R (R Z5735 u60 60) u124 124),Z993,Z993⟩,⟨Z1765,Z6660,Z1765,Z1765⟩,(R Z2654 u60 60),Z3594⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4921 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1198 u88 88),Z6086,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2146,Z7084,Z2146,Z2146⟩,Z2847⟩,⟨⟨Z455,(R (R Z5040 u12 12) u76 76),Z455,Z455⟩,⟨Z1384,Z6280,Z1384,Z1384⟩,⟨(R u45 Z2302 45),(R Z7531 u104 104),(R u45 Z2302 45),(R u45 Z2302 45)⟩,(R Z3050 u124 124)⟩,⟨⟨(R u80 (R u72 Z817 72) 80),Z5422,(R u80 (R u72 Z817 72) 80),(R u80 (R u72 Z817 72) 80)⟩,⟨Z1526,(R Z6502 u104 104),Z1526,Z1526⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7797 u104 104),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3385⟩,⟨⟨Z1009,(R (R Z5847 u60 60) u124 124),Z1009,Z1009⟩,⟨Z1825,Z6704,Z1825,Z1825⟩,(R u49 Z2687 49),Z3683⟩⟩,⟨⟨⟨(R u72 Z186 72),(R (R Z4954 u12 12) u76 76),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R u29 Z1260 29),Z6134,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2185,Z7202,Z2185,Z2185⟩,(R (R Z2889 u88 88) u104 104)⟩,⟨⟨Z524,Z5194,Z524,Z524⟩,⟨Z1411,(R Z6372 u104 104),Z1411,Z1411⟩,⟨(R u109 Z2328 109),Z7553,(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3206 u128 128)⟩,⟨⟨Z926,(R (R Z5507 u60 60) u124 124),Z926,Z926⟩,⟨(R u29 Z1565 29),Z6578,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 Z2557 113),Z3465⟩,⟨⟨Z1042,Z5958,Z1042,Z1042⟩,⟨(R u98 Z1860 98),Z6807,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2760,Z3758⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28989 ok28989)
