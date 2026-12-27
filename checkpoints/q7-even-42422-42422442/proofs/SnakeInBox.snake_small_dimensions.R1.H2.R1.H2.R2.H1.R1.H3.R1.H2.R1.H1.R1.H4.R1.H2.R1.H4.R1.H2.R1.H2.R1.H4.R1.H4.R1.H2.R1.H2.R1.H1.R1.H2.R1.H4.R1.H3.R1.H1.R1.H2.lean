import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1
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
private def s27970 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506485) (lf 9002947965552190685254) (lf 57349)) (node (lf 1351717) (lf 1008916274136809539) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 963880277192015912) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510338081) (lf 1062940781927301158) (lf 6510338081) (lf 6510338081))) (node (node (lf 1188989884648439812) (lf 3473755) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11142112669538808283150) (lf 1008893188150919198) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 100344827939107644646129676) (lf 8265042160611307880494) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040911015) (lf 738667307118886924) (lf 16040911015) (lf 16040911015))) (node (node (lf 1712265) (lf 774708756574732316) (lf 1712265) (lf 1712265)) (node (lf 93696104730989123407855654) (lf 864776894657396764) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 102762974726248130400632852) (lf 963870383332311094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135041812513980628) (lf 1062977065341255700) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7896026205551489900690) (lf 1008900880973979692) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 4094074925) (lf 8264925058224903012382) (lf 4094074925) (lf 4094074925)) (node (lf 123709622493385) (lf 1135024762163953750) (lf 123709622493385) (lf 123709622493385)) (node (lf 3482023) (lf 9002839860469435924516) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597579) (lf 3408193) (lf 1099008067020685420) (lf 1597579)) (node (lf 88859811120682653817520134) (lf 1135019264605519939) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 783720898397323308) (lf 44535120437257) (lf 44535120437257)) (node (lf 827459) (lf 127556637384774) (lf 827459) (lf 827459))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 1433773) (lf 1135002773810544686) (lf 1433773) (lf 1433773)) (node (lf 61028331806791) (lf 8264961099116549947444) (lf 61028331806791) (lf 61028331806791)) (node (lf 15772246187) (lf 1044949472155140108) (lf 15772246187) (lf 15772246187))) (node (node (lf 46732801187861) (lf 85769423708188) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 7084360458003596869660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9002984002601856041108) (lf 9298077853035035983936) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1112522164304265398) (lf 1044949472826228758) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 972878684850667668) (lf 95665028358190) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9298023808193998979228) (lf 8265006123018195828766) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1007691) (lf 882790748511567884) (lf 1007691) (lf 1007691)) (node (lf 3244303) (lf 9076689887159191650340) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221568645) (lf 3424585) (lf 13221568645) (lf 13221568645)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 114912455598217) (lf 864785693971841068) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925283) (lf 1099008061853302892) (lf 1925283) (lf 1925283))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 31339638464533) (lf 105563317731392) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843434569) (lf 8265060178308352278580) (lf 62127843434569) (lf 62127843434569)) (node (lf 1135037413527748780) (lf 7969732108252646506510) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 117108525670533) (lf 89620801503262) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115288719541) (lf 8265042150715703230492) (lf 106115288719541) (lf 106115288719541)) (node (lf 122610110881943) (lf 8265060189303468556360) (lf 122610110881943) (lf 122610110881943)) (node (lf 139104664527037) (lf 972868784883023904) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 103914386137229) (lf 1008913531129298998) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564847) (lf 9298113863140357341214) (lf 1564847) (lf 1564847)) (node (lf 8389402717) (lf 85222217744406) (lf 8389402717) (lf 8389402717)) (node (lf 3440927) (lf 1044936279760240678) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617434119) (lf 3342673) (lf 2617434119) (lf 2617434119)) (node (lf 11068532865973856059404) (lf 864776900563173404) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 15772262603) (lf 9298122878036193493036) (lf 15772262603) (lf 15772262603)) (node (lf 16443547845) (lf 8707610875103090622472) (lf 16443547845) (lf 16443547845))) (node (node (lf 9961593097067773902854) (lf 112160387203139) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 101716973625493) (lf 1008922874964869204) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309199059) (lf 7822284278442500816950) (lf 16309199059) (lf 16309199059)) (node (lf 16577896691) (lf 9002686729286012026900) (lf 16577896691) (lf 16577896691))) (node (node (lf 87421443301523) (lf 123151745310760) (lf 87421443301523) (lf 87421443301523)) (node (lf 94905178124558540946620442) (lf 1134992876326748188) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 53332287348821) (lf 9298113888429124780108) (lf 53332287348821) (lf 53332287348821)) (node (lf 8389533793) (lf 134155988795424) (lf 8389533793) (lf 8389533793))) (node (node (lf 999903581552459926) (lf 1008913531800387648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1613893) (lf 98963563118632) (lf 1613893) (lf 1613893)) (node (lf 14832738461) (lf 15570526240) (lf 14832738461) (lf 14832738461)) (node (lf 3375405) (lf 1099005864776204344) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424567) (lf 1108013064970485830) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1135017070347386952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 963880284776317062) (lf 1008918473160097832) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6510288929) (lf 127555697860664) (lf 6510288929) (lf 6510288929))) (node (node (lf 1188989886728839172) (lf 3375457) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 11142328850567594819598) (lf 117657945423912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 112713566560397) (lf 8265060175009817395246) (lf 112713566560397) (lf 112713566560397)) (node (lf 128108541542600) (lf 7305649320498383061004) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570207763) (lf 900805692213452828) (lf 5570207763) (lf 5570207763)) (node (lf 93696104730988573316399126) (lf 85769423487004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771155) (lf 7527172407557188288576) (lf 134704738771155) (lf 134704738771155)) (node (lf 9298262528114529304756) (lf 6789140491931134230550) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 84122774184073) (lf 107213927350316) (lf 84122774184073) (lf 84122774184073)) (node (lf 8389107757) (lf 7896017198347805163550) (lf 8389107757) (lf 8389107757)) (node (lf 1008925627905638600) (lf 85221278220296) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 3211529) (lf 7969876235535350530084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1089541) (lf 3227973) (lf 9076897092324469669996) (lf 1089541)) (node (lf 819750800901554310) (lf 117653516173379) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12101460473106039095304) (lf 7527082324569524437036) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 106994141370981130044981282) (lf 1107994368239648838) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7453250302387237781643) (lf 3424633) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1466419) (lf 1008905282778824756) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 7822284277342989189172) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727060930605) (lf 9003074034455920082956) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321931657363) (lf 1135014318951071772) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651826838) (lf 7084369465202851627036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 7896161332227578953792) (lf 65426915254343) (lf 65426915254343)) (node (lf 974937) (lf 747687700647411744) (lf 974937) (lf 974937))) (node (node (lf 237595) (lf 98961281540148) (lf 237595) (lf 237595)) (node (lf 4362592287) (lf 8265042151815214858270) (lf 4362592287) (lf 4362592287)) (node (lf 1810635) (lf 698140415144149006) (lf 1810635) (lf 1810635)) (node (lf 3195157) (lf 8781587017975575740452) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074183301) (lf 3440973) (lf 11074183301) (lf 11074183301)) (node (lf 11745468587) (lf 123156241973344) (lf 11745468587) (lf 11745468587)) (node (lf 128107668971721) (lf 9298059827641410191404) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876069) (lf 1044912088490803208) (lf 1876069) (lf 1876069))) (node (node (lf 11611119757) (lf 86871619690526) (lf 11611119757) (lf 11611119757)) (node (lf 93091568025198314593337380) (lf 1008916277895102536) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 62128917192781) (lf 1008905279020580916) (lf 62128917192781) (lf 62128917192781)) (node (lf 110620845065368920025317422) (lf 9076536752677232869390) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 7822230218758660702340) (lf 963857187447791646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105565532897460) (lf 8265060165114212745244) (lf 105565532897460) (lf 105565532897460)) (node (lf 135804116164807) (lf 8265096218100487585864) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104060407996) (lf 891820483057057824) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 990895282651873420) (lf 900825489529700416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11806208975238779568160) (lf 9298167906335885885470) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 6241820701) (lf 127553751924758) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 1044942876830105638) (lf 3178785) (lf 3178785)))) (node (node (node (lf 10134560903) (lf 3473749) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 1008892088639291420) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388921925) (lf 8264952088618760306734) (lf 44535388921925) (lf 44535388921925)) (node (lf 1892455) (lf 7969876220142187741192) (lf 1892455) (lf 1892455))) (node (node (lf 11745222795) (lf 116561320018004) (lf 11745222795) (lf 11745222795)) (node (lf 6936804533563976614036) (lf 117657945636950) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 9298023804341949300790) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577880243) (lf 7305649324896429572116) (lf 16577880243) (lf 16577880243))) (node (node (lf 100615985504407) (lf 138549404860456) (lf 100615985504407) (lf 100615985504407)) (node (lf 1548443) (lf 918821190502776862) (lf 1548443) (lf 1548443)) (node (lf 5973401673) (lf 9298167931624653324364) (lf 5973401673) (lf 5973401673)) (node (lf 925761) (lf 7305658340891777351716) (lf 925761) (lf 925761))) (node (node (lf 53330676293663) (lf 1135012667535654947) (lf 53330676293663) (lf 53330676293663)) (node (lf 97926681115941660810297348) (lf 1008906378532012072) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338079) (lf 747687708499165220) (lf 6510338079) (lf 6510338079)) (node (lf 3506477) (lf 7969885260326791331908) (lf 3506477) (lf 3506477))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1071984268622544976) (lf 1335429)) (node (lf 1026915284114751620) (lf 954875276826345539) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1646665) (lf 138546787237928) (lf 1646665) (lf 1646665)) (node (lf 123709890961617) (lf 891820486613844036) (lf 123709890961617) (lf 123709890961617))) (node (node (lf 13490004101) (lf 3309923) (lf 13490004101) (lf 13490004101)) (node (lf 11745419407) (lf 864785696656195628) (lf 11745419407) (lf 11745419407)) (node (lf 121509793800333) (lf 954858786031042606) (lf 121509793800333) (lf 121509793800333)) (node (lf 15638249672) (lf 8707601870102859120652) (lf 15638249672) (lf 15638249672))) (node (node (lf 10134659219) (lf 89620667285532) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091751) (lf 774704905331245084) (lf 105015777091751) (lf 105015777091751)) (node (lf 134704738771141) (lf 8265042170506912530496) (lf 134704738771141) (lf 134704738771141)) (node (lf 7986667575) (lf 7969732112650693017622) (lf 7986667575) (lf 7986667575))) (node (node (lf 119307280507017) (lf 810743601377476654) (lf 119307280507017) (lf 119307280507017)) (node (lf 12953559197) (lf 7379517371482252951582) (lf 12953559197) (lf 12953559197)) (node (lf 1008925627905540248) (lf 936833943771676680) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3326217) (lf 9002893903664964468772) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3162439) (lf 4630585349) (lf 4630585349)) (node (lf 8486322024707295297670) (lf 13087146062) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013063) (lf 7379517379178834346028) (lf 119311039013063) (lf 119311039013063)) (node (lf 1876163) (lf 127557845344344) (lf 1876163) (lf 1876163))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 16308936883) (lf 1008906382290452534) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929465358) (lf 7527172400960118521908) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127639725) (lf 6051207674188580175886) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 117108525670547) (lf 810737553727979550) (lf 117108525670547) (lf 117108525670547)) (node (lf 31339772813353) (lf 7527136358968959959068) (lf 31339772813353) (lf 31339772813353)) (node (lf 103367511432038939215151174) (lf 8265105220901695832128) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 958521) (lf 936838887815544864) (lf 958521) (lf 958521))) (node (node (lf 1269907) (lf 1008913530995081268) (lf 1269907) (lf 1269907)) (node (lf 12953575607) (lf 918821192918990878) (lf 12953575607) (lf 12953575607)) (node (lf 1826971) (lf 891797947900542990) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 8781623046772594769956) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 15772016811) (lf 1135030259721961539) (lf 15772016811) (lf 15772016811)) (node (lf 8560262142083443769540) (lf 1008900880974069804) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 6778560549) (lf 747672307484590088) (lf 6778560549) (lf 6778560549))) (node (node (lf 112711552966797) (lf 95667712712750) (lf 112711552966797) (lf 112711552966797)) (node (lf 93091568025198314593222676) (lf 112160387498060) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078771784) (lf 8265105214304626065460) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 7584211053) (lf 1044943974731137038) (lf 7584211053) (lf 7584211053))) (node (node (lf 47830836371475) (lf 89620801781790) (lf 47830836371475) (lf 47830836371475)) (node (lf 499755) (lf 85769423798300) (lf 499755) (lf 499755)) (node (lf 135804116066455) (lf 963880278936961096) (lf 135804116066455) (lf 135804116066455)) (node (lf 16510730462) (lf 1098986069003108384) (lf 16510730462) (lf 16510730462))) (node (node (lf 52229017165847) (lf 918841539252813888) (lf 52229017165847) (lf 52229017165847)) (node (lf 565315) (lf 1008900880973791272) (lf 565315) (lf 565315)) (node (lf 15101305045) (lf 90168208162848) (lf 15101305045) (lf 15101305045)) (node (lf 3326245) (lf 1099005863568244774) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 783713206781984798) (lf 12684992653) (lf 12684992653)) (node (lf 44535388872717) (lf 8264961095818015064110) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986798631) (lf 1044953869933281288) (lf 7986798631) (lf 7986798631))) (node (node (lf 783713206178758790) (lf 123158389784672) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 9002857884217955877012) (lf 138548666663024) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 46734814781461) (lf 900819988549009462) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 8781388850795878055956) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 900814494413422636) (lf 118209782161559) (lf 118209782161559)) (node (lf 1466539) (lf 1134993975837786142) (lf 1466539) (lf 1466539)) (node (lf 6510288969) (lf 1135030259721961550) (lf 6510288969) (lf 6510288969)) (node (lf 3195139) (lf 8707610890496253411364) (lf 3195139) (lf 3195139))) (node (node (lf 1297089473536073758) (lf 918844280247222339) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 8412670172896167502018) (lf 105558351282216) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15101321431) (lf 127554355945508) (lf 15101321431) (lf 15101321431)) (node (lf 3440943) (lf 8707800059272789360708) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1335431) (lf 3506491) (lf 1099005866923688024) (lf 1335431)) (node (lf 25841275035655) (lf 112161125695564) (lf 25841275035655) (lf 25841275035655)) (node (lf 48933703852103) (lf 117655261069352) (lf 48933703852103) (lf 48933703852103)) (node (lf 123709958062288) (lf 1098986071620747332) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1006739467) (lf 3408241) (lf 1006739467) (lf 1006739467)) (node (lf 131403384971431) (lf 864786796167823406) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707800064226900869260) (lf 9298122879135705120814) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906726091) (lf 7969876222341210996748) (lf 15906726091) (lf 15906726091))) (node (node (lf 7748434236364146507923) (lf 963856087936163868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 7822203199355556839452) (lf 135802102669479) (lf 135802102669479)) (node (lf 134704470204565) (lf 7822338327135587500096) (lf 134704470204565) (lf 134704470204565)) (node (lf 16577781975) (lf 9002749780780306956310) (lf 16577781975) (lf 16577781975))) (node (node (lf 119309428007061) (lf 95668451000366) (lf 119309428007061) (lf 119309428007061)) (node (lf 16980091061) (lf 7379562407478526738462) (lf 16980091061) (lf 16980091061)) (node (lf 761931) (lf 85221546655756) (lf 761931) (lf 761931)) (node (lf 3260685) (lf 1044943976207532068) (lf 3260685) (lf 3260685)))) (node (node (node (lf 4630814725) (lf 3293511) (lf 4630814725) (lf 4630814725)) (node (lf 31338833158153) (lf 1008922877850550356) (lf 31338833158153) (lf 31338833158153)) (node (lf 119310502125705) (lf 7379562415175108132908) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892547) (lf 130857454231662) (lf 1892547) (lf 1892547))) (node (node (lf 9887797112474035109892) (lf 3441021) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1482805) (lf 105563317452864) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 8265042163909842763828) (lf 44535523156041) (lf 44535523156041)) (node (lf 1135037413930598604) (lf 6789140487533087719438) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 99516071190661) (lf 900806791725080606) (lf 99516071190661) (lf 99516071190661)) (node (lf 35737953542185) (lf 8265006121918684200988) (lf 35737953542185) (lf 35737953542185)) (node (lf 103367511432038939215052822) (lf 9298167925027583557696) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1024123) (lf 1098968476816801824) (lf 1024123) (lf 1024123))) (node (node (lf 33537050976269) (lf 1135006070465912884) (lf 33537050976269) (lf 33537050976269)) (node (lf 12819292335) (lf 86868935426078) (lf 12819292335) (lf 12819292335)) (node (lf 999920077649821850) (lf 1071941932995690510) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3490077) (lf 1099005863434027044) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4764803079) (lf 3490127) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 138551552344176) (lf 59926403915789) (lf 59926403915789)) (node (lf 8560262142083443769480) (lf 954857686519414828) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241445) (lf 1044925282630533128) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 105563317362752) (lf 43432789794827) (lf 43432789794827)) (node (lf 134702322573477) (lf 123155503644750) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728595) (lf 1135006070466281524) (lf 1728595) (lf 1728595)) (node (lf 1657386792662171728) (lf 1062977064938602510) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 10256632915856606773254) (lf 1134993975838007326) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1007679) (lf 963856089681149980) (lf 1007679) (lf 1007679)) (node (lf 9076770979996205891734) (lf 1008918473160114252) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 135255903944894) (lf 1062963868517138464) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 86441664369572614550798350) (lf 963875879145463872) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1614019) (lf 95662746484776) (lf 1614019) (lf 1614019)) (node (lf 14832804045) (lf 108862053597216) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1044953873154506808) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3277145) (lf 13356032135) (lf 13356032135)) (node (lf 1433647) (lf 918821195603345438) (lf 1433647) (lf 1433647)) (node (lf 100344827939109294114947140) (lf 7896071250339426730030) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257863) (lf 6051171644292049518604) (lf 15638257863) (lf 15638257863))) (node (node (lf 1712271) (lf 138551552573564) (lf 1712271) (lf 1712271)) (node (lf 31339772698647) (lf 7526983236581629083676) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 9298077847537477845046) (lf 64327403610133) (lf 64327403610133)) (node (lf 139104664576181) (lf 7674737328758622568468) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 118208171532423) (lf 94568939372588) (lf 118208171532423) (lf 118208171532423)) (node (lf 1548349) (lf 9297933719155262193694) (lf 1548349) (lf 1548349)) (node (lf 119311441764505) (lf 9298167936022699835476) (lf 119311441764505) (lf 119311441764505)) (node (lf 3293443) (lf 7969822192339821985828) (lf 3293443) (lf 3293443))) (node (node (lf 1351843) (lf 109956397858883) (lf 1351843) (lf 1351843)) (node (lf 8412670172895966150788) (lf 105560632983592) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 14967038111) (lf 828753601303609382) (lf 14967038111) (lf 14967038111)) (node (lf 3375413) (lf 1099005865581510724) (lf 3375413) (lf 3375413)))))) (node (node (node (node (node (lf 90117) (lf 3522869) (lf 1044953874094030918) (lf 90117)) (node (lf 29140078370853) (lf 1008916280780783688) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217821732469624815622) (lf 1008916274136809512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510321753) (lf 936849887965347896) (lf 6510321753) (lf 6510321753))) (node (node (lf 9740205152082650513412) (lf 3490139) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328850567594852390) (lf 86871620059166) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 100344827939109294114897932) (lf 900815590502498350) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 6125057699778824273932) (lf 16577781959) (lf 16577781959))) (node (node (lf 114358739894408) (lf 774704902311346204) (lf 114358739894408) (lf 114358739894408)) (node (lf 93696104730989123407855638) (lf 900805692213231644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974708232082422267924) (lf 1008906379606097974) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1135041812513980596) (lf 9076861015148939018260) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 7896026202252887867526) (lf 1008913530458210348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 4094074909) (lf 783713204097630238) (lf 4094074909) (lf 4094074909)) (node (lf 123709622493337) (lf 1135030259722092640) (lf 123709622493337) (lf 123709622493337)) (node (lf 3514795) (lf 9076626836764408348708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1108015266275442796) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1135019269370642508) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166948361) (lf 8264925065921484406828) (lf 48933166948361) (lf 48933166948361)) (node (lf 827427) (lf 1062958374113345606) (lf 827427) (lf 827427))) (node (node (lf 13624254603) (lf 3309943) (lf 13624254603) (lf 13624254603)) (node (lf 1581231) (lf 864790094702706740) (lf 1581231) (lf 1581231)) (node (lf 44535523106831) (lf 819754095744565300) (lf 44535523106831) (lf 44535523106831)) (node (lf 1071986469458493610) (lf 8707800028486463782924) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 10182981046450943836164) (lf 107212853608476) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002017000365523092) (lf 1008911876090347584) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974965) (lf 1044953870872805398) (lf 974965) (lf 974965))) (node (node (lf 972878684850667656) (lf 864790088998453300) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1564735) (lf 864777997390446622) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 127553751842828) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3260687) (lf 7969930278730879074340) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000375941) (lf 3457353) (lf 10000375941) (lf 10000375941)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 128107668906181) (lf 9298023798844391161900) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990851) (lf 1108015258624950299) (lf 1990851) (lf 1990851))) (node (node (lf 10537246853) (lf 85772108062748) (lf 10537246853) (lf 10537246853)) (node (lf 64325255864341) (lf 1135012669415194688) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192783) (lf 918833287546896436) (lf 62128917192783) (lf 62128917192783)) (node (lf 1957999) (lf 1044925283033186318) (lf 1957999) (lf 1957999))) (node (node (lf 117110136348821) (lf 86866653634590) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107974297) (lf 900805694897848348) (lf 101717107974297) (lf 101717107974297)) (node (lf 135804250415303) (lf 963880277192065096) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104597410012) (lf 127554489204768) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 846763051944411276) (lf 100063074869302) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1564831) (lf 963857189192777758) (lf 1564831) (lf 1564831)) (node (lf 6510321693) (lf 747682760361295894) (lf 6510321693) (lf 6510321693)) (node (lf 3473695) (lf 8707691956389057855526) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764917767) (lf 3375445) (lf 4764917767) (lf 4764917767)) (node (lf 11068532865973856010252) (lf 900805697582202908) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13758980235) (lf 1008900882047959084) (lf 13758980235) (lf 13758980235)) (node (lf 16443547813) (lf 7674674271766769500168) (lf 16443547813) (lf 16443547813))) (node (node (lf 9961593105863866925062) (lf 112163273506892) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 134702591025317) (lf 116558434009172) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916691) (lf 7896071254737473241142) (lf 14295916691) (lf 14295916691)) (node (lf 16443662547) (lf 738671705165398036) (lf 16443662547) (lf 16443662547))) (node (node (lf 100615582834835) (lf 123158389325864) (lf 100615582834835) (lf 100615582834835)) (node (lf 1564861) (lf 819741997224230942) (lf 1564861) (lf 1564861)) (node (lf 48934106603593) (lf 963882477960216652) (lf 48934106603593) (lf 48934106603593)) (node (lf 8389533761) (lf 1099008059235991584) (lf 8389533761) (lf 8389533761))) (node (node (lf 999903581552459918) (lf 105564055928896) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 46734412161093) (lf 1135006070465789992) (lf 46734412161093) (lf 46734412161093)) (node (lf 16980353181) (lf 129752774836256) (lf 16980353181) (lf 16980353181)) (node (lf 3391789) (lf 1108013064030961720) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1106053) (lf 3473719) (lf 9076861042636729712710) (lf 1106053)) (node (lf 99517413499013) (lf 112161125417036) (lf 99517413499013) (lf 99517413499013)) (node (lf 1035937878814244998) (lf 112157702848552) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 6510223393) (lf 1062950677531951160) (lf 6510223393) (lf 6510223393))) (node (node (lf 10268778631) (lf 3408225) (lf 10268778631) (lf 10268778631)) (node (lf 11745452199) (lf 123155503644712) (lf 11745452199) (lf 11745452199)) (node (lf 130306155323589) (lf 918829989012013102) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638249700) (lf 7674584201973245181964) (lf 15638249700) (lf 15638249700))) (node (node (lf 3422740499) (lf 900827138327379996) (lf 3422740499) (lf 3422740499)) (node (lf 101717107957927) (lf 7084324429206577840156) (lf 101717107957927) (lf 101717107957927)) (node (lf 119311307530389) (lf 900825483825446976) (lf 119311307530389) (lf 119311307530389)) (node (lf 1135041811574325428) (lf 7231862349700968775702) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 101715094462613) (lf 1135001675037114412) (lf 101715094462613) (lf 101715094462613)) (node (lf 8389107741) (lf 8264952079822667284510) (lf 8389107741) (lf 8389107741)) (node (lf 8265118743802991411352) (lf 738675560167014408) (lf 8265118743802991411352) (lf 8265118743802991411352)) (node (lf 3227913) (lf 1044942876695887908) (lf 3227913) (lf 3227913)))) (node (node (node (lf 872488965) (lf 3260741) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 123151745400899) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 119310502125765) (lf 8264952087519248678956) (lf 119310502125765) (lf 119310502125765)) (node (lf 1892581) (lf 127557308735568) (lf 1892581) (lf 1892581))) (node (node (lf 1155085) (lf 3449251) (lf 1155085) (lf 1155085)) (node (lf 3691421747) (lf 98966247964724) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 8265006135112823734324) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129722466349) (lf 9076861010750892507148) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 99516071190675) (lf 107212987236382) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 7379517370382741323804) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 8265096213702441074752) (lf 48934106488855) (lf 48934106488855)) (node (lf 974905) (lf 828752495148040224) (lf 974905) (lf 974905))) (node (node (lf 253979) (lf 954862082686738484) (lf 253979) (lf 253979)) (node (lf 4228309039) (lf 900806794409476126) (lf 4228309039) (lf 4228309039)) (node (lf 1810587) (lf 85221680873486) (lf 1810587) (lf 1810587)) (node (lf 3277077) (lf 9002947946860493013028) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3457357) (lf 13221666949) (lf 13221666949)) (node (lf 11611234443) (lf 123152819290179) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 8265060173910305767468) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852630117) (lf 1044913188002447368) (lf 7852630117) (lf 7852630117))) (node (node (lf 13758603405) (lf 107212988153886) (lf 13758603405) (lf 13758603405)) (node (lf 93091568025198314593337364) (lf 109961364242504) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 62128917192777) (lf 98963563331636) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040943791) (lf 1044936278149627918) (lf 16040943791) (lf 16040943791))) (node (node (lf 7822230220957683957892) (lf 1008895937332641822) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101717040857240) (lf 918820093407363100) (lf 101717040857240) (lf 101717040857240)) (node (lf 118211661586583) (lf 954873079682203720) (lf 118211661586583) (lf 118211661586583)) (node (lf 1139544861982818492) (lf 936856480001851424) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8117414155484147122316) (lf 900825483422752832) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953575609) (lf 1134993975838375966) (lf 12953575609) (lf 12953575609)) (node (lf 8389369933) (lf 1062934734277804054) (lf 8389369933) (lf 8389369933)) (node (lf 3244321) (lf 8707745999584586399782) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11208302727) (lf 3539285) (lf 11208302727) (lf 11208302727)) (node (lf 12684992677) (lf 85772108431388) (lf 12684992677) (lf 12684992677)) (node (lf 44535388921869) (lf 810743597954924590) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449927751) (lf 1044942874816839688) (lf 7449927751) (lf 7449927751))) (node (node (lf 10671480967) (lf 117657945423939) (lf 10671480967) (lf 10671480967)) (node (lf 9002857885867424759972) (lf 1135024764043100246) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 7527172402059630149686) (lf 1744981) (lf 1744981)) (node (lf 1108019665060905138) (lf 7674584206371291693076) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 118208171548823) (lf 138551552344104) (lf 118208171548823) (lf 118208171548823)) (node (lf 1564851) (lf 86866653413406) (lf 1564851) (lf 1564851)) (node (lf 53332287332425) (lf 1135019264605814860) (lf 53332287332425) (lf 53332287332425)) (node (lf 794689) (lf 7674593222366639472676) (lf 794689) (lf 794689))) (node (node (lf 53330676293661) (lf 1135012670153392192) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111747322053) (lf 100063074762792) (lf 117111747322053) (lf 117111747322053)) (node (lf 6376054863) (lf 747687706351681572) (lf 6376054863) (lf 6376054863)) (node (lf 3522861) (lf 1044943978355015748) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1099005866386817104) (lf 1597573)) (node (lf 1026919682161262724) (lf 963882476215304259) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535120453701) (lf 116555749425192) (lf 44535120453701) (lf 44535120453701)) (node (lf 1013431976714764496) (lf 972885279906660420) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13490135177) (lf 3285391) (lf 13490135177) (lf 13490135177)) (node (lf 16040452263) (lf 1008900884732313644) (lf 16040452263) (lf 16040452263)) (node (lf 130305886822541) (lf 9298113871936450363438) (lf 130305886822541) (lf 130305886822541)) (node (lf 15638233288) (lf 8781388846397831544844) (lf 15638233288) (lf 15638233288))) (node (node (lf 12013707411) (lf 85767142006812) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091735) (lf 9297933718055750565916) (lf 105015777091735) (lf 105015777091735)) (node (lf 119311307415701) (lf 900825486107148352) (lf 119311307415701) (lf 119311307415701)) (node (lf 13798700558169410289718) (lf 1044925283570057238) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 119309428007063) (lf 864786790463569966) (lf 119309428007063) (lf 119309428007063)) (node (lf 16980123837) (lf 8264961087021922041886) (lf 16980123837) (lf 16980123837)) (node (lf 1008925627771322520) (lf 127553751810056) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 3178765) (lf 9076680879959936892964) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 138546787237955) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 8264961094718503436332) (lf 128107132035271) (lf 128107132035271)) (node (lf 1876131) (lf 1062968269717995608) (lf 1876131) (lf 1876131))) (node (node (lf 42333143932933) (lf 3375485) (lf 42333143932933) (lf 42333143932933)) (node (lf 12282388627) (lf 100065759592502) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644900102929432590) (lf 900818886755680308) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104127590605) (lf 738668406630514702) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 86321931657349) (lf 864777994370547742) (lf 86321931657349) (lf 86321931657349)) (node (lf 3825655861) (lf 864776895597117468) (lf 3825655861) (lf 3825655861)) (node (lf 103366625961301253300994070) (lf 963875880890449984) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7852466233) (lf 972867685371379744) (lf 7852466233) (lf 7852466233))) (node (node (lf 1269899) (lf 98966986162228) (lf 1269899) (lf 1269899)) (node (lf 12953575599) (lf 9298077834343338311710) (lf 12953575599) (lf 12953575599)) (node (lf 1728715) (lf 936833944174329870) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 9076770951952484466724) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1006706695) (lf 3408207) (lf 1006706695) (lf 1006706695)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7969930299079227113608) (lf 94565516820524) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906709733) (lf 828737101985218568) (lf 15906709733) (lf 15906709733))) (node (node (lf 7527046286980775231620) (lf 98966247596084) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 101716973740181) (lf 1135019266484961356) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 963869283820683316) (lf 14027432137) (lf 14027432137)) (node (lf 62129856946257) (lf 1044949472289357838) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 47832446984211) (lf 86868935335966) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007677) (lf 1134992876326469660) (lf 1007677) (lf 1007677)) (node (lf 9076798002144061571270) (lf 1008916275210747976) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16510730430) (lf 936857579513495584) (lf 16510730430) (lf 16510730430))) (node (node (lf 34636831121423) (lf 105558351306816) (lf 34636831121423) (lf 34636831121423)) (node (lf 581699) (lf 94565516541992) (lf 581699) (lf 581699)) (node (lf 15101305037) (lf 91269867290656) (lf 15101305037) (lf 15101305037)) (node (lf 3162407) (lf 9076861025044543668262) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13355835527) (lf 3473751) (lf 13355835527) (lf 13355835527)) (node (lf 15906349229) (lf 810734804546256926) (lf 15906349229) (lf 15906349229)) (node (lf 51132727140365) (lf 819750797209681966) (lf 51132727140365) (lf 51132727140365)) (node (lf 6912794663) (lf 1062977064535949320) (lf 6912794663) (lf 6912794663))) (node (node (lf 9597722761) (lf 10201464899) (lf 9597722761) (lf 9597722761)) (node (lf 9002857885867424645268) (lf 711654505716105244) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327135158293) (lf 9298059833138968330294) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852433461) (lf 1044936278552281108) (lf 7852433461) (lf 7852433461))) (node (node (lf 100615985488019) (lf 900827139401121836) (lf 100615985488019) (lf 100615985488019)) (node (lf 1466523) (lf 7527046288075924013086) (lf 1466523) (lf 1466523)) (node (lf 12691792317210438565960) (lf 138546787516494) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3219847) (lf 7231952429390097743908) (lf 3219847) (lf 3219847))) (node (node (lf 1297089473536073756) (lf 918844288233209928) (lf 1297089473536073756) (lf 1297089473536073756)) (node (lf 7822338331541218279556) (lf 954868679756480552) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 127554355683364) (lf 1843423) (lf 1843423)) (node (lf 3457327) (lf 1044953873959813188) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1108013066178445400) (lf 1597575)) (node (lf 56628003282983) (lf 112157702848579) (lf 56628003282983) (lf 56628003282983)) (node (lf 44535120453641) (lf 123152819290152) (lf 44535120453641) (lf 44535120453641)) (node (lf 123709823844560) (lf 1098986069473263684) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 131403384971407) (lf 95667712802862) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132620) (lf 1008901981559586862) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906726059) (lf 1044942875085275148) (lf 15906726059) (lf 15906726059))) (node (node (lf 1220629) (lf 1008892084880957468) (lf 1220629) (lf 1220629)) (node (lf 135802102669463) (lf 8264925057125391384604) (lf 135802102669463) (lf 135802102669463)) (node (lf 9003002018649834406084) (lf 7896125303430559924288) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16577781943) (lf 1044942875756363798) (lf 16577781943) (lf 16577781943))) (node (node (lf 119309428007049) (lf 107214061289518) (lf 119309428007049) (lf 119309428007049)) (node (lf 12684992669) (lf 864777995108745246) (lf 12684992669) (lf 12684992669)) (node (lf 761883) (lf 76974068596748) (lf 761883) (lf 761883)) (node (lf 3326221) (lf 8707755005684329529380) (lf 3326221) (lf 3326221)))) (node (node (node (lf 9463472261) (lf 3342663) (lf 9463472261) (lf 9463472261)) (node (lf 1333096278779019300) (lf 116555749425219) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 128106595147913) (lf 7527136367765052981292) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892515) (lf 134155989114996) (lf 1892515) (lf 1892515))) (node (node (lf 9887797121270128132100) (lf 3473789) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 29140480991253) (lf 954868684320047168) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 900818889037381684) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930598572) (lf 7231862345302922264590) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 117108257235077) (lf 900827138461597726) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362543157) (lf 864776897878818844) (lf 4362543157) (lf 4362543157)) (node (lf 103367511432038389123694614) (lf 1135012667536048192) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2072701) (lf 1107975676205760544) (lf 2072701) (lf 2072701))) (node (node (lf 85837127663781805736280084) (lf 864791188510081078) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12819292319) (lf 1134993975838097438) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 882786899080019988) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 1108013062688784420) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1543626759) (lf 3539279) (lf 1543626759) (lf 1543626759)) (node (lf 11068316684945203691532) (lf 711654513232298012) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8560262142083443753096) (lf 9298113870836938735660) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443613413) (lf 8707601867903835865096) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536651) (lf 107215269855296) (lf 43433863536651) (lf 43433863536651)) (node (lf 134702322573461) (lf 10201464910) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 7379562420672666271798) (lf 5839167571) (lf 5839167571)) (node (lf 1990771) (lf 1099005861957632014) (lf 1990771) (lf 1990771))) (node (node (lf 10256777031044682629126) (lf 105564055535656) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 417835) (lf 9298122869240100470812) (lf 417835) (lf 417835)) (node (lf 9076798002144061472918) (lf 112157702864972) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1024113) (lf 127557845057568) (lf 1024113) (lf 1024113))) (node (node (lf 86441664369572064459407374) (lf 1008911876090232867) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1630403) (lf 1008901980485435432) (lf 1630403) (lf 1630403)) (node (lf 16980353237) (lf 108859906113568) (lf 16980353237) (lf 16980353237)) (node (lf 3326247) (lf 8707836081472738623544) (lf 3326247) (lf 3326247)))) (node (node (node (lf 7305658333200028598407) (lf 3359067) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 86871619780638) (lf 25841409253391) (lf 25841409253391)) (node (lf 100344237589254090412032012) (lf 8265006131814288850990) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638257831) (lf 1044913188270882828) (lf 15638257831) (lf 15638257831))) (node (node (lf 1155209) (lf 711654507528044572) (lf 1155209) (lf 1155209)) (node (lf 65424767508519) (lf 8264852999531353325596) (lf 65424767508519) (lf 65424767508519)) (node (lf 64327135043605) (lf 1008906378532208694) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664461525) (lf 1044943975133790228) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118209782210711) (lf 954857684640227372) (lf 118209782210711) (lf 118209782210711)) (node (lf 4362575925) (lf 7084333437505344225310) (lf 4362575925) (lf 4362575925)) (node (lf 123709622509769) (lf 1135023662652325972) (lf 123709622509769) (lf 123709622509769)) (node (lf 3326211) (lf 1044936279626022948) (lf 3326211) (lf 3326211))) (node (node (lf 1368227) (lf 109964249645128) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 1135012667535654952) (lf 1630279) (lf 1630279)) (node (lf 1826975) (lf 882796796832153638) (lf 1826975) (lf 1826975)) (node (lf 3391797) (lf 9003074065242245660740) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 9002983994349209714758) (lf 155653)) (node (lf 88253503491431971867082756) (lf 109964249923656) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 118210990497927) (lf 109958679560232) (lf 118210990497927) (lf 118210990497927)) (node (lf 6510288977) (lf 972878684984377400) (lf 6510288977) (lf 6510288977))) (node (node (lf 9740205152082650513412) (lf 3539291) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11142328842320922066958) (lf 1134993977717522462) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 130306155323595) (lf 9298059828740921819182) (lf 130306155323595) (lf 130306155323595)) (node (lf 16577781927) (lf 6789140486433576091660) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 864776894858919964) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 918820090991149084) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762974726246480931749908) (lf 9298167919530025418806) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 1135041812513849524) (lf 738672804677025814) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 7896026205551489900678) (lf 94568939651116) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8389107765) (lf 7379508364282998194206) (lf 8389107765) (lf 8389107765)) (node (lf 119311307448473) (lf 129752774959212) (lf 119311307448473) (lf 119311307448473)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3178821) (lf 1108019664321953908) (lf 1597587)) (node (lf 100617059360903) (lf 116553870327875) (lf 100617059360903) (lf 100617059360903)) (node (lf 48933703852041) (lf 783720900679024684) (lf 48933703852041) (lf 48933703852041)) (node (lf 843843) (lf 1071965573368102982) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 3375481) (lf 11476787339) (lf 11476787339)) (node (lf 1581229) (lf 900818891721736244) (lf 1581229) (lf 1581229)) (node (lf 52232238784527) (lf 7379562419573154644020) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941613) (lf 8707836057283482812428) (lf 1941613) (lf 1941613))) (node (node (lf 10182981059645083369476) (lf 1134996726765027356) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 9076653869361651925142) (lf 810733700068573212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834291348) (lf 105560633098304) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986913369) (lf 1062977065475473430) (lf 7986913369) (lf 7986913369))) (node (node (lf 972878684850651272) (lf 918833290969448500) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4362592311) (lf 9298023791147809767454) (lf 4362592311) (lf 4362592311)) (node (lf 1827037) (lf 1062934733606715404) (lf 1827037) (lf 1827037)) (node (lf 3326223) (lf 1044949473765752868) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074117765) (lf 3375437) (lf 11074117765) (lf 11074117765)) (node (lf 3154468875) (lf 117655261069379) (lf 3154468875) (lf 3154468875)) (node (lf 119310502109321) (lf 8265042159511796252716) (lf 119310502109321) (lf 119310502109321)) (node (lf 1990819) (lf 1108015261108060268) (lf 1990819) (lf 1990819))) (node (node (lf 11610988677) (lf 107212853936156) (lf 11610988677) (lf 11610988677)) (node (lf 64324987297813) (lf 109961363963976) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750395977) (lf 9298077846437966217268) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856700463) (lf 8781388847497343172622) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 6641530511650192507012) (lf 107212987547678) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106115288719513) (lf 9298059818845317169180) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311441649815) (lf 1008916274136858696) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104597409980) (lf 882806686598234144) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 990878240020267148) (lf 1135007169977540662) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1581121) (lf 9298122870339612098590) (lf 1581121) (lf 1581121)) (node (lf 6241820749) (lf 828747553654112278) (lf 6241820749) (lf 6241820749)) (node (lf 3490079) (lf 9002839861568947552294) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4765048839) (lf 3391829) (lf 4765048839) (lf 4765048839)) (node (lf 11611234445) (lf 918820096091717660) (lf 11611234445) (lf 11611234445)) (node (lf 1053954476615417994) (lf 9298167914032467279916) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15369543845) (lf 1044936277746974728) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961593105864873598982) (lf 10201186371) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 134702591025301) (lf 1135023664531472468) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 8265006136212335362102) (lf 16309215443) (lf 16309215443)) (node (lf 16443662515) (lf 6125057704176870785044) (lf 16443662515) (lf 16443662515))) (node (node (lf 118207768879251) (lf 10939662376) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548467) (lf 864777994169024542) (lf 1548467) (lf 1548467)) (node (lf 5973401685) (lf 9298122895628379537484) (lf 5973401685) (lf 5973401685)) (node (lf 8389402689) (lf 1108015258624950304) (lf 8389402689) (lf 8389402689))) (node (node (lf 35736342749213) (lf 105560633008192) (lf 35736342749213) (lf 35736342749213)) (node (lf 97926090784102505085681668) (lf 864791188308672552) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6510338135) (lf 129750627352608) (lf 6510338135) (lf 6510338135)) (node (lf 3440941) (lf 9003074058645175894072) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1044953874765119568) (lf 1138821)) (node (lf 810742502000967812) (lf 112155421147203) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8486466154191170060422) (lf 1135019264605519912) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106389051217826615441096736) (lf 1071957876786708536) (lf 106389051217826615441096736) (lf 106389051217826615441096736))) (node (node (lf 13490004103) (lf 3514795) (lf 13490004103) (lf 13490004103)) (node (lf 11745452175) (lf 10201464872) (lf 11745452175) (lf 11745452175)) (node (lf 114912724033677) (lf 9298077843139431333934) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108541542600) (lf 7969732107153134878732) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5570224147) (lf 918820090991370268) (lf 5570224147) (lf 5570224147)) (node (lf 101717107957911) (lf 7527046286976412385308) (lf 101717107957911) (lf 101717107957911)) (node (lf 134705007239381) (lf 7822320312737077985344) (lf 134705007239381) (lf 134705007239381)) (node (lf 2023543) (lf 7305649325995941199894) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 1135001672419401772) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559221) (lf 810734801861902366) (lf 12953559221) (lf 12953559221)) (node (lf 1008925627905638552) (lf 747682759421771784) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 3260681) (lf 8707745998485074772004) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3293509) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 123158389325902) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 128106595147973) (lf 810742498443296812) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925349) (lf 1062963871671484496) (lf 1925349) (lf 1925349))) (node (node (lf 24740957888523) (lf 3473785) (lf 24740957888523) (lf 24740957888523)) (node (lf 12282405043) (lf 1135006072345428020) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 864790092018352180) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68726792233005) (lf 6051198666989325418510) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 117108257235091) (lf 774708756708950046) (lf 117108257235091) (lf 117108257235091)) (node (lf 1515577) (lf 819740901605031964) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 954868681635692608) (lf 65426915254295) (lf 65426915254295)) (node (lf 7986683961) (lf 882795691481792544) (lf 7986683961) (lf 7986683961))) (node (node (lf 1286299) (lf 963869282075697204) (lf 1286299) (lf 1286299)) (node (lf 4228309023) (lf 9298059819944828796958) (lf 4228309023) (lf 4228309023)) (node (lf 1827027) (lf 828747553117241358) (lf 1827027) (lf 1827027)) (node (lf 3162391) (lf 9076734923155465437220) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 15772000427) (lf 123158389456992) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 918828889500385324) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 1044917586049024008) (lf 7315693637) (lf 7315693637))) (node (node (lf 13758734477) (lf 10201096232) (lf 13758734477) (lf 13758734477)) (node (lf 93091568007182266614972436) (lf 1135017067461705800) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12396644407632502292552) (lf 8265096207105371308084) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 16040911023) (lf 7969876223440722624526) (lf 16040911023) (lf 16040911023))) (node (node (lf 1237015) (lf 1008893184392585246) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 9298077833243826683932) (lf 105565532897432) (lf 105565532897432)) (node (lf 135804116164759) (lf 9298113886230101524552) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577847519) (lf 972885277557686304) (lf 16577847519) (lf 16577847519))) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 864785690750451752) (lf 12953559225) (lf 12953559225)) (node (lf 6241755165) (lf 1071941933532561430) (lf 6241755165) (lf 6241755165)) (node (lf 3277089) (lf 1044953871946547238) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13355786375) (lf 3359063) (lf 13355786375) (lf 13355786375)) (node (lf 11611185293) (lf 1134992878205894684) (lf 11611185293) (lf 11611185293)) (node (lf 51132727140421) (lf 9297969756748374245422) (lf 51132727140421) (lf 51132727140421)) (node (lf 7449927719) (lf 1044943974328483848) (lf 7449927719) (lf 7449927719))) (node (node (lf 11745222791) (lf 123156242301024) (lf 11745222791) (lf 11745222791)) (node (lf 9002857885867424759956) (lf 123155503775840) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 900819986267308086) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007157) (lf 7969732111551181389844) (lf 2007157) (lf 2007157))) (node (node (lf 100615582834823) (lf 864785697394393132) (lf 100615582834823) (lf 100615582834823)) (node (lf 1564843) (lf 1008893184392364062) (lf 1564843) (lf 1564843)) (node (lf 6510288981) (lf 116555749425230) (lf 6510288981) (lf 6510288981)) (node (lf 7584096321) (lf 7969741127546529169444) (lf 7584096321) (lf 7584096321))) (node (node (lf 1297071879269629980) (lf 1135012667535679552) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 117111478853765) (lf 900825483422728232) (lf 117111478853765) (lf 117111478853765)) (node (lf 6376054815) (lf 828752501791981604) (lf 6376054815) (lf 6376054815)) (node (lf 3359023) (lf 9002902928456405270596) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1138823) (lf 3440955) (lf 9076861048134287851600) (lf 1138823)) (node (lf 8412526040113556504708) (lf 1008918473160097859) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964805) (lf 1135023662652096552) (lf 48933166964805) (lf 48933166964805)) (node (lf 123709958095064) (lf 127556503429188) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 900803497552822404) (lf 3309935) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040583343) (lf 94568201453612) (lf 16040583343) (lf 16040583343)) (node (lf 8707854109071898132676) (lf 8265105211006091182126) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7449976939) (lf 9076536751577721241612) (lf 7449976939) (lf 7449976939))) (node (node (lf 12013723795) (lf 107212853329948) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 7379481341585722294300) (lf 135802505339063) (lf 135802505339063)) (node (lf 134704738771093) (lf 9298059838636526469184) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577880279) (lf 8707601875600417259542) (lf 16577880279) (lf 16577880279))) (node (node (lf 101715094446217) (lf 900815593925050414) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685058221) (lf 819742001116659742) (lf 12685058221) (lf 12685058221)) (node (lf 778333) (lf 1062934733338279944) (lf 778333) (lf 778333)) (node (lf 3195149) (lf 7674737337554715590692) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 22542605918217) (lf 963886874261880899) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 819749697698054188) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925351) (lf 1108004263844298840) (lf 1925351) (lf 1925351))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 16308920467) (lf 900825488791502912) (lf 16308920467) (lf 16308920467)) (node (lf 100949364644899552838074382) (lf 7822320306140008218676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104127590573) (lf 127552878542862) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 99516339658901) (lf 878307491057238046) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543159) (lf 7822284264148849655836) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151126) (lf 9298122889031309770816) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 729145) (lf 127554354970656) (lf 729145) (lf 729145))) (node (node (lf 1286173) (lf 98963563241524) (lf 1286173) (lf 1286173)) (node (lf 12953575583) (lf 963857187447881758) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 127553751859214) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 1062977066414997540) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1543577607) (lf 3440975) (lf 1543577607) (lf 1543577607)) (node (lf 1417261) (lf 138549404860528) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 1135001672419491884) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443580645) (lf 127552475889672) (lf 16443580645) (lf 16443580645))) (node (node (lf 1171471) (lf 100065759223862) (lf 1171471) (lf 1171471)) (node (lf 134702591025331) (lf 116558433779790) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206733) (lf 1008905280094470196) (lf 15101206733) (lf 15101206733)) (node (lf 7584211025) (lf 8781587005880947834894) (lf 7584211025) (lf 7584211025))) (node (node (lf 30238650327047) (lf 107212987826206) (lf 30238650327047) (lf 30238650327047)) (node (lf 516147) (lf 954848890426392604) (lf 516147) (lf 516147)) (node (lf 8191327264458147414166) (lf 9298167929425630068808) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16510599358) (lf 127556636950560) (lf 16510599358) (lf 16510599358))) (node (node (lf 34636696838159) (lf 107215269249088) (lf 34636696838159) (lf 34636696838159)) (node (lf 614467) (lf 1135001672419213352) (lf 614467) (lf 614467)) (node (lf 16980386013) (lf 101165472088096) (lf 16980386013) (lf 16980386013)) (node (lf 3211559) (lf 9002902921859335503928) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11208417415) (lf 3490135) (lf 11208417415) (lf 11208417415)) (node (lf 15906218125) (lf 819742003801014302) (lf 15906218125) (lf 15906218125)) (node (lf 59928820162573) (lf 7379562416274619760686) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040927463) (lf 1099005861554978824) (lf 16040927463) (lf 16040927463))) (node (node (lf 1171597) (lf 13087473776) (lf 1171597) (lf 1171597)) (node (lf 1499191) (lf 7084261378811794538524) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 8265060179407863906358) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329169461) (lf 9002839851673342902292) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532435) (lf 918828892922937388) (lf 118208171532435) (lf 118208171532435)) (node (lf 1400987) (lf 8264916051025648255006) (lf 1400987) (lf 1400987)) (node (lf 123709622509781) (lf 963886876006727764) (lf 123709622509781) (lf 123709622509781)) (node (lf 3227907) (lf 7305739405685070168100) (lf 3227907) (lf 3227907))) (node (node (lf 303139) (lf 109956397858851) (lf 303139) (lf 303139)) (node (lf 8412634141899923931268) (lf 963875879145439272) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101321375) (lf 1062939682415673380) (lf 15101321375) (lf 15101321375)) (node (lf 3506479) (lf 8707836088069808390212) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 1204363) (lf 3350935) (lf 9003074076237361938520) (lf 1204363)) (node (lf 88858040197222780681601030) (lf 112163273179212) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1135030259721961512) (lf 48933166964745) (lf 48933166964745)) (node (lf 843877) (lf 1107993268728021060) (lf 843877) (lf 843877))) (node (node (lf 5033287691) (lf 3482023) (lf 5033287691) (lf 5033287691)) (node (lf 131403384938639) (lf 1008901984243941422) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 9298167915131978907694) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943819) (lf 1044943974596919308) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509587) (lf 1008913529384468508) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418967) (lf 783712104586002460) (lf 135801968418967) (lf 135801968418967)) (node (lf 8117540287063797563540) (lf 8265060184905422045248) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577650871) (lf 7674737329858134196246) (lf 16577650871) (lf 16577650871))) (node (node (lf 828746454143238280) (lf 1008901980485607470) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 16980091053) (lf 7822284265248361283614) (lf 16980091053) (lf 16980091053)) (node (lf 680011) (lf 738675560435449868) (lf 680011) (lf 680011)) (node (lf 3162383) (lf 8781541981979301953572) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000343173) (lf 3375433) (lf 10000343173) (lf 10000343173)) (node (lf 10920724715757726105608) (lf 116561319690324) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 119311039013061) (lf 7896071249239915102252) (lf 119311039013061) (lf 119311039013061)) (node (lf 1990891) (lf 135255500742774) (lf 1990891) (lf 1990891))) (node (node (lf 9887797121271134789636) (lf 3506557) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 963875883574804544) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434573) (lf 9298059832039456702516) (lf 62127843434573) (lf 62127843434573)) (node (lf 1067481769849749676) (lf 7305649321597894688782) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 117110136316053) (lf 918821190502998046) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639465) (lf 9298023790048298139676) (lf 3825639465) (lf 3825639465)) (node (lf 135804250415315) (lf 918844280381472840) (lf 135804250415315) (lf 135804250415315)) (node (lf 8389566573) (lf 828753594659684384) (lf 8389566573) (lf 8389566573))) (node (node (lf 85837127663781805736280076) (lf 954863182198366262) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564855) (lf 8265096195010743402526) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 127553751908372) (lf 6510321749) (lf 6510321749)) (node (lf 3359007) (lf 9076861023945032040484) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2617368583) (lf 3178833) (lf 2617368583) (lf 2617368583)) (node (lf 11068532865973856059428) (lf 85772107841564) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1663051) (lf 8265105209906579554348) (lf 1663051) (lf 1663051)) (node (lf 15906676933) (lf 7674593206973476683784) (lf 15906676933) (lf 15906676933))) (node (node (lf 43433863667727) (lf 109962102767688) (lf 43433863667727) (lf 43433863667727)) (node (lf 103916265447589) (lf 138548666662990) (lf 103916265447589) (lf 103916265447589)) (node (lf 5704933395) (lf 7527136373262611120182) (lf 5704933395) (lf 5704933395)) (node (lf 7986913395) (lf 9076861011850404134926) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044238822162438) (lf 112163272884264) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1007667) (lf 1008892085954936860) (lf 1007667) (lf 1007667)) (node (lf 9076798001593970114710) (lf 1135019264605536332) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024097) (lf 1098997064119549984) (lf 1024097) (lf 1024097))) (node (node (lf 855771350710796430) (lf 1008911880586788928) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1663171) (lf 864790088797028392) (lf 1663171) (lf 1663171)) (node (lf 14832803997) (lf 114359611818016) (lf 14832803997) (lf 14832803997)) (node (lf 3375401) (lf 1062977067757174840) (lf 3375401) (lf 3375401)))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 34637770711055) (lf 954849992622374942) (lf 34637770711055) (lf 34637770711055)) (node (lf 100344827885064449117683724) (lf 864786793483468846) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16577847527) (lf 9002650696090946486284) (lf 16577847527) (lf 16577847527))) (node (node (lf 14026907785) (lf 878288799225069596) (lf 14026907785) (lf 14026907785)) (node (lf 65424633159703) (lf 711654510547943452) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632900) (lf 100063074959414) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461493) (lf 1044949472692011028) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 6715326495144419672198) (lf 963864884029186092) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4362575917) (lf 7379481342685233922078) (lf 4362575917) (lf 4362575917)) (node (lf 123709622509721) (lf 1008923971792142422) (lf 123709622509721) (lf 123709622509721)) (node (lf 3350935) (lf 8707691955289546227748) (lf 3350935) (lf 3350935))) (node (node (lf 1400995) (lf 954873077803057219) (lf 1400995) (lf 1400995)) (node (lf 47834058006599) (lf 109956397858856) (lf 47834058006599) (lf 47834058006599)) (node (lf 1843297) (lf 127554490163238) (lf 1843297) (lf 1843297)) (node (lf 3424565) (lf 9076861041537218084932) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 155659) (lf 3408183) (lf 1062977068696698950) (lf 155659)) (node (lf 88255274378863047984037892) (lf 1135017065582231619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575462789314) (lf 1135017065582231592) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 53332287299617) (lf 127555698122808) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1188989886728839174) (lf 3318163) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 11142328850567594852366) (lf 94568200896552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 114912724082829) (lf 918829986730311726) (lf 114912724082829) (lf 114912724082829)) (node (lf 15503777959) (lf 7231862344203410636812) (lf 15503777959) (lf 15503777959))) (node (node (lf 1543675923) (lf 878307490923020316) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407757334) (lf 1008892084880736284) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400518164) (lf 1135007169977909302) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1103514964915290292) (lf 6125057705276382412822) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 7896026205551422750854) (lf 94565516730412) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 4094009373) (lf 810734799580200990) (lf 4094009373) (lf 4094009373)) (node (lf 123709622395033) (lf 698136016694919176) (lf 123709622395033) (lf 123709622395033)) (node (lf 3178761) (lf 7674728330355460833316) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7158066364012550996100) (lf 3195205) (lf 9076870070726705397868) (lf 7158066364012550996100)) (node (lf 127005875364007) (lf 117653516173347) (lf 127005875364007) (lf 127005875364007)) (node (lf 12101460473106039095364) (lf 9297942734051098345516) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 843811) (lf 1098987168514752539) (lf 843811) (lf 843811))) (node (node (lf 13624270987) (lf 3408249) (lf 13624270987) (lf 13624270987)) (node (lf 12886327468) (lf 963869286505037876) (lf 12886327468) (lf 12886327468)) (node (lf 61028331806735) (lf 7527136372163099492404) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930637) (lf 1062977064804384780) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10182981059645553156100) (lf 1134992876326379548) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 9076626847213796245654) (lf 810733702350274588) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1761367) (lf 1135012667535769664) (lf 1761367) (lf 1761367)) (node (lf 7986913337) (lf 9076861016248450646038) (lf 7986913337) (lf 7986913337))) (node (node (lf 1269787) (lf 98966985883700) (lf 1269787) (lf 1269787)) (node (lf 4362592303) (lf 900806792127774750) (lf 4362592303) (lf 4362592303)) (node (lf 1810643) (lf 698139315632504846) (lf 1810643) (lf 1810643)) (node (lf 3424531) (lf 8707800041680603316260) (lf 3424531) (lf 3424531)))) (node (node (node (lf 13221601413) (lf 3391821) (lf 13221601413) (lf 13221601413)) (node (lf 7181033515) (lf 1135024762163740739) (lf 7181033515) (lf 7181033515)) (node (lf 128106595131529) (lf 900814490990870572) (lf 128106595131529) (lf 128106595131529)) (node (lf 8929278100447367282850) (lf 1108015258960576620) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13758472325) (lf 89620802109470) (lf 13758472325) (lf 13758472325)) (node (lf 93089501971846011145191444) (lf 954873082366558280) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 62127843418185) (lf 963869282075787316) (lf 62127843418185) (lf 62127843418185)) (node (lf 61030076637231) (lf 9002749776382260445198) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 7822122132367603810436) (lf 954849988058832926) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115288703129) (lf 918820091125661724) (lf 106115288703129) (lf 106115288703129)) (node (lf 135804250415255) (lf 109958679609416) (lf 135804250415255) (lf 135804250415255)) (node (lf 139104597278908) (lf 127555697311776) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 990895282651873428) (lf 900825483422728227) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4362543137) (lf 1008893185466564638) (lf 4362543137) (lf 4362543137)) (node (lf 8389369941) (lf 891797948437413910) (lf 8389369941) (lf 8389369941)) (node (lf 3522847) (lf 9076626837863919976486) (lf 3522847) (lf 3522847)))) (node (node (node (lf 9597689991) (lf 3424597) (lf 9597689991) (lf 9597689991)) (node (lf 15906218155) (lf 85772108152860) (lf 15906218155) (lf 15906218155)) (node (lf 1679437) (lf 1135001672419770412) (lf 1679437) (lf 1679437)) (node (lf 9003074085041038983332) (lf 8707691939896383438856) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10671480971) (lf 116558433779779) (lf 10671480971) (lf 10671480971)) (node (lf 134702322458773) (lf 1008923974476496982) (lf 134702322458773) (lf 134702322458773)) (node (lf 14430134419) (lf 864791191529979958) (lf 14430134419) (lf 14430134419)) (node (lf 16577880275) (lf 7231862348601457147924) (lf 16577880275) (lf 16577880275))) (node (node (lf 87421443301511) (lf 13087146024) (lf 87421443301511) (lf 87421443301511)) (node (lf 1548459) (lf 900806791724859422) (lf 1548459) (lf 1548459)) (node (lf 6510288983) (lf 1008918474234003532) (lf 6510288983) (lf 6510288983)) (node (lf 925793) (lf 7231871364596804927524) (lf 925793) (lf 925793))) (node (node (lf 53328528793629) (lf 107215269527616) (lf 53328528793629) (lf 53328528793629)) (node (lf 97926681079912863791333380) (lf 900819985864507432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6510338127) (lf 130852286480416) (lf 6510338127) (lf 6510338127)) (node (lf 3457325) (lf 9076861034940148318264) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1062977069367787600) (lf 1204357)) (node (lf 1026919682631049378) (lf 112163272900684) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1035945575395639430) (lf 123151745400872) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 123710025179345) (lf 891820483057057819) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 10268778629) (lf 3195235) (lf 10268778629) (lf 10268778629)) (node (lf 12819226791) (lf 138548666662952) (lf 12819226791) (lf 12819226791)) (node (lf 130306155323533) (lf 1008901980485697582) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108541542600) (lf 1044925282898968588) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 82814444134824463330082835) (lf 918841536836894748) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 8264916049926136627228) (lf 135802102669491) (lf 135802102669491)) (node (lf 121510599237781) (lf 7896107289032050409536) (lf 121510599237781) (lf 121510599237781)) (node (lf 7986896983) (lf 7674584207470803320854) (lf 7986896983) (lf 7986896983))) (node (node (lf 101715094462601) (lf 1135014320024813612) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559213) (lf 7084369466302363254814) (lf 12953559213) (lf 12953559213)) (node (lf 977398781112287384) (lf 828747552714588168) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3293449) (lf 8781532974780047196196) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3342661) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 7516831811) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 9297969755648862617644) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990885) (lf 127557845606488) (lf 1990885) (lf 1990885))) (node (node (lf 42333143932939) (lf 3187075) (lf 42333143932939) (lf 42333143932939)) (node (lf 12148170899) (lf 864791194214334518) (lf 12148170899) (lf 12148170899)) (node (lf 100949364581849158054887438) (lf 9298023803242437673012) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 139104127639757) (lf 1044916486940033038) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 99516339626131) (lf 774706001822973982) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737953558581) (lf 7379562406379015110684) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426780905495) (lf 9298113881832055013440) (lf 65426780905495) (lf 65426780905495)) (node (lf 958553) (lf 891802890870751264) (lf 958553) (lf 958553))) (node (node (lf 1302683) (lf 1008905279020490804) (lf 1302683) (lf 1302683)) (node (lf 4228243487) (lf 8265060166213724373022) (lf 4228243487) (lf 4228243487)) (node (lf 1827019) (lf 882783600545136654) (lf 1827019) (lf 1827019)) (node (lf 3277079) (lf 1044953871812329508) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3539277) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11745452171) (lf 1135030262339436640) (lf 11745452171) (lf 11745452171)) (node (lf 128107668906121) (lf 9298077842039919706156) (lf 128107668906121) (lf 128107668906121)) (node (lf 7852564549) (lf 738665108095631368) (lf 7852564549) (lf 7852564549))) (node (node (lf 112710479093893) (lf 107213927677996) (lf 112710479093893) (lf 112710479093893)) (node (lf 93091568025196665124454420) (lf 1008918476918358092) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12396716465226540220488) (lf 954862084565925940) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131407344877742) (lf 1044942875219492878) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 30238650327059) (lf 1008913529518686238) (lf 30238650327059) (lf 30238650327059)) (node (lf 105565532881048) (lf 1008892084881047580) (lf 105565532881048) (lf 105565532881048)) (node (lf 135804653068487) (lf 8265105225299742343240) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577847487) (lf 127556502716448) (lf 16577847487) (lf 16577847487))) (node (node (lf 18144022421519) (lf 918839882200670272) (lf 18144022421519) (lf 18144022421519)) (node (lf 106115624304824) (lf 918828887084204072) (lf 106115624304824) (lf 106115624304824)) (node (lf 8389369885) (lf 90170355646496) (lf 8389369885) (lf 8389369885)) (node (lf 3195173) (lf 1062977066549215270) (lf 3195173) (lf 3195173)))) (node (node (node (lf 10134610055) (lf 3408215) (lf 10134610055) (lf 10134610055)) (node (lf 15906218149) (lf 774706007527227422) (lf 15906218149) (lf 15906218149)) (node (lf 59928820162629) (lf 7379517380278345973806) (lf 59928820162629) (lf 59928820162629)) (node (lf 7986798663) (lf 1044949471886704648) (lf 7986798663) (lf 7986798663))) (node (node (lf 11745353871) (lf 123155503644739) (lf 11745353871) (lf 11745353871)) (node (lf 9002839869819446395028) (lf 1135030261601239136) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48933972369429) (lf 8265042165009354391606) (lf 48933972369429) (lf 48933972369429)) (node (lf 8389566549) (lf 1044925283435839508) (lf 8389566549) (lf 8389566549))) (node (node (lf 118207768879239) (lf 864785690951942188) (lf 118207768879239) (lf 118207768879239)) (node (lf 1564827) (lf 86868935114782) (lf 1564827) (lf 1564827)) (node (lf 5973385289) (lf 123152819290190) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 1044926384021225508) (lf 3162371) (lf 3162371))) (node (node (lf 1297089471455674396) (lf 1135014321366990912) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 125908377247941) (lf 918839882200645672) (lf 125908377247941) (lf 125908377247941)) (node (lf 6375989279) (lf 936838892849070116) (lf 6375989279) (lf 6375989279)) (node (lf 3408175) (lf 1044949475913236548) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1062977069904658520) (lf 1204359)) (node (lf 30239724216359) (lf 1008918479804039244) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1008923970718318632) (lf 40136939708425) (lf 40136939708425)) (node (lf 123709958095056) (lf 1062957274601717828) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 1138699) (lf 3375473) (lf 1138699) (lf 1138699)) (node (lf 16040452239) (lf 1135001674298916908) (lf 16040452239) (lf 16040452239)) (node (lf 8117504253868195217548) (lf 963865985285799982) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960235) (lf 1044936278015410188) (lf 16040960235) (lf 16040960235))) (node (node (lf 14161207443) (lf 954848888547205148) (lf 14161207443) (lf 14161207443)) (node (lf 101717107859607) (lf 783712102304301084) (lf 101717107859607) (lf 101717107859607)) (node (lf 134705007206549) (lf 918839882334961728) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577880247) (lf 8781388851895389683734) (lf 16577880247) (lf 16577880247))) (node (node (lf 119307280490633) (lf 900827139535339566) (lf 119307280490633) (lf 119307280490633)) (node (lf 12685058205) (lf 9297978755151535980574) (lf 12685058205) (lf 12685058205)) (node (lf 761939) (lf 1071941932593037320) (lf 761939) (lf 761939)) (node (lf 3244301) (lf 7969885242734605287460) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630683653) (lf 3260743) (lf 4630683653) (lf 4630683653)) (node (lf 31338833174537) (lf 1008922871206674499) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107668906183) (lf 9297978762848117375020) (lf 128107668906183) (lf 128107668906183)) (node (lf 1990887) (lf 129757942603884) (lf 1990887) (lf 1990887))) (node (node (lf 9887652997285959254020) (lf 3416479) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8929043885775664726162) (lf 918839887301017664) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 7896107282434980642868) (lf 1712209) (lf 1712209)) (node (lf 139104127393965) (lf 6125057700878335901710) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 117108525703317) (lf 900809546275553310) (lf 117108525703317) (lf 117108525703317)) (node (lf 3825655849) (lf 7896071240443822080028) (lf 3825655849) (lf 3825655849)) (node (lf 103367511405016791359471638) (lf 1008911877164236864) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1693418338862694456) (lf 1071946878649925664) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 18143888187405) (lf 107214464221236) (lf 18143888187405) (lf 18143888187405)) (node (lf 1581247) (lf 1008893184392675358) (lf 1581247) (lf 1581247)) (node (lf 1663131) (lf 1062934733740933134) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 1071984265669754916) (lf 3473693) (lf 3473693)))) (node (node (node (lf 2617319431) (lf 3457359) (lf 2617319431) (lf 2617319431)) (node (lf 59926403964941) (lf 138546787516483) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262138234951729288) (lf 8265096202707324796972) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241477) (lf 7674584199774221926408) (lf 15638241477) (lf 15638241477))) (node (node (lf 25840603750411) (lf 105564056256576) (lf 25840603750411) (lf 25840603750411)) (node (lf 99517816152213) (lf 117657945423950) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101206729) (lf 9298167918430513791028) (lf 15101206729) (lf 15101206729)) (node (lf 7584194641) (lf 1044953870335934478) (lf 7584194641) (lf 7584194641))) (node (node (lf 47832447049751) (lf 1134996726899245086) (lf 47832447049751) (lf 47832447049751)) (node (lf 516139) (lf 9298113862040845713436) (lf 516139) (lf 516139)) (node (lf 9076798002144061571222) (lf 1135017065582559304) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 15973728446) (lf 127557308121120) (lf 15973728446) (lf 15973728446))) (node (node (lf 86441664369572614550798358) (lf 954868679756505152) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 680003) (lf 864786790262095912) (lf 680003) (lf 680003)) (node (lf 15101304989) (lf 107760394469408) (lf 15101304989) (lf 15101304989)) (node (lf 3227943) (lf 1044949475107930168) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13355901063) (lf 3178841) (lf 13355901063) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 864778000074801182) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 59928551661581) (lf 7822284274044454305838) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577798375) (lf 9076861008551869251592) (lf 16577798375) (lf 16577798375))) (node (node (lf 1171593) (lf 138548666662979) (lf 1171593) (lf 1171593)) (node (lf 31339772796967) (lf 7379409283991684235292) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 918834387058524214) (lf 48933972254741) (lf 48933972254741)) (node (lf 139104664576213) (lf 1044942875622146068) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 855787295240175770) (lf 774706004842872862) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 119311441764553) (lf 1008922872280514644) (lf 119311441764553) (lf 119311441764553)) (node (lf 3260675) (lf 7674674287159932289060) (lf 3260675) (lf 3260675))) (node (node (lf 319523) (lf 109962102161480) (lf 319523) (lf 319523)) (node (lf 8412670170696942895236) (lf 1008911876090232872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1827031) (lf 1071946879522947108) (lf 1827031) (lf 1827031)) (node (lf 3522863) (lf 1062977068562481220) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 1335435) (lf 3375425) (lf 9076861052532334362712) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 1135019267223158860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852101) (lf 138546787516456) (lf 48933703852101) (lf 48933703852101)) (node (lf 942181) (lf 127556637646918) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3539313) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 95667713081390) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898083468) (lf 1135002771931398190) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040943787) (lf 8707754992490189996044) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801122323) (lf 89620667564060) (lf 46732801122323) (lf 46732801122323)) (node (lf 135801968320663) (lf 9297942725255005323292) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002018649834406036) (lf 918839884616663104) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 135805189939383) (lf 1044943975268007958) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 972861642219094152) (lf 1008913530592428078) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 16980091037) (lf 7896071241543333707806) (lf 16980091037) (lf 16980091037)) (node (lf 1007699) (lf 828747552983023628) (lf 1007699) (lf 1007699)) (node (lf 3211535) (lf 9002902910864219226148) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074084997) (lf 3408201) (lf 11074084997) (lf 11074084997)) (node (lf 1333096278779002888) (lf 1135023662652096579) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 128107132035269) (lf 8265006130714777223212) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925315) (lf 1071986464089030764) (lf 1925315) (lf 1925315))) (node (node (lf 10537246859) (lf 3539325) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286629) (lf 1008911879848591424) (lf 33538930286629) (lf 33538930286629)) (node (lf 53331750412361) (lf 7896125296833490157620) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135037413930401964) (lf 7674584203072756809742) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 99516339626117) (lf 918841536971112478) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362543145) (lf 7527172387765978988572) (lf 4362543145) (lf 4362543145)) (node (lf 119311441748119) (lf 7896125307828606435400) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852565098911132447113276) (lf 936839987327189024) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663780156267462668) (lf 1008906378532118582) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819226783) (lf 954849989938020382) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 1062934734143586324) (lf 6510321741) (lf 6510321741)) (node (lf 3408159) (lf 7674674288259443916838) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 11068532857727317475340) (lf 774704908015599644) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302231115) (lf 963864885774172204) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 1044926382142177288) (lf 15906676901) (lf 15906676901))) (node (node (lf 9961448981879698046982) (lf 109964250251336) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 103916265447573) (lf 963886878691082324) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 864791189248278582) (lf 14430150867) (lf 14430150867)) (node (lf 7852679251) (lf 6051207677487115059220) (lf 7852679251) (lf 7852679251))) (node (node (lf 10256777044239291965446) (lf 123156241842216) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1007659) (lf 9298167905236374257692) (lf 1007659) (lf 1007659)) (node (lf 1777753) (lf 954875278705459276) (lf 1777753) (lf 1777753)) (node (lf 1024065) (lf 129757942218784) (lf 1024065) (lf 1024065))) (node (node (lf 999886538786652302) (lf 1008911876090257472) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728707) (lf 954862082686615592) (lf 1728707) (lf 1728707)) (node (lf 16980353229) (lf 118755510911008) (lf 16980353229) (lf 16980353229)) (node (lf 3457321) (lf 1071984267011932216) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1188972292462395396) (lf 3440987) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 61026049777679) (lf 963857191877132318) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 9298023799943902789678) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911047) (lf 6051207673089068548108) (lf 16040911047) (lf 16040911047))) (node (node (lf 1712269) (lf 107212853018652) (lf 1712269) (lf 1712269)) (node (lf 93694038668630720082395158) (lf 9297870667660967264284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 102762089264516544363790356) (lf 954863184077553718) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664330421) (lf 9002947938064399990804) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 7895918115861830975622) (lf 1008900885470511148) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4362575901) (lf 783713201815928862) (lf 4362575901) (lf 4362575901)) (node (lf 119311441666201) (lf 9298167937122211463254) (lf 119311441666201) (lf 119311441666201)) (node (lf 3449251) (lf 8781478931584518651940) (lf 3449251) (lf 3449251))) (node (node (lf 1466531) (lf 963880277192015939) (lf 1466531) (lf 1466531)) (node (lf 98530627489893313900199942) (lf 954873077803057192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 127554489901094) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473717) (lf 1044949476047454278) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p27970 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x452c17a91631ed645a433591471f5145a602c8fa522be020c3c788870fb2452c17a91631ed645a4872516b8b1a1644275844322d545a67d2867b03f608b48b2d14705223ea42548ebea2bb012c8ae516383ee19cc110514b80b2457c0418791103a20ec1e991631e1e44cc7d691692295458e3c388af22e23ddc0c9916522c63dac8b9c67b214945968b2914ba2963daa8b8d1711f5a19bc86d91691ed545c633b85470e4245be37087311f5545b6275851322d70fa47c3409782b200240e6809701b203c475f51698cf6459e0fd822ea2cb19ec0fd831f045d457e0148031005a457a8b1c67307a61e4440e883b0806149c0c09161878617ec3aa515f9dd63e1c28983d90cae457622183f6a2b707dc17c90f1a1e2021a8a8cf9500b23e8c39a8f7722b63dac0fd867b045e0c648a8515b9f463e548ad9152a29719dc8a5515b8cee016404387910f1e2074443883b0fb2455c37091598e5e3eaa8abc3d303ee19cc110840305ea45562938720a29719cc0fb83d30f121e443c788b1103a221c447883b0fb2100c10f852704f2452a8a9cf951f4601648a8cfad2292453e418914d915e1e1c043514b8e4218f436d86cf0c521a547d4514987a619bc2948402a28f0a4c85051458786450e2fd81e0a2830bd41a6426584e209941bb513f8e4219f4241513d910e1f622a0c19b032a3e8c775852b020e44d229fc5410a7e16e22adc4a91f5113d61e8864f09ea0fa22acc5590b5a156a89dc07920fd44e62bc84df0aad4376330851121b940d61ec9034a26f00bc0158e8aa26b0f4c201815b224e20da899c66f0a5e100a898c8870f1d44be0c8832980d20252193c32706d60ca2896c8a10f4144ae2a2840ca25307dc11b821f21de0212203c3db080d449e44987ae85e701cc20542ef85e60d9417751258ba217c4309488b80f2222a891c16b0bf2155a890c1370bba147a88fc543080d447621f911b8cae1a220c2c3bd0ea906060c280170301446672a8f3504723d1a385c1f9008a0832382c5d10b02184a360c70b0c5e1c1235fc6c10c5a1afa88bc3630ead44562e9849ea22722ec3f3c89d0fcd444637886f31a5d1fae41187ea862b090c14342158cca0852187c315061e0dda118c3bb077e08c2887c3b906414436088817ea2170ed41e7510982220522883c6e10e0d412e0d7904b0b71186e34282308c33186c2d2861890370d84411881a901322ac40441c9835a0722882c4e10dd5439602c90e4a2070bec110510184f21b3a87fc67321f543f634086cea1f70f4c20050f9855a0dda87bc2f1069d3f6639387251fb143d60fd86810c8d43ce0fb82fd00fe43c611090efa0661e1a876c1170a7e13a2875c0830f9f1f3c874c8b10f11439e86d90e30105217686a885ca1cb0f4c20080831062438e4578786a1c313f486fc8b910cf22ac43350dd87b2111402083f6a1b70f4c0fb87d3106208843888402a1b3110c34448a98cea1a2a3bfc77f1151435e1e883e6a1ab22bc41850d38b5616dc24b420783ea081a868c2d506ed1b8e37185b8a19f1bfc3a350cd8222051a865c3c303c1432622f85bf08f5431e2fd83c30ead40e61dd9038a18b17641f58496a18717dc38e875483b306ac1d780dd03b1430637d86f70c8d07860d781e0a17f0edc2f987550cfa0e4c2ea87490d2e42c2241c5f3217911f623e8599090542f61db8756a17714d485cd0630f8142de57690b58eb62bba859c5df0e9142c63a387490dc2196c32350af80960fca3b9c0090ee61dc2856c69d08c9103e03b83db0aa21a0c20750ab87821d62854c65707e1429e32c868ca14b07ec85247d187b61f42852c317045d428e1de8752a14307ec33d822ca13f0c6c390509d8bb2126a84dc2ad064542660258148a12f04440c1509587b207e40268026a12710b4843509191621ea26dccdb90b71423e332804d07e9423645887cea1171b8439050898866421e33c90828fa31514218840c8efb1df43e85085804e02a60d980a885170a3c145837690f3224c43c440987b61022841c3db081541fe1ed907ea0ef00740c347bda0ee1ef2840c4ad0f871e043e1507f8d0e102a83ec685045d41ee088817ca0f30e6c0e3485190a241de4608888828305040988026827704b409d8026838f17740e350758bb21472839c3db081d41c61ed8687081d41760d6905ca0df1a9412e506d90521e5e4508796a0d706b482d5069918221423d5c8930f55200e37087008f0b1e1440150679162209a445c687045d21b6460886c90af1ecc44547818f02215a3f1c8b70fc54196830853a90eb223443a50638efe21c2830c875111a203282fc8091156215282bc1ad20ad41762f0905b8722072282cc7fd11561ed282bc5e3073e072282ac6970d751a4e33b86888d231a44315869291371e0444d505386560dc414f505183fa07fc1bb504f874a40f2826c8210f6722dc3d9504b822e07823fdc8b70ff541261ee83df0b71411e2b284db0a0141161968302a087136c29a5041872e04d4815503f839207141cb8148a07b0aac181503b827a069281cc1af02d2078281bc6550d1140d633083f6a06722bc3e947f78f0a1fda3f9c89d0fe51fb646087eca0630444013502f835e078a45ac8b711691f1646087bc8f7322343e247838f061ee20e3c1ad026e071a816c63d0c6a06bc0f0816b02d21c82815c1ad038d) (q (ReplayFast.packedGroup 6 0x19ec1179037063245f28aac06501f603dc7458ebf013212a48a5c27f21f644f6071912ba25a20d244ac8951eed446e2ee81c4912b225434851039f521a2c878c62d0d9d228e32a86dc912b113c8b848398cf6111c88d47d5915e1eb2200c3d9008e1002389c5130a2a452c7c3470f8a8e0c6c0c0464b85ca14543834489a29212240fb91028c431ba41bb461f8d161a4432b84528b1319e41ed84372255152614890a0892318e431d8026891344f441c440189260fd2146c491091216e2139c5490b71025e27d8faa81133e9404b8649011219e4345408988023eb42c480891ed63e54325915d0c6e18ec31a867522aa3ea411b8f770c961a447d680570c3e457c2218f8704e6228c7d6870f0e2509ce3278fab0c46187c30e8def05ea1c3c787830d062609cc11187d50fb622c440e88271076188487d837709523afc133c28d04cd09ce6f7827904fe3afc133837704e60f34153426784ce0294129464b9f5a19247d3864b0c9a3eac7c388950c6e43c48aa515383160d2a878c3d90886144438390a90e020e6485948958d1e110c8aa44018c921b72044c5890c9207ec33d822f0d1e0bd444a8fad01123ddc8528f0f08023e1c326915d1f4d1006221842d1f461b1c7ca408981123e8c21b8400912b19ec0fd8589045e225418c8fa71eee193420091691f0d0bee02b82fb21e1452e3278faaa1cf01648a447038dca0dda2c4c58922de439a310c6490c421d043818701072a13ac35f846707c9439e30e8f9500b2439c324868a8b133e9c3268f8707b2162433c917a8b1318747ca80590b12439e33d86771ed63eb48a9915f21cd162602c8fa70c9a3e1c3258fab0c92188430e85891f4600043c8881d107645247d686e10c4218743c8878f103a221c41d87d90806455c293852b22963daa2c4c05907b2457c221851101060fdc8548791008e207441d84030a4e16242e9917789361b6e2d78616812f3e9404b86daa29f01548a746c78cde001204bc0970ca622547d686c70cf21a3c21b91548d8f025c44a8fad1f2a457433d86751ed61b1c8aac7291f451b1e11b8f771f5a428c36388a385fa1c4e7878193069a0f2c3a9470f8cde0f4c899852f10721c4c44388a28d8f457c0fb8fa91f5a19bc02c870f01021e443c7881d110e20ec3ec90ff0d8e088a44ac6530dbb19dc3454097812e1b747d1917f22d23e1c0188fa322aa3dac02b82371eee22548bb51558cf207ec8aa822ea2d319e4216911aa2ab0c64447514f806243a627a8895a1d20202447d1711eed1b768b480968d9320e436488871129025e7ca8fa708023ddc8a78f6b012e18dc31586750cee3ea434a8fad0ce607dc02c83d30e1e3e8c8a48833106222c4457888f0f0e18a404086dd006200b47d58f871dd6146417287068e1f3eb433981f700b20f4c8af80810f121e44458881d111e20ec3874097812e3e8c8bf914f1ed619cc8c2805922aa0204018868b0cae3e1a8aac3d30f22207441d83e722aa100a8c2c2f5000a3c3c18d917e800b01641e9852b000a100a04bc0971f4d45f67d591658e463eb2387c6290e1e100a04bd15f229e3dac339805907a602043c487910f1e1e1c3c588b1103a221c45788a1111e209c3b8883b0fb21eb43e590ff0806149c04b83e70e423eb48998f0f03260d340c0916b078a07342fe81f11e610f9e317868a812f07dc17a822304f2025c787831b1f5a1a2c31686550d9e3eac7d486dd0d2a18a204bc527012e041408381511dd606648b6916b0b1e17f42218f8707ce11dc7458043028e06d40f78f30a29f01641e981fb0cf642941178f0f05ea0c647d691330a5e00164188837115e224c3c387af010200140ae44019f2a01641e982371ed607ec33d822d228e459414882791f523afc3358401106220d445788a10f0e1e84071800301011b6e7d2914f0db545d634b8fa8a29f45a47d1914f22fd45be33c915d8ca61a2a881c671220502263968fac810f1a5c35e4001810e0004044514fa2d23e8c33c83db229e3dac02b80870f1222c441387351eee45dc8be514f8cf207ec8ba8f77226f0c6411751098d2e1b3a84bc18b212d436e33a86ce8db73e9436d91088fa70f648ae46db9f2a194c8b78f77229e3dac36d8029006200b489b915f1f0e3bac7d183d909260fe428c91588db719cc0fb80590fa6087c13c83d3010643943c487910f0e22c440e88af111e20ec86d8fad0cee455c31e86db0c521b1c8a6c6cf1f511f4e02c914d0fa5453e02c83d303f619ec8528f0f045e0c647d6914f226545be02c87351f46457c04187910f1e1e1c40e8887115e20ec3ec91831ed619cc86d8fad0cee45bc8ab51838ca6460633d868aa2971c8418f8f0ea2133e947d3914b22d23e8c8c08f6b00ae45d47bb80870f1222c44139183210e10b47c383d100620fa41f384f509ee45dc27584771f563bac7d68e8b05ca0bf40218f0f031644228bbc3d122ed460e02b81f70f121e3c4588887104e1f6411086250ce23eb4843842d1f0e45de01883e909ea13dc8bb8fab05ca3baa8c0d1691f4619e40fd91751eee08bc18c917f8e523eb28becf8722f710b420550e9a1d2209a0e0c1c1029545e601884f4a2ef00c41f484f509d63eac32a9106a2eb45a48b8c7351f4545a633c83db086e102a8a8c1cf1e61452e7d38fa51f2a45447d2805922be020c3c788870fb2) (ReplayFast.packedGroup 6 0x1e1c040452183f614823c7c683223d1dc645b88648e2741341e441178dc616e408b84e887d30f441f4422183ee0882133c69b04cd1c3e1cc83768d8f19f4884461b80ea07ec18f861a8a8307ec2a0461f8a2606642c745898a62168c43888ab10fd150618b888a8a4b028c2dc45218d0a44da285d0e30f3909ce2a78272881701dc2c443e78a1616e21d9c3db00ee154420642fb8cf20f6c036840a85bf07340bf42d3817209fc3c980e3052b22bc3ce40059f4a00140f6c4110d21056e0c9870e803b007407840d98cae0362091c4110d11042e2f98616800f001c0ac40d98a261f4a031c8c110220d82002cfa500c600140368e5700ee3c3c33c801b01b23e8c290868a81b319e421b90371f56447c8b24051846e456a002c06300a23e947ca83d302160014034806b00ce3c3c7b58ebf0ce603640918fa30a56100c41b88930f5e3cc40e7913502be041c17a81ed1dd5048e227869081b345442a040059f4a001403140978c6a1a2a002c00500de3afc09180d91ed6395c0858051012e056c41888af0f0e3e8c72b8081005a3bac8bf8fa3063607b61a582e522b1056e7d18f9522923eb433b861e812f3e548af808122be19cc1e987890f2222c440e8827107604942018fa90a4e19d434586490c5e18b48b586cf0be60a5484f8754800b03647878f6b0216014404b8f950ce60f4c7d1852b080620c445788770f0e395c002808105fa00b47d68eeb03da3cc204bcf311cae457c06c807b1e1e048c7ca8f6b0ce60f4c028800b002e37bc04087890f2222c440e88270f5220ec89984031f5a149c04b8eeb02b6051c2c685d701ea40fa091cf9501b23dac3398e5702160f4c0288123032605b40c58fa31dd600b40408791103a20ec201882d22b1048e7ca80d91ed619cc72b810b07a60144787807b02463e8c2958403106222bc43b8f31033e45fc0f6cfa30c1215cc39784eb1f56195417291068247457c04081991dd63cc478783d30f121e44458881d0f5220ec8998fad012f19dc083915f01ea3a2c0db81230d16195c32a80971f0d036672b810b00a201d403881ed00ea3c3c1f38fa300e23afc085867b1f2a014400c852b1bde0bec06c80031dd614941a5834d04560b4c16f83b304f20ddc14c8fa90c9b12a489e81248a4b0bd418c86c71f590f9e085915f00e23afc03a8f0f0cf63e54028801905f70f4c6f780810f22207441d9133024a3eb47d4831906960d34115838d07660a641bb82d305623bac390852701b107b675f8f0f0cf6395c7ca81ed0c3d0366016810701b202020f6c67b22be0664775810701020364293852f1f5a0c640f1c3e70e41042e44a8f951cae078c4478f7700a2042c03a806f1ed60bec75f410ba2be3ddc0288f0f0a4a3dac7bb8f0f22be0f4c028800b002e01c475f8f31039e02043c4878b021622c445088270f96056c0a381b5078e07b228bc653010d056e389916c824b19ac25490fa82173bac08380711d7e19ec7bb83d300a2006400d87890f2222c440e88270f5220ec8998fad0216110c7c380d90a4e2a2427583e9024a0b0c30e86490c9a3eac87d8fa70dc212a48ba864681b31e1c45787ad0f22207441d878911621dc41e9840302b60ffc31380d90011042e33d90370215078e7ca80510a2e01d4037816f02da3dac7bb8e57046e3afc17d8fa303c63eb433b867303ee1c8431e80010f221e3c40e888710761f6487f821f095209e48a642fb8ce608dc0fb915f2252021413c827f0f221e3c7d4881d110e0bec33a883b0fb23eb48ab855b8c7a1b3a28bcf95034601447bb8e571e1e145c7b580711d7e19ec00c915f01021e1c457879d0f5a3cc40e7855b00e23afc33d805105ea08940ac800701c212a4881455b845609e4149855b01c92a267758a891f56193c27d83e89513195437087070e021c84156839905d1149611b808521de0222290c6570caa3e1c8a78faa8a2f08dc339915a81130be48b140638112395c7d2806309130f6c33c843b08150b360fd888a847b14842d3852483c70194244410b9dd63ddc7d582ef05862a92031cfa50112395c7ca8895158e111c7c3844f1f46024c07d8e8b006a018c8b98f6b0ce603dc8aa8fa90cea1a2c31686551f5613d488081e280c73e940448e571f2a225456384471f0e03ec74580350122024c2278fa307a637bc78780630a56042c3398403106620dc4588893104e1ea43d784f51f563cc411e8eeb05ca0d2c1a782f502ba04140a481450a2e416a11ec035020e13dc0db812282173e547d18f0f0a56018c7d28089065a0f4c7b581fb0cf608bc17a83191f5a15648998a89106e08f439288930fbe3eac3d7889d02ba1ffc0858107059a3bac1728aa6905b149c2948fad0cee422a0f1c67303ee3afc02f83d31bde20b44128887115e1f64418822321fe100c8a482f50952149c7d68fa903021d3c3a681e28f43017c1e9852b039e100c89a8835000e22843d080de958f45bc787818f012a010401e803b158d45be8b78f6b0ce601948b88e8b22f60254020803d158f3e1c7758e8b1bde3cc48be81b71f46298c27b81c50bba2b1a8beceeb1d1637bc79881b714c607142ee85d70b2545ee1e9819b032a023c7d18eeb1e6214ac0838033036e100c41988b10f52048c27584f909ee3eac7c3865507ef0f641fb5171807603cc04a8f311d7e073c2a0516f83f6))) (q (q (ReplayFast.packedGroup 6 0x382457c2ef1dbe3c2478c8cb1115d3b8e77182c31e7132c673f91011e0922c61778e891e5e3dd47748f9f1f3622c416181c50bc232c2581c1950c322c0a87fc5f503bd43b67448f2f036e3ba2581c0050012010416990ed09462c0a876ce89219243fc7cd81c50bc23502581cd431a8a2c0c87690c8a20306dc76f50ff9d123cbc8648ee9036e2d02879d0c921da073c3038f10a1db3ccc2958f04a1cf0b4c00290c30012438e7cc84a31a863ebc2958f12a1933e5c3038f2e9f3b129c2518f9ca06b146481a50c380da10227d2cfa51ef542fe036888ca10b07740ef836b06da16bc08c908480131a440044b879e221064786400985a600145c3806d00d63b0c0048f34970f3b0c16980050812224c79a8197033643747bd82ef00123c4c0e790af1f323ee477784a305862e1a857c1dd051e0eec11440099126066c7bd81971f320f4c02f8f131d1e3dbc77782f9020e073c04c803303ee05648938008a0a70ee482950a99e26073c79a509f9e0e073c794505b9e12073c7954ad588e2435a40cc05f09463a0c7b3908f013203843cf912d20ce20d427cd0d70c3a43ea169d0af213e01a4169800f030605fc1dd90a920b6223401e803b0082001481785ad0b4a17d440c851d09f23acc7998ee31e5a128c27b8ad4a15f427c169800f2152416c01e803b000a01a40c1817f077622348178f2f0bea206427c50a980d2416c44682d30082003c00288ab032205fc0c183bb103240ba83ecebd08263aea82dc2d30082003c034800520b641f484f817f03060eec854803d0076010400290ad1cf23aec7568471205e3acc2d285af036e071424b8b3ea15b128c7cc50a9a13e0b4c002804120b62b1284fc08f05a5416e034905aa11f3a0c2388f66a0fb01a42044e859ee611c4742505b881240fe81f8f98a09f107c7c54f3784fe134410f87d310c10b4e897800505a63cda826c6530d113cde79a806908123ccc7598eed1e5e017c2518d430a523cec33b831f1e523afc41a912d01f63a0404c80e304f209fc79b90f1011140fe2098f8a9f5b11c41f24f9b88ce11c423a8f851f363eae32e83f49f4b1cb47dd4eed9e66106479742d380d21024897809503120b4c00280fb1dda186427c48b1865a0bbc7748e8911623e7a27ccb0309f23b1425180891d823ab432b86550c0e3aec11e84f71a9113e675e8f971dd23a242538607036e3e745a080891f0e19546a484f91f3d3bb620480050c323e647d28b038c163512447cc031dca2c0a169c005112622ac32b83f508ce224c455865701f60224169867b0d190b4e1698f691d7a3ba47448f9d00ba02640db803304fe129c7d542d3911e10647628ec11eda3bb47468fb1013206dc01982d29f57038c05c87950f3d3ea605f80269f4f17d48174fa589463b0a772c5d703893b1625184a11d89224e4498fae91830a4c45bc681045922c60db88af85862c8a455c8ab1f2e104c7c448ab883e10647c248a19dca06dc741489d94d607ac560489388323e62448c6870819223633c840c910f035c3b94117a092045a442c05521e5220e0d6903e846306bc118448d87b21232044c6750d1901960328088910342fc241487f8976432242cc65721b106ee0d481ba8e7f1ce439f420583ea0812104c1f5041106f60d481bc837f06a40df43e587a20f92411c32f209d076e0d581da83af06ac0eb422383ee088a10ec1f70439100e1e98402843f07dc10f43ff87a60ffa407c823101d1f1e41187c68f77208c3dd4815911a2052426c88d10b12076446884c8ef720743bd47a5903a1e923cdc81d0f351e4640e87908ef3221c3bc484b913a212a421c89d10851f7e44e87de821f22ac0874841915621023fec8ab0ff9204e45b88128eef22dc3bb4847916e211a40bc8c1102d201646088048f9b224c3e6485f9142217a3e5c8a10f951e5645887948edf22bc3b74629912218a22d1c8850b4521f643f85a290f722042d1481790f6168a40ac8830b45204e43e85a286c320541b047a7902e0d823bbc81306c1043e3d3810e80131ddc00447758eea00223b7c76f00111de63bc80088ef71dec0044fa38ce601947cac4a321f53e1e0d6911a9eef19fc203412580be04927b5c57522493cc603291629e1f107487342f387b60bca10ac1f904293bae1ef90ec9d7f019487f4e8b8be6445a72bc3dd215907662f781d89bdf0f648574ac787b242a2553c07521491f4603b87d0823306c408c425383fa094a116c1fb045908ae0fd822a88cb0f7423241c3835a070a0e2c1ad0389072e0d681ca842707e4109420f83f2083a108c1f9042108a60fd822887e70f641f943f987b20fe2206c3db08190ade0ff82b689d30f7c274420d83f208320efc1af03bd07760d781dc87eb0f641fa43f187b20fc218fc075063d0ece34183b2954b01d48b9426783fa099a2a4c0710a912a261de90c2912b0f64847488f80be019475b448d891a0fd2445c0270c7208b243bc4df0aa521c60b0802690cb10e48414831885e420a408c5a306c22044441482d8d06420a413c67f2105100632e8400903317d42c84811911a20623edc06b0a411f4e40e87da86170c2c1bb47af836e02e23d6c041088a44ba3d4c67d0d2e191a18fc1fb063e41f2118c1fb0462077218cc27903020734072428b83f60c64342822a845f07ec117822d06160a2a3cec831115e) (ReplayFast.packedGroup 6 0x2ba223ac67522b90b7e3e581f081cb073c07242238446002416f846f9d820c4e2278ec285bf088c75b8009000a0b7c75e8eb30c0e104407d8e791d86111c75d8471099a3b1445486550e5e3b1a16fc00908763b0a111c00500120b7c21d82231ed2128c2238f67089e3db42088f290c0e2df404680fb211e3a0c04c80350f36206445081cd221a427a111c05d00120b7c223844f0822001418984a31f4620cc41a8795225a088c7998f8901f63a3404c803508e2038405c81e70999088e5be8009082200141898fa31066419c16f844701f6088c303856d1e5a3a0401a8fac84473e8c41d87d3106a44b433984a300ba1334233859108ea11c42378e910ca622a43458e930c6a09fc35e8223054a450223ac05d1d0e026423a80e31f1a09fc32988a91f1d16463d18e8508e211bc2c847a39ee61ccc3968f9111463e4a2c8ce910e5a194c36e8e948627017400482df088e10ec2278411000a3cbc7cb8f850e6a3dd45be808d01f63a2404c803508e22b141898f0d115e073c7ce86751152192431690d70d9e209413c829501bd0c4e88690970626220a16fc59105be32c47b742df85be1e8c004459185be00242c88b870f473ebc21c8f988b2306447d742df974e217416f8f6f000a00242af83e108a201b407d8591082201743d242df8012157c5d3885d07c211440368411000a1e8c2c88f6f00ba07dc07d82de8f4700242af8ba710ba0f84228818f0f452e9e00284a3174e2df46588f070a562b5a658c00900be001425184111f4620d489680fb08c742a42314ba796fa2e1e7b7800500be128c1e98009082207dc7d18835107644b40824b7d8126002242ecf8b001210bc7cc44cd9d7e217426643e589ee0f923d7c037013211c43d74ac59d1200d477490ed09ee02e483683e48ef70ef41bb410580d203ec747809901c207340bf910d020a3bbc019877a93ef17543a148af8abe00147978f0d039e22ba430c36703910c3618681828f4b3a3c8548f35013211c430380e10f4a133216fc2df1d1d1e6e26680b90f36218216fc471006a02641e889f705be13ac27b87931dde02e401e81b5219927de1e8809908e20b7c41283e485bf0a543b780e1020a0b7a4fac7351ee905460a8877291270f0c441c5fb205d1e8e2078fa48c3f174c24a4591894e41cc33f8fb68343193c1f440098d223b0c8618005215a00240d08ac488c7038404c8e8e8343118c34881a100d622440048005207e010404a458b86c60caa169c0410cae0fd20d0c6912186001416980090342162c7bd8f131e6a42b42c880fb1d1d16460e7805b207e026407087a30f9a164430f85fd1dde06dc0f7458ba07e010404a80171ede3c4c02d82f901f63e648548e8f0946026407087a3224e05640838eef0a26162c0a385d71105068600480050342224c7618ec1217e106475e41a18342010403580949127002400282d32186224c0d0865713e91e963d2886093eb00145c38eed039e224c0448f9d115e10647b68fb104fe29ec54d83bf03b922be8648ad921fe29ea446c1cf14e920de1c8902a90530ed40ee479f855e04623cbc06b0cf608c2004c0fb001113e6159811880130024231c6911d850026169800908c6065c00288372186223427c8e891d02128c0e789f713f62e9c047808b16f913e600282d30012118c0cb883721861e7c1e8888d00b6026401a847109f2128c77490ed020e02e43c987970ede20a4311c62321ad13e61e8805b1a8627d44fb89fb011e022c5be8ba7039e0544797876f0ef6209441d84f88f3f223402d8e871dce3cb47c28099020e00cc0e783d3094603843cf89f50ee522ae89580e0911b39fc7868f0b1962026401a84710946017c05c87930f2e435441484f8906f20dc76190bf20f920de861883700b6223420984a31d0e3b9c7968099006606dc0e780e10f3e1e8c3ca87cd017213140f7488d80b63e147448f2f21da00d42388099039e02e43c98799052a1f3407084bf03dd20de78684131e15118e00482d3106e3ac4760888d1d7a14ac761800503423aec73c84711a7e3b0475984630c0e194c88a8d4e911b01b44468ec2906f22bc85f80050012068416988371f2e3c4479984a3039e35145d34837800a22bc85f800903420b4c65988ab1e5e186441b8d458bf6077a659c0051cfe3c147868f0b0c0e128c2388d451a7a2ff62e98497160716bc3094af780d62302458c27904aa0f1415348af800a0b4c00481a12186438a455c4a30a56350a296c52b0a5a3e8241bc1cf0c0e2ea20d0c8ab00da22348278fae8013010400481a11cf220dc0cb819b21ba3ab47598eb91d8e0bbc0db82c316463e1c0e285e107e520de0d080091d86195c231cec105a63ac485f8ebd0a5600140448ec51a850686004804107b20b4c0028af70cae42fc1fb81a1032e066c86e85831f0e0bbc45888af1072128c4fb8cb301162ff45be833d106e3caa0d0caf7217e2c0c0048af70cae001402083f507ee42fc1ec82d3034240d40968edf0946350c4fb808b004e18642318d45015243cc1b681dd174d3b7e7cb8f750e663e7a57bc00900820f6416980052186439c0cb819b21ba0bbc45884a313ee32cc0458af716fa2e9c82d81cf1dc52df60ef85ad21092bde76f8f0905863c6241bc05f0946073c57b8ba916ce07ac4508b991f460a8c41a883716fa44b48938217000e)) (q (ReplayFast.packedGroup 6 0xbec27d901f205210dc81b43298846407a16ed0230052002c0198e7705ba3f4c11a8fbd009a01247fe8f030652402c311852f2029188e16e8fd30652402c01986231ced1df617a83488c9b11243484329806639dc02b80810f12419c8449087202a10dc238829d203d0b760198e770a92428476e827900a60264326900b01021e1c14a832880b7409c02d8eab0a1e0b72394d11d1ff90b760198e7700561ca4805877d1dba014c04087890f0e1e5414a8793204509ae13582dd04191e4e0198e770132014c3c98fbd046a3f4c03c90a104f20ca607184a706511e4e33c80331cee00ac32c821104aa02ec23387931ffa11c480a84330d191e4e21683f48efb00cc73b802b204615247e9823500ae08dc7de80811fce19643c4821320ce0b8c81486790d1e45a421b8ffd09ea407a395c68704591ca60198e770a5e4054311c6230d9303e476e46238056048a297c66b00b200ac250852d8f3a43ea091c0530a5d016e0198e7700b63ef411a8fd32046152476e805304723f9c5528f27005e409c09186571ffa3d94311827901fe4054253842101ca142c0404123806639dc2a48edd00a62a94793867b204e3d940e7862304f214b48b382f5000e1e1c09180808c47152431190a08d2b152433d90271c8a08bc311c07920163b740198e7700a603fc80a841b0a5d14b681385491dba01e480584a90cd600cc73b8aa51e4e19ec13c8623202a106c0928835225a14b2311c68d082211247b287a1203d016e811826d00b514be3ce81248a5b03947b24037806e0b04104406180c20be411044cd90ce21f224cc6630425037e0b2811880b71964108400780b60a543ea800701bd12262d6861288df00e432882fb058220bc3be82088653422480a42fb89ee0fa202ec52b0832100a019c101202a0bec80f805d1fa62bdc81380f71dba129c019806b06523c0c07d8f651d5611bc7fe84130f5e408c80587932142102c14a827901ca3c9a237c05d1fa620e481142fb8066104417d403380ba3f4c57b902700d603dc76e80332016017c09284a9106a44b407d8eab0132133205cc665042100ce2968101202a01747e9868700d63d94019860710ca407a019c3291e063d940db80f71dba405402e8fd315ee409c2538033013202ac035879b08ce11c47fe8041085e0fcc4488f871ed62d0202ec3291e0603dc76e850f08de407c08080fb202a3d9475581b70c0e00cc02e900b0932122479380b9039e1e643e681ee893303dc76e850f020240547b280fb1d5611bc80f83291e0606dc303803300ba402c24480b90f321f340f9888f0932063c19f8fe68933298c7728ac881730ca478180fb1d5600cc07b8edd01323d940db8101202a1ebc05c8ffd08ce0b4c811405d813201747d184a3106620d43ca912d0f9602dc07188b103e511be23784988a5b03ec7554529807e083217dc41920460bec805450f882212663489022865300f4194901f032e1264805806d0872025224cc329203e00f407b8edd00be040407d90151eca3aac251850f0a523f4c57b8499024a409a294c329203e040480a850f01ee3b7425180fb1d563d9402f803d09323e8a287c4132046127e06c8ffc8933026441a912d01c2073c793912f08df113c811432981ee3b7401e846f1e4e062424c900b00be01a408080fb202a3d9475586070832128c04c8329093e3f4c57b9027024a20d489684cd81c609e48509022893f128c20c84cd08e23ff42239022893301a404a84898876408a237cf6508de040480a446fa04603dc76e81cf01f63aac04c846f201601b4244446f80b61064251852b11560ffa1f3c7890f0e42348198209040e087c11083810576090c1d5877707cb201c1814313893216a424f429d806e0f92134c29d116d088e28783e682b3041c0ac4105820a088c00287a31d7a2df41348eb106263b042958af71d8a2b5a189c009020a0c4a134c10504460024237831f1d923b0c552872d1d710286134869b01411346088909886330ab417442318d0a08b2082c223001214b43ed81051e763cd422787291e650416111852d0fb608c4035800908220414227867b154a08b43cb8279228e001425184d11f66118c78841058a5a04140cd800904461f6c002823100d610447dd805f094619bc87d8835225a0c6485784631e250c6618b8319045104160828fae88c7073c2978bb4820b088c29687db1f7608c402f800509460f4c0048411229214a441a883b144e44b404980fb020a118a296c0090a5a3cac79a844f0e6a3cca296c23104460024208852d089e188a268d15d09a1188e035867b045a09e400284a311824574311831f215e13447888619039e182c5db44d18946181c34a8835225a217c07284d11e2e1b4c78a469580be04941ff852b1e2d188e33d915d00d62304116827900be128c3118f791f063dfc7be91490cde1b4c34a86c88c471cac39a8fb28a5b0024111806b0462188c222800500be128c1e9841111823e2c7db8125106620d441d9067225a14b2311c41111823ebc7d28685063e08b413c8fb71e2619ac3d0452d8822024c07d84631d1e041401a84710c45146628c83f88463002411887a481430284129423184461e8c7cc8b7d13ea19ec797806b154a1f6c7868231039e14b453f40e580b603923d2c7a51f32113c7cb47a5887210ec7d747a3844601ac83845918ace) (ReplayFast.packedGroup 6 0x13d4814810f01b60ca43048159078e07ca0dcc63d0e0d056601681b502b2052a0c0c02d022203640198e771dba014c0308ffd0062020c3c390d50cda3f4c0be818100ee149c80586730805036e08780d9006639dc76e805300c23ff401880830f12423401682b901b505660198e7700c23ff401880d91dba014c041878920ce435c846802d0092010c7de8eab016a081a087c0611ffa00b432884991f7903861b0810f0ee5036e10482e71f7903660198e7700c23ff48118421202a108c326901e80c300b4025808500c2407c06c9022816f018c3f08260810b00b43368fd3006639dc11a82371f7a3f9c042902280c30184755802d2046123480a822f016e00cc0008e76816f408c3c390d500c23aac016804b0cda3f4c76e848d202a08bc7d1900b085a40d4397902880c30184811407f8c6e156a030cedd006639dc015802d0cda3f4c02980d9203e01fc8058673083a018421f90150f3a1df2030c65700c101fe32b842d00c30224001402d8cda3f4c0198e771dba014c781802d01b63f9c11b807f0f1201848338f27016e1874339900b204601dc205901f04e202ee016842305f502de76e80331cee014c3368fd31e0600b406d8fe7046e01fc0308f270f0e435481987892122419c10f822104f609f417b9023016e3ff41e880e1202a10847d1900b0816407c23782fb053a3ef4324847101763aac022821081c3000c0198e77005a03fc7b28eab036e0384814811d8caa22a2070c4fb0586049a05bcf030cda3f4c0198e77005a3b7406d8fe7046e014c03f9023016e3ef432b80030cea1e1c86a80e10f2502de32b80030cea00cc73b802d00a601fc3c390d50f2600cc73b802d00a601fc3c4879501fe3d9475581b7013202dc12a810880c31e1c3ea90330f1207dc03082f9020e189410e888702b10426332804d042103863c4908d006639dc01680030582082481186510cea1ca205dc0331cee3c0c016866d1fa6036c7f382371dba014c03f878d10f21e1c14a90d50f121e540fb8e431c8e09541368eab013202ec05b877308ce11c423584730372042408e8ffd103622542d18411094a3e8c070900b0bda17a42158573203d036e78180db20450816332849e83db418429a40db8cda3f4c0198e770f423ef411a802d1dba014c03f81ed00061e1c86a90330f12419c3368fd3006639dc3d08fbd046a19d4196802d03ee3b740298e431c8e1e6480583d30ce63e8c75f821f202a09e406d86cf0ee618b4083820507ce19447fe47998f32407c21b86908f3300cc73b802d07fe192432b87988f43000c3cdc65911511e6617d8ffc8a2b01240424329806639dc01884eb0a2a0ca41f447978dca0ada3c9d0150d121df60198e7700a610442168f952015070602181c0800f073c00346c990de14c2351c04707e51a56332804d07f1189e34f825287ff22a40014151a1f60ffc070862702a119b600182930d02408c4548623a1e2000a285c63d0c5a1c1a24cc04905ce126224fc04d07ed000e0019022891b195c21f804709190de623f82dd909621ea138d0931ff908be0198e77084a108424f901e81cb09ac7fe40858cb20b84109405b8ca2435a001c69101ca3ef416e8411006639dc0018eab0056021402d902701061e24833826b045e3ff2135c65115a903960198e7700063aac02d902703da09ac334867920160394138901485bb40540f68433201609c6813866b006639dc0018eab0056016c87284a90d9109ae32c868a845f10b4805866b01c9081621f868c81cb00ac16e40e388c21a8a04ec2ad064902160198e7700ae014c7e985491db9000e07f9015010a3f9c0018fd3013a038c39a901e81c700cc73b85491dba014c33d805b204e21647fe803101061e1c86a8125201601e4850828f0ea502760198e770842106c7fe91692015000e02d9027006639dc02b866d01ea3b74253827f043e1f5c3ec912d2262038c001807e810b405402d9027006639dc0f6808507963d9436a860b013a3f4c02b80e506f107562ea874881cb19b42538f36813b3d9480a805b204e15245528edd1e4e077425381cf16d5021680a81ed204e00cc73b8e45010a09b41388fbd005e03947e9867b0a92027476e8123201503960198e77202a07b4042826d1f7a00bc12a805b204e015c3368083006639dc02b802f0f121e1c8469033040a088415c877c810b021407281d50d2a1e4c7e941d5806639dc014802f04223ef2072c1ed010a016c81380331cee391431586591f7a00bc311900b013a07547e9409d80f208ba042c05b204e00cc73b809d04d63ef4017862320161e4c7e98549154a01e476e8f272142014c2538f6504f2021428580e48f27016c81380331cee07560ea837981ea3b720eac66d00ae09fc04190ef043d02761bc836306ca0cb402d9027006639dc7218e47001600a4023804500863ff47de8f030ca2188c8058679013a3f4c02b866d010a1e241f3908d029a082419582b90691027632881f507a200cc73b8e431c8e15248509167154a3b7413c82f51e4e014c08380850f121e1c833908d0ee61f5400390d707d2082404e809b02ba17b40ea846d09e20aec408462380b6409c0198e770cd60b7625090e480b7409c0198e7700b600a481181ed05ba3aac023804500863ff47de8f03046a19447e9867b0a923b74029808102461e24805906707d2)))) (q (q (q (ReplayFast.packedGroup 6 0x1d5438c853d0d9e18b434e8c1f04560fc42dc82171bf5188e10e84d709aa143c2f886150afa187435f862318b21ab41ff8b5501fe02d43488ea68c47087426b84d50546143c2f886150afa18743778483076e1d541ff87190c461c542a386cf07c603e407f90cb0c5a351c6238c8316862eac38080b501ba39f2311c5f109060edc3aa87190e2a14f4367862d0d3a1c041f88e190b71187626a8ad08ae7211c23d80ab016a07045b0450f871a1d1c3a486fd0a1d087626a821d0baa0e4c3a387490cb6143e35e863f0c82220227ac86709f913b605a84ec89c314242dc43c787fa14e2194c8bb0de21cfa15fc5f10651087610e84d50d7e052426b84b7076e17cc3aa83ff057e351c67e8d5b16a2057c6658d730d5a13b46b685d10c2a15d41e386f1227e117437084e11c8216e2276c3e3093e0b0423e449f8702171405a846b824206fa15fc3ff0be60edc10e814909aa0afc67b8b4b198635ac15581a9070e173c19987390de211ac40087fd0f0622e439f849f037e095c1b083ad07562ec464584a581de3e9a24fc12115a212366af84738b0611be2e8861488d70e1c164820318150afe1ff85f3043a052425b845f08de0e042358d07165a172c35686f1016a11fc15f873e88df117c5938cd90b9a0e1c05a86ad08fe212c45d873f0dde333c2e886150b062aaa235c45f07fe087425b8333078e2d8405a84d71aae0edc2f98755090619f410e814909aa1a4460f820301fe3a5c747834b041e083444a862f001600fc74d913f2106392421184170afa400a205cfb50e163a9a1ffc5d707220f9e07f81c8878f1ab42e5838105560ccc378873f117222ec3fe884b05960b2423f811b040602ac05a8ee516110ca62ba861485f71f0c0ed421d829230d46168bd306620aac24183b70be61d54361870d09aa3134629845f029230d425b80f905463e9c6128b77075e085c2f7821d0602417c25842f98fee216a17bc77f11710b0e23f82c190961eda15fc81d11790a76331820e84fb3b5c7ad81cf1e4509ee23285b884e322ec425847e84d303240e4422f80963eaa0d0cacb0ade2b8a0c0cc05067a32ea0acc049041905261d884d509ae03e415280ff1f4e05643488b7703822bf45d880b517622ddc541806507261afc0a48bca82b303fc0e082a3054a040407c84d509ae068411081591d6a392c0c08e7a8443135c348421d984a037462941a1963a2d4406e8691034107ce32c820e8383175c83541a196222d2c535806507261afc5b086ad1db106060db8eaf034202d45688c0b00ca0d141c98ecb0d7e06046b541a197a62a54032834507263b2c35f8c67030308e476c873d1d86126476d415f98a6356c05a8b5082b305640328a9f01ba2b6a0acc39107261afc0af80dd1916309458e8159193d057e35f8c531ab62d446b98159816a05263568ea6821f083c106862b001608b2072c5d70391038603b840880cb0ec41a283ce806f10ec85f4001806e1f3c000405180de40c2019c7070e020ab4387402d82260ada00ec06f003a061a001d023000600b407080f51d56143c0198e7700c23f4c02b806500a23ef401780830f12419c06c8433085a039480a40e1a0160384001802d00c23f4c339850f006639dc0288fbd005e015c03280d50d86390c72380830f121e1c8469033040e0824798821f07020aac1d582430eee1fbc14340e1a04619241ff40db8be61d5206cc073104d021627d81a080cb00b400180331cee01847e9823500a23ef2030c07104d10146001879b204500b60198e770cda3f4c0168051046a02140248fbc80a300cc73b80611ffa00c40168edd00a6000c06c80830f12419c02880650332407c27a9029023a408a032d0230cda3f4c0198e771dba014c06c80611ffa00c404187872066019411082f500a21e24846802d0a2a3ef41a5865105720822032c05101b200cc73b8edd00a601847fe803101061e24846802d0c3a408c28a8fbd04120ae41a580331cee01847fe803101b23b7402980830cda3f4c81186690f0e40cc17a821d04f2188c345405181b200cc73b8edd00a601847fe803101061e1c8198789211a419c1e8802d023619b47e981f71c8639147238fe7045e014417a832706460acc1108f31043a057c0a682a9055a1874805827b04fa0fa481183db00ee13ac2058149203e019402484ed1d563ef404c8209057e0382028c22f00a2036c0c0902f0bf6060206dc02d00a23f9c0c68f65203e057c06c80331cee3b7402980611ffa00c4041878b0f961e2483384f52052043c1f4802d02220ca406d81590ada0cd40f9415f805a03640198e771dba014c0308ffd0062020c3c49067031a407c27a9029021e0ca406d8111045e1e1c819866d1fa63914798900b20460f6c03b80652112040a032c0430382052c8288fa880a33f9c06c80331cee3b7402980611ffa00c404187870faa40cc3368fd31e4e019417c8051201619a4811815f1fce19b47e98f2705f208bc76e8f6503ba2232117cfe71dba19b47e9822f1eca0ef41388f2705f2073c1e18a7484e308bc1de83c3030108be7f380d9006639dc76e805300c23ff401880830f0e1f54819866d1fa608bc793806505f2014480586692046057e7b281cf0346057c21b8527080d08be7f380d9006639dc76e805300c23ff401880830f161f2c3c49067005a04440c68f65203e) (ReplayFast.packedGroup 6 0x1f6430c85831a961b040908f8102b23bd23ecc38d19760e445a18393068a33c430c85830afa06640c98d4b0d821f646a8418191ba0604163c3b7132906066228589104a237420589c9188e30145a1818119760e1c101814900ca0a8c30c8cf11906160c2be83ad042e0aac6a58d510242055c16382ff100a1fe2622c589104a237420586251393311c6228d530722071c6028d4b0546320c121875d1aae178c82b902b0156046c09a8cbb0702080c37982d11392096a622cd5303ce2d0a115c6850455301e352883298070e4c03249718fda1f82419c3930e9118962eb839120560edc2f98833079d102e46e88250b12102c3128970932b0e341a383ce92e325cc4b8875b11023122312c40b035618943ad806505461a444ca83af0486300c6798c07042e0edc24183ff079e1b0c4008d3f068e37fc2b98cbc98070a8c2ea8749076e120c2f986c70ea926566428995132e220259fc2430d562c8e05a8260962b090c10b8282850f090c06e82868ffb0ecc44883228fb73c940e78ed88c4b0e341c9840b0d220f343ad86250eff160c3ed440b88160e4c6a3440b88161d9c622440b88161a9435486ab0ffa1dfc0f38b3f21662d123bfcd4121663552205c47d081606ac1a383450d221ff4591877f1a9e0e041d682ab03ce350460182031a8e0a8c8598b150d66090c1078df3174d1ff649b87671a811f963fe82c88817350c640847d065a0d1c1a28b230efe353c15583810d22119c0f380b51a92300c101826308161f9435f87fd0bb60b243768746990332e45918c811a9f1d9c5a04c818702127c05a87b70fce2b541518c8099730d1c23e4b239646079c65c4d439a86351c2f1902b026a1d9c65c4d439a86415c6a34d43838e02ac6a1811b2056178c6a3c75b0ece35526a1c3810546320456a87e50ffa350c3b38d489a8b17dc85e4d438de6350c168c38104060cf41684d438ece300a640c767190134fe1c4838716892c5664081e7162932ce09a81c29963197c108421d875e1b142f7845f01ba0872645c0dd05f30a1c17c84b095930e1c24f86f50f7622fc56248df8e9206e632d81b90d79237646e8aca87ff175c1ff810a91bb23743b38ac8805b1ba401648dd91ba237c440875b15992ed605a88aa975b05240854ba981ba206a5d3c0630fc209725c3c7b9050d1fce32f820e8f4f085c3cdc3ad03560d843d388090fe61e6a3dcc7b90fe920964128baa857f174415f4b7d840609741ad82c8904b20943ad8bac95af083c331865f0e9524de065905c904b209456b8ba9173224dc49d888095af1d9c5d54ad584860982562c6ad0b961cfa53ac39f0e91298e1cf81c693931ff43f248ab88be11fa41dc4db0aca14d2397c65b010d16263978589104b1da45d547af844a443a3c9c4d504f51cbe2c482a517311626152872f156a16246888793104916263ce8589165e22ac2af857d0b06343c68684db0b9220ec68a839d0baa272442288630be6185c3a48747096e135435286ed1a12342c280845f0f5d27264e689c910da20e466d87d78baa0e742f983bd0e921d543ab86b10fad289e2c18d0d0afa343c26d85ed035627d640b88b188be342a457c4d50ba6184a455c58910763454450c5d50f99223e2d7849a8e5f079439787a2911b126c443c49707ef19741fb4883902a22f2397c79d0e5d21ee388882290f30b2c432c78510d51cbe0f481e50e5d217622f847890b317442ea8d0d0dde345241dc75b1a2520e62af857d0b06343c68685ed02ae1c448214793873a1e4c2c4483383321852412c75d1a29206e1d685ed02ae1c440ed8303103320243e048118afa1862400c68104551f6e2f9846e8fb3055c0908ee08f3b0e6c3ce47d78cfa42c23e9cd130eb63452271c4e302311f3e435878505a11f362f986148f5f06dc23f47a58f7621aa3d1c76916851e863af8b448f3b175c13445898b122cbc0f48b408e5f1cbc82b875f1aa91e6e17f81cf05011e662f780dd03b51e4e82b85e304ea1d223c6c4df0aa91e0e06490568eff33bc0f38b2a8efb085c180472f81922d02394c1490c311c3e2f8857d0c2919b622f84b08cd32c0c24d4665827a0bb2324c2ff039e0a22312c6c1197a3534603833d0de63f82311c6ef0de232d230ec5f5207116260f381e51a2115ce15582170f4e1fcc14144a5877e12922adc683080d0526152814887cf1b8c38342fb8bde055c1fe908103b5087617d84b082bf02ac0df414982920a8c0af84830ba20afc0d0c3b70be61d5489f867d0ab5050e0a1902a82bf135c26a821d02be18442ea83e7071a11f41a381a10d221afc80b8af10d5a2a52287c6ad16c10f9e1c684d507cd057e10e838d09aa057c1f3c3e708fb0edc1e743e7868e2b420afc21d071a0f9c25b84d70292135410e850f0c3a15cc2e587390d7e11f407f815e88fb30d46238c5318be3164588856308be17ac38883fd09b606a42c4415f8b960e24356815f08fa35b46a58a3d1aea15a41db85f30eaa0ff4752878f1d3d11f62e586ef0e7e22ec425847f08fa117c1f18d4682bf057c05a845f16862cb45ac8b5507c6158c2f5871107fa136c23c853110da21122b9cd731aae341c6338d7b1b02117c1f185630b8a17ac38883fd09b614c42b9886e8c3b135c26a8149043a0a8c28785f10c2a15f430e86230be218546ab8d07193e35ec1f18483076e)) (q (ReplayFast.packedGroup 6 0x744888db702a608dc71b8e0b0cb202140398e230a5e379a042c01d0a2a36fc32c89791b2a00ac0d881b3212a385c2388de3036e02043c490670f2a021405e8e4104aa32ca0a9c01d03f225e46ca89111b6e12dc2db85ab0156126c0d881ad0366054c84a8e1708e22574582802700920a546f141538056015c041878721aa40cc3c481f70b6e16ac055849b035a06bc039806f1c46372c1e986731e62100c0ab815316d22bcc0578772803b007471b421f852236e200ec9111b6e00742a48e00803b37d41358e1700ba25e46ca8235003901764bc8e851b2900764bc8d9500ae00ac4888db7035e020c3c3903321aa35040d7842d0886388c71986731e620174201821f05ea372c2938279003909ae4bc8d95005624446db842104d620bc2a487911c02015c11a808292f3244407b8db6922338946ca8911094e128c71f8e230cfe01b4841843b1c6d24467128d95096e16dc2d580ab093624440368e2312f2385c04682d31c6d25e62388413011a34f2488ce251b2a12dc2db85ab0156126c0d881ad0366244470b847114162d1a488c0ab06ea06c41b481ad036639e484a8911141609dc05a8978968f283c5a380271bc600f414ac1b71b7d0546149805311821cac03a8e231b960f4c25180810f121e1c86a829502a110de552867b0b6216d403c8521210641cc21b85569d0b106c2108e231d0738dc8b48e169c4b01f406a80ab096e040a6f3c8a91c7d299e0d681af14ce2ae40f28a7a976f06bc6f18e231b96073c2518bb69bb3002c0784db9836606bc03880f09b672fdc58381e516d936ae6fe827f1c7136666d889d5894e128c71248d7836206cc0d780090122024c0c08026813336ac6cc8dd91bce374c04c84a10cd6017c8a54181835e060446b4825835e20944ea472b80f21caa6d8c5b70b6216ac2da8db31b7212846d84e818b6216ac30b4e7d9c2a39f470f4d5b8c6218cc01344418cba01042208d5a9cff18fc31884d30d7939f620a8e2e93ab39fc0d789d1126a27544f081e71cf939fe0d681af121e23f448e8915120e07a473ec4bb1bb939ee34b90da9cf306c40d983d90082009a73bc4131c2936860d881b31b3a42546d04e498d26155a288c43d0a21368601580311b413676017802b1b39391e2088417104e387a70cc65d1c31144628883f09c8715e42064e198916021a6ffc1b1035e15140bf4dfb8cba10f46adc48b07e912460d881b30921353e0d78d418012378a69fc1b71bc1150e2a183249973176c1cc90ce99670b8c1074c81816a06f253ac4bb0b7e02d40de82c114e9312632e865b0a35311e34e85b882f305d40bc802698730f641ee849494eb16fc4554a278df21bf4323417b877617e40bd81e093eb18dc31587069393116c229867920e505a61dd816903b923b62fc816b03bd231e25688bd8f0221ca45dc5f902d60782131c3bb02ee077212fc26306a2097a458c5791a7d220e7f78e6f082e3ffa412c8f103d2232a0c0c8c703d223b2004c18100121da456542718b9609c4562418183022ad4004c181104a00242c481e9110522362f18c8091071da46a9485986fa2b5240ac5e3073e1d1a3ecc5e314e91e862f18c488b1334443b38d1288ff17dc3aa42c3826e3e1a07ec397196500260c088250b1200240f28c39070e03f42dd85d30baa342468a87390d5a0b0c42c873f144e22ca161c1e5187203f42dd85d31a12175468a85d11a1a18643568739016a0e1c0d584b71a1617bc22f847f108a213c42588170f7622ec0df84f3158903f607e87cd03ca30e42e683870356160c2be8d0d1a1e136c2f682c31a2a1ce435686ef0e7e27d445942c3987202d42e684671a261aac2f98c83188e12dc6528d0b093e117c16140fd83ca342426a810a80131e840c088250356162465c85d7176a350461c8ca50702353c68a89c90012343437a870f1a1e17b426d87d901fa342436d888c81fb34546528d0d0dea0e0456280fd11791f6639c84d51a12342c562845f110503f668a8d0d0e7206ac2f684db11622052004cbb5194a30e42eb81370b0606940e280fd007603cc3ec820d17da080c00449c98b8e172c68689c91a11353e82b80ff1905352626d88169a87175c30b4d41830232e46a085d7021535063b4875f1aae03fc82b4d3f826e1472446c5d70196223477240fd834a03f40e2488d826604dc4464c4787321d243a3865b0d7a1be431a86970eae1d441de872090730f043ab47a1830220946238839176a1e840f287d2976b175c8204839904a060462385d507320d0c2c48d3f03ca30e466d87cd1906160c41c8749096e1354686886f1a161a9468485c9108e2ed269fc181188e17546248cb98f462cba624c1351901311e0c088250b1231246234c858196415a641c5d50215312662481e50baa1f342ea81990f4632061cf902a891f0e7c247905698931754624839f20560664450448f891e42ca624cca5187217545978d13189212dc26a8d0b1a121aac2e680b508be11fc42787bb093e34342c187cc9893329461c85d50fb2343c62485c902421bcc2b284db0a0221ac3c282d117d9312630c85831a19311e0c087d30ed206043e98c458ebe355a4e4c13711bb032c0e247d98be215f430947a18f422cba205c6f10de635320c0c8250b1223742058181071a0e4c1c889c9188e30145a18cbb1aae0cf410186f10292) (ReplayFast.packedGroup 6 0x194c33d90a10a921a346d68411089a10ec2278e0313aa184c7028607145a0a8c46b40678022019c07b8dac80cf0044703803d011201a406a8df90b6e0dd40d6836f0b56040407d8e031b3e0254033829f1c1a09fc253899918422c5c73c80b5092e321a04ac1011c0606c40d982a1054a39ec706827f094e299c4cd8999011e009a044c0111c0e194c01e85b10b5637140e78101012a02240338411011a113c15280998c26016204ace0301aa37e41ba836f035e0a7c706827f094e2dfa033c0fb0202194c0448517088e434a02cc1ad11ae016402fc05f03ca07a448e405f920e079c4f04059835a06bc49a88fd03d6253a01ecde1007a460c6e9403d80223754119803c806f37c41198dfc802300440c7819b0b6216d402f80590ca610ec724803680b3017c008819b1bc238bc02c8e15035e024c0808009083e38aa02cc0590022063c0cd85b10b5606bc2208e79085e184c00480f7035e15c46e48db5039e252a02fc0590022017c049808f0922413202fc011012600446f0819b035e002473e84411c3e38bc20c8e2a80b3022c008403d80ae373a008c03d00220dd41b7806700d601b40348da91b86371c6e484751b9a0a7c13f84a9153500f601e80110b6e16c42d585b501f6016402f80991b920c6c04a85530f5a02dc225857b0107125c2088091010602e435e82a5104a235a05bc1af0012026e0808e2b1cee387a04ac011007a01646e480fb035e37fc717809b012a002408080411c56107c70a409b9b4638bc2db85b10b5610d421784970c2638ac70a84710c0e2b3a04cc1b1035e05f46e4405f836206bc0bf8dc880b3194c348868b0122124201ec011036206bc6e0806902fe05f418d803d1bc1015e01f8030807b1a442d885b50876113c2a9401180221a5c01dc5b106de1d5a008c059002216dc02085ab0076040424b8084803b194c35e401180b200ec01e80410b6e16c42d58101012203dc1528497002218ac35c86170d220d3c1a68cb90b26015c341801c80af05341b7837306561a1c02b401180b200f401f836906e6004432d90f680230da41b986b921ee00440098a27069d01662db85ab020203dc02c809501f612440418099016e125c05c86bd05421a2c0d981b1012a12442db85ab016e125c11680bd004e16c402f84390135017e248822d0b56025420885b12212017c30b88d6817b10442d885ab07b6442402f8a67104a36c430989d5089e38aa05cc1b10366356a05bc5b10b56111c2228e790137184c0c08de0813306bc15182a522ba02148698e79085e44247158de11b6a073c4ea8940810b0da42d586bf0d7a196c3a34083836206cc31f8641004d017e04c8ddc80b301b407b8101011a1a440d78e2b1bc236d40e78e1f094629ea02bc5b1029a16d42ae81af1c56387c6da8de11c7a128c23140398cfa1b3a00ec5b50b5614742d8814d0aaa36f470a8e1f003a38ba018c26f1961007629584f715bd000600e80011c5a00c46ca844d1c6d00c600e80011c5a017c02b8e17003a1044018878920ce1e1c86a80831c4601f4719845722f23c3c72088a31c8900c60418e2300b2015c70b80311bea00e400e84110101020e00e8001010638b2018c01d000238b40188e23010710cc71b4031803a000471680311c66017e2248e36806300c401f8d9500b200a400e8411010200c400e803f07f6015c2af84570cb236543c390d51e1e1b7472240318062126400e8e37000238b42248e330062015c2da85ab0a3a19641b4821305c6382c3968e450dc21d243804031800238b400e8e37089a36542198e2300b2015c70b8031089238cc20890e91c81015e0008e2d003a10fc71b401d800238b402b8d4f00be36dc03980670039017e6a78057000238b402f8dcb00d201dc00ecd951c46107400e8e3680bf0004716805f0202365202fc083029a015c06a807d00f6017c74140839a9e017c70b805700f201ac7118d95083a38dc71986570cf6436202fc1af1a82017c6ca84170062108c71b8e231c66020c02b801b0016016c7008df5046a015c03b8dcb0036002c02d8e010f1e000c3388884810719e4853405f80020404716405780ae38da02ec6610a21015e0008e2d020236548448e23035e378c004841d003b19347194001803a369407d800100ae45a471b405780ba36dc6ca805300ae37d40178e230946106c02f8e0b0a5a19ac339866f1c7e380472282930515017e6ca8e23083601746db84a300ae37d401781af0472439433586731c7e38041498b6b17b2035c0a8405b836206cc0fd8079004d000600e8da501f6365471b80010106382a000c05d1b6e385c02d8e230826017c02b8df50ca212dc2d585b7092a00746d281ad036608e400080851b7e095402180d28107378c02e8db700b6388c25185b1096e015c6fa85ab0c2e182c6078bb7046a2a94700405b80ae37d470b865100720f4425b85ab0b6e125402e8db703ea00746d28d85034e06b40d980fb1b2a108402980b9010602143c4878b04aa419c84687cb01a6016c1f48209008611b423483811b7e13c415d8121023e1dcc04d8de3016e09840e987e103de17fc40b40b980ae37d411a82391c0238dc21b8e0a810b194401c90eb040d017600e80f51b49015e00e8da5096e09b402285b7035a16ac0d980d30172125200ec9111b6e017400e821f1c0100764bc8d9500ae))) (q (q (ReplayFast.packedGroup 6 0x10be82490b0885b1da46c1440d983a085c64e440383260782200c5a5111d0fa60b3887086eb1aa4121825c82c3058427143738af2137c890435b951234c21aac5470b190c3610b8f3c860f2164182c7e70f6d0a061ad828085f701d411642e38bf640e216dc12f027e009a169c81f058b1f140ec8d6e857718ac87842b186e20d9c175429585621baa148c2eb05da0124108428394922934323427f8d52312a136c1d9075e2e1a135c8b50e7d074e38d81d284d30ac41bb421f8c5e18ac390418f831e0bc210ac04707f108263ad8d36840f01ac11441f786b60a0a0f7c5fb07861d620eac6cd0c8d074e38b86468123177404841b38d96038a0d8c3bb06ed04961cb8124834f055c2f681d6831f0dc413b4185903a1fa20c0c3ad05f502e604d80b882ff0e1c53a40598bca01620bec4df1161057608a830c82a70e1c04c4055871601520a8c39308f9050e1c48ac4824f0e6c13441258bba050a091c3db0f1d047e1da8fa682270e440e3402f85b600ba014c6610051041e1c981d481af111c169407980f2224205ec04d042902ee1db90bd0f521d5205cc5fb218e458481c80b78cfa1c8204dc3b5117502662e68c80812f17343898c80812b17d42c18614812340ac0e4809f028102262f98184810b032407e408381960b0a033d0bb03ad015e00483c300ad01662b0904280af40bc00440558b9e06f2022c5e1039100f635b90b2806f0c1c1aa8304806317ac26d88c70a6500be08987968053012c28c401d8cfe1b3a008c001012a000400e8011006e00bc32f803104de01240228cb30052013410782b91b2638bc6de8da31c76385427b864f017620ac3d58d3f024d00be0088d93003a004402d8e2f007a01e470f841d00e236d46f8802f0246022471c403d803a00dc008805b007a37246f8802f1c5e01542d885b50a4238f42ab80570f0e0204208841d1122387a02bd0d51e1e41c470f403d836216c42da81af00ea0c7c18b85410aa6061a01bc01d1c5e1cd4703401d802216dc2d5805700b200dc32f803104de01140268497003a00f410f8066807b00f46c9406780ae00dc01880450022040a01bc01100b2019c01b91831c0d00de008805900ce460c01b406780ce362c6c682331b1d01662d8836f0122021413a8059001600c402b80110106016a042c059001600c402b8011010a119c04a805b00f201c40448d931c7236d470f8e2b0952106c092883510be1b5426740958b620dbc048c65308ea023636e8758810b0164005803100ae00440d681b301a6020c02d86530039020e038810280b3015c0d883690b5606cc0428059006209bc84a8cb301061d1c35f401d812e007202cc08500ae00440d981af00b21a4434584430c6a124404186bd054209d4078810280b3015c008805b011a08b439584910022016c10f810300b2011c22a408d80ae004402d821f010a0a84046863509221af4063810280b300442008058811b004402d8057043e07ec0d881b3011a0f64013804702050236008805b03f6015c0d881b3011a009c1ed845500b10236008805b22ce0bd455382a1054609e44608057043e02141b485ab0052020c35e86bf0c7a1d1c32580590822115483985270afe02346f08dc900aa02043c387d5000e05740838da6811b36446c48d871b2e129c533408580ae0044315862d0cba194c32f80b90106021402dc05b1b25020e2db85ab018e125a02ccd930122378202bc083011a015c22484d300b2016c04a862b0c5a021611682a10109025604680570892020c02c805b002200dc70384d3087a03fc1b485ab01320a8411686370c6a124404a86b88133023402b84490106016402d8011006e381c0fd84d3087a03fc0d883690b5606cc73f86bd0d7e009c31e8095809e192c3a3405980ae134c21884490822023404180f901fe197c13780871b4236d470f81231c71015e046808301f203fc02b865f006209bc024864d1bc206bc00481b3036242541ba81ad06de16ac2da8e151b4636f46da8e47082e06dc70f80591c0e32cc89d85231c7636ac14f84fb1631015e046808301f203fc1b481ad06e606bc326805b1bc223040048e3900ae0244245865d0a22012c1788df11b4636f46da913b1c7606dc1628e1f09522c92048c1af0012016c70a913b082e387a02bc05b03f606c40d980271bf60f6c02b408d8106002c0188dfb011a19340d7805b1bc201e402b8008811b020c07f800b0062367407c8411089210c402d8e1f011238e40918db481131a041499108810700443268d92807b00f4703406780ce08e411b8de880cf37e411a8dec80b737f411a8df080b30dbc1b9832d046e37f434382cd00f21f442a1840c80af387c20b8e14807b08dc6fe40379b2608e46f84011835e00f402c8009006e07ec0358e7900ae0044343809a8023004401b806b00b200f40d7800900ae016c0fd8e7922ce026c035836f06e602dc838405b83f601ac73c907f1cf9015e33d904c806f016403380570d2200da02cc06700ae00f42d885ab00b200dc2268447089e184c2db85ab01f6024c046808280b3016c0358411007a016404485b10b56040404c408986de0da400883ce80b32bdc10f809500d6104402c844b089e161c5338d991c55019e01e801100ce0224703405b87b6024402d40b78a8a150a04ac06b05460244248822c81132bdc03585b10b56) (ReplayFast.packedGroup 6 0x321c6668415083e3ffa666c3db07b23fac20c8fee9873040461c497992f223c2659cc3907b60f646439003020240342098ff298730f641ed8c390cb2321e2088bb68cb3196420e84231fd5320620a8e6a942f18fc31c86310c860a0c50b86a714a530e620886390c6230e43448e70987318c431c841107b6320420a8c38990318c431c841107b21a247354c398d1239b2610c6ef1ec5301e2e98c3897b30f6c1ec8f4f08263d525dbc6390c621a223dac7b510ce13fa5c3cb87141e13245184b878976130c50e4b7f8be641225bec1e714d50c465a58bb103ca347a185c31106152dae31586350d792da62fa86148ccb1bfc33246138ba2184a463c8c71b652d8e2ea8b468a8b15140704b4787261d1a592c62f09d12c6672b85b8828f051c4ca814a962f0e440e144f181ba13c22a7c5f5076a0782040c54f0ab500ae0158080960b3cac79e82351ca52bce25286ce8f171e2c66a4adf80f20c82562c2331cb92a9e5688a95016a29aa2ecc5d91cb6399c1198e608bb3176411c82371ee117667be82351f85146e2ec851a954b1aac5ea485790ae183254dc3930e89199615683430cc929d61e0875294cf3d5c7a98a0b8cf2101a071c6af01c5275635986fb0e95133e2f684ce90570eb4415499b8722442a0b0c12d02c106ce12881b2812b174404a4573875615ca4ccc38116f91ff603b87fc92f3232c0f388c4926b1bbc7e248b1870e06f202fc5fd00bd082e10588b091fb005400580d2911707ec44540df8256037a02fc05f126a07ac47e4493808e0fd210ac4930429257618f8552809b01341f9494f8cb239c24a5c387037525061cc874a9223178c3a549079dfa06dc75041b1835e06c244ac37f037919667f984172005037e27380de85d722541f88def0cc20bba0c7c6550cb20baa026c04d031d025e1c3809691af0e64513874a8a1b177c24a42af8bc21252063c0c7004d037e15780de89c3143427043b383de0f0c1d981e0918f231c0f481eb15e5231e5b281e7160122fe32e83f0842b197410a487190e20cfc19a8b62916304e4027477b855a1dea44fc19f05c2068a448c891113e08cc11c8e5e913f3f0411a8e6491233dec7b782371cb1223e7d78e71046a3f320c7c395008e012c0c748858c6e18ac380404581960112438cb65066e2e3a3bec3ab0ef9217e2e085bf0b7a3582138c6ad071209c241ac6430c721c82093c5dd024d20be00b800b029520ae2f6815703b5026605a86ab013120961c18203048620661d582171bd615ca3f2ce97036e3bca3eacf2b03e63d1a397c8150e5e1f623e8c7e304b919263f688050c911f2e38583128f5b16ac60380108f57176c86087468d6b1bcc35a47a9835a178c21747898ed22782335c6cd0e4114ae295866b19ad14ae378878882fb17740be447d872211f208ac11506ed0c761e181ad073e41442954115863a0452132d1610722442c1e185fb03c20c6c44990c7035a04541bb80a504ca454c0e147978bee1d5a3cac2b706ed1e4614e87f30e851ba61db8393088a19543298744822b045437482b68c4f0eb4313446b8706172423541f7842e0cdc0fb877c8f1f06a40d58afa819f178409980ce8f17306c1018c628f131bbc6664773853a1fcc3a2437b86f60b2a067c0cf03891cd643685328dbb136c1f184fc8dab090c1c087768aff0e1439f42bd8fc61ddc15e825c84ff09fc6b48c650d56360a13fc57f0d4e09fa2bfc57f18c51ade33087068d6b0e0c12b864a8d0f1c4464a46858d621ad40e9446d878606bc82887490d6211b2335c6f31af1112e225866b1955112e19d833319c900f61ce803c84af0484225406384ae018a1b0c7e506c119ce55f86718ed22bb2219c3bd086519be09086f3059519ae19a8ca0860b0cec1e4409995aa0c1404c46638d4a1aac8598c8885370ddc052c29b01491946863916106af40b401c42898eb63352142c28906ae0a12326c5430b664312164c7fb0591192e1c185c9024206ea0d3c3ad034d189e0ab85ed060620640eb444ba0b20b2a02ac5cf0716112c02a46078ed22932172c39905ca0f3a2ffc37d04b9075636581d485230e64148874a85db0bb402482ea8b6f0e6437f85db0e9516764498297218d0ba60c4803f8a4200fc1744593871a16361a083ce8aff1ab46b345778cb2195417745618c7a18d4390454387d641d22a0c81905fd14861748521042114be3f5889e8a5b137c2bb85d907d6146a0bbc17702e6009a104c42d0411029605286268a57178c0d687d908da1a5c863452185d2198c1764209841234e228ec38904c21466889873e83630ab40d844f1848613c228bca891afd14562e586a70e7d0a46175865f0521096e121825a8a2312c42ce853489ef0ed481744f18d8a09b2267c71109b615940ab853488971eec22544a7889a08c41924437886e3d1a251c5fb2091111e33a844689331c44033c4db0bda019a172c88d05ca2052248c16d0f5d11b68b090c70bf619f42174469872a1bf435a874488c717dc41c444d855a0c82225c8bf0e7d11260f0806f205d0236454808c888f19dc3ac40718d0a01c411644458d1622a433b8752887f13a42dc443b887608e411b8f28887739441198e4e886f3d0c11b8e5483c719dc0f1406980d2060a21ac80104561d4a035c06b22cd10362068d0488671c743ac44318d9a42aa216c75f0859)) (q (ReplayFast.packedGroup 6 0xf6c26b8c8280430f6c3b1802087b7004c6a043d98eae1d441de88348043004c01088c486ab0ef43ab415d945a004e152801281a3100c885405b8bf642f2012c3412135008602f90c68027004c1ee88f4803705741bb40138036009400980210546222c06881010c6208441aa814500be0edc3ab84450b62016c50b892b12cd016e01286431122016c1a28347056e0f7a079c3b70ea5034606880f30c3e18e431883db07b203ec345845487bb0d5452140f381e625cc068861f098a0f641ee84950d4a02ac1aa8145126e242c2e18387094606f43db87e715aa0a8c4cb44a389460022262c0f301a20d540a285df12c503ce0798bb7098a24d2079c0d10c3e03cc49b8c390c7218c4009868d225e13144e0850d0995187e1ee83d9092e294c189450d80be0f6c8088fff09523b4a265c355028a24540f3894501ee20a2262c355028a12fc2658a3081a30d540a284c501a2131431c86310d1e18fc31886bd201e14342628bb68a1b1314286893512e627cc3558a048a1b0f647f786b9000a187c4bb84770a191ae63188013042113163188013098a1ae410880048d7334f431f86310d7a131480784c507b20f6c69e845500be404430f86d11311187e12c850d81f63a82262c355170e05121efc3cb079a0a8c4d8435580be120a157c0ff0c2d09d607b810481a3034450784c513f5034625d84bf13e5017e6bc805f0c3e28e413a84b70c7218c464180d10dae1a2c7af42758c7218c41098a050d122f62109c58711e9017e30f8a390c7e18e402f8af3096e320c06887631d022dfc2e8821311ea24a43b188c5096e301c64186310026190c01088f911c623a435382a50dde034c46780b50e023aa2109c4b71d022dfc2e88c8301a2301c2f987630c86161c0048213076e0b1c3aa8d5b071e09d44918a591312287451e8ac9136d09d6263875b1445084e10984c7121e24fc0f289d08427248c4f381e512a9034631f86310d72174c13a405f8c3e28e431f863101a20abc1aa821300bd0d560d785fb078607841ef835480bf051402f8979142e1eb447f42af828a12dc1ee83d90a1a2e1a068c1450c3e12dc31f86310f120abc35d80d10d711e260a2861f096e18e431883db07b228244bc898309961a2c4f08008855f187c25b83dd07b20abc5c3461f9472232c5268cb31412187c6a086390c621d8c2f98d4f118a161c344896b0ba618443c4900e92d7004c010896b0c2e1354069461f9966232c51c801307ba0f640108d790ec6353c4c780d309aa187a6a7c5d51a9e0da43a44d79949a3502659c8cb0c7e18c435d86bd149a350426a8c8294a718fc3188a530d79263e31f86310d7617cc4b585d30c221e247ac496b8c7e18c435d83dd07b2412424e80010f1332cc52c898f0d56288a1aad1610bf61e241aa492b8ec225aa47fc8ff03ce24aa6adc57d00ca44fa6a7c5d516fd3506516814493df1d6c3b489ee919718fc31c82a10d9d0f7e1ee83d907be088c27088ca81330e1c04c40d187ba0f642f080d1092d294e2ef86ba949b18fc31c82a30d9d282631f86391411290e3b38144947311440a2863f0c721b3c3b582a31a9d28b63b58d40942f009432183b707260a8c4ca8065056e26c2504c59d0d9d27065ec8f56936318fc0108377054a094a3cac2530f29267e35286d8930725540f3892292c728143b08a08926b0f6c1ec8882923b0ff425544a3835e128a478c1d90f7b1ef430648ab815622c23c4d039142e4582303c5c90abb1bcc82345018c961e94280426d84860374136444d867a3caa0a2c145123a18fc3188d790fb2084e3c1821285d312f44554213990a1af20a2ca4d0f12190c31886390c7e0a0c6ad8a5307260a8c4cf82e913620e0c0da81a90c0e00940098a2d0d9e1b1415289630426260c10182431bee3bc42b9814500ca2702174c9631b0e23c41c6863900360d1c151822d0aba0ab41d8844d1b0a0a94174455d803618e4151822d133e0d1c51c863113820cdc10b8a430aba05445298803126915761ed83df0bee36142a981910ab9290e4e086390c86290c39087111f8d361e6ad8cb914a5361631c86310036004c151822d054a1a2c10888908c0f181c4784d799ab6294a0e5c39f0395285e31c86430e4222ee1e188ba93c3024c22a48dd8bc22372465c5db0a45181e465860713c1280e20b8e548c4f0aac19987110c4d232e6ad8a530726285c48e86310c72232c08d8d791362048451c85850af2280c34486430c72290c1ed806513821c84516871107fa40226bcc0130a41356e32186310c7218fc3ad82828a430e341a3899506d60a942904a178c6218e431f811b00360f640898391162e28e4446902b0156294c2dd85e10d72285c03289c101920a8c4c1896322ce267c12182170a3a13ec7e548cb9872280c31c863107b60f64049868b08ad231646288ca960b41a43d8443b88762c1213ac63f0c620f741ec8495092e09d435d4d4f88a227846a0c76713cd236e1d48096918b236c0f288c49a7f16c430a445188a234f631c86310d1524ee5b480088ec706b42eb8b7e88a324ec1ed83d90ec6135c228476391421d8a666caf3218d1d8e61c8a05139a1d8c5044cb399662874356898899671a9c35489769277186461c84d7140a03e415182a513f6047c4cb89731276002427849298eb624a2643c5f10aa930e661c8cb307b6) (ReplayFast.packedGroup 6 0xf541eb881290c30f6443080a8911704a41ec448b891622fa3d6c3b70726177c3d6424f849e02a241ac783190a2dac3ec4019803225da3d6c0190f591f5e00c88348f5300644454793803223d23bdc01911f11d0600c87928e07006446746eb803223a2321c0190c851aee00c87d68d0b006434246b980321ae2021c01900850f6600c83d88183006406040138032004a30fc0190c3d144e00c851285b7006416d464580321ea2286c0190a1905de00c817687d300641f441d5803207520e9c01903a510be00c842e8123006404840bb803202ea0bcc01902f104ee00c813a89a30064268414180320502265c0190995128e00c84a2892b006424a445180321142205c0190815009e00c80268c831c0c3a3463b86ca1d043754633838607141b1849b8b4a078221dc3990ef507f62c1872883f717d46a141f99f6a03c67e782351ce5008e1cc8706803f0e5c02240198046190431d8633003207e400f864505460a9436786bb090642f4863892b0b4a16bc2d885f701e207f41c683cd122a07ec08080fb020a126c10189a7134a26cc498896b132107ee31986410d7607ec0fc8901087524564b4895f0ec22592183c0b5060e054a480c5d9124a24544c58985125a25fc35381e712da25d449b8900922b2494494891512a207a40f389e3126e247a48ac6a912ae26240f389eb126e2452492c9251491262652781e912ad25fe49681e912fd260e77585b8887f0f0421f49798212012411e4977827641ea4aec2cd12b92006400822b0ea1168e2e5845f0b4525ce0058408890f028c2438e56851b06b42fb84df051a05f2488c39f12211a360ef81dd0b4a1a320c1c00f0016060a4adc75b17f112661d684988c0f0484303490f883a3202012c3b1004919961cc86649217177c4ea43e787ce2cb2324c3af0c910af61c082bc83ef0eac0fb404d917e01321bac38906e90ece2fd83b291ff0cb4448446d873a11b247cc5f72156038c3eb48f58bee1f5c3aa48c58ece2c22445c5f7106b0e4c1db87ad911642f23c9d143106a224a0ffc57d0e5107f60fe81ff1189191632288f90eb627aa322c8f913c50a0e26b85870c31008e141802313c60edc141802313c60e4c0fe81ff06ee1eb44b240238ece0a0c01181fd03fe27741c983b706ee1eb44af40238c8218cc00f85d50c8a17cc64188a10c72243c3c984650a7a008c3a3890b0e8519162ea82830c8218cc2d883690c721d2435e86a500220a944ad42838c8218ec31986450ed21dac14185d50be6320c4508973121e254447a836f077a1e4c29e872091eb18ec31984d70d12175431c801f0c8211940fe81ff11fe23d40f28de106ee1e4c1ce853d0d7a008c3a149738c8218ec666437b8d4a1f62197c32f05560dea21fc5f30ead09ee274827a8047008c322861509c210fa4b5c0dd0d8a12f476a496786fe17340dd49638b5634fa4aac4db013d251636282f8927f03e430c49358af6186224cc157093123e63af88f88397178c0e5492b931625fc3b08984925324a452a86ab143d24a635686a91431249652786a912fd243e320863b0eaa243c3a846698ba619a2491ce551e8608d479a4915924a1aa4480490f87821b3a3c9c641003e183c3c9490b873a1af247fc1ad073e414247cc76914a923d63b4891e91d3074c85147278e321d8a336c4bd0cd91c963938fdb0e4a3f92393c7270e5a4072471c3b50bea11242a7811f035e0e4c08383cf04ce006a46bc15706661c441d6903c8933159424c48cf802a002c46748818e72171c40944b38bea18e21dfc3fd0965038e12880e281df0efc07781dc87cf0f9c68188810c471dac67343e79566175c4408ce7035a2ed446b875f1a0e17cc82b87d9102a18e4311865b07cd235e2c186b6919f17d41f480eb03bd232e32a88029103220440a87d9072206b44469057005e0a8c05088c5876e0dda445c6850ea92206683875d07fe340a41ac0e70025010e1c885d701ca010c81548318eba341a3ebc7190e2a102a021c54f0086047a2bfc2bd0afd1eae2f983b70ea91e261f184788ec717dc3a8474b8baa1852368c3990e8d1ae62f985d50eaa1a143ab46b78bae1f3204fc5c9013d140626b8618813f04842804043813e010c009468fa05e1a361b181c88d0b19f43a4869708a1191e03984088c871a5c33f840a8c7f0c4c05e80048c73174c26a86168c631dec3904047808e08541fc86610e95188e34c80a308c901463a990a3076e0d22009c01300a1187e00988d68a27004c3d542db80260b6a286c0130d0905de009817687d3004c1f441d5802607520e9c01303a5024600980908177004c05d4179802605e209dc013027513460098a268283004c0a044cb80261f5a262c01321e9128e00990c0892b004c4404451802642c2205c0130c8d009e009802687bf01b441843dd8a260634268423180820fca114c231064a08a21edc3db07ba30a43538c2c87bb1ab43548cc287b7331461786ab19b105160a28a9284bf102c3118cbc818f080c12f40c18026030406343d98026030c7d44213842a1adc3a5414594de079c52f401380260f6a02fc3430139004e22880130afa017c0a2415d90ce21220a2c5f307b100862f987508027004c1098021139a1da4502402182ba05142288639042618c4344802113823784308860f2091084e1ed845100260f744f7821287bb))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3424544038ba628342638a2e87670abc50984b9145107460d4890d097225b206cc1d113a607441d9893301b227b464184b704460abc4ec81fb1396158c20180dd13260f0421f80db0d861c342c94403855e07444ec83b3126617b406c89ed190612dc11181fb1396158c1eb83d307aa12b40c088551376418c44a80888767074406c89ed190612dc11182af13b207ec4e5856307a60f548a28893029a035401889d281b3074446c822303f613ac1e9873b076606a40d5890512662ed406c89a30dea1b0471343b38446171c39c81d1055e27640fd89cb0ac6100c4999145029a0ecc2c0440384460abc0e889d903f6272c2b185ed11f10ece2f589d28447074411188d9044607443bf89d68447088c1d984028a07205c41e84268767174415785f3092a1eac38686170c2a157c2c183b3035623ac46188f70bda173c39c848a8767120c36182af03f6140c4ff8949023e035451483b30291140e25b87ab0e1a120c36185030b270f5c1e983d50bd612ac45e85308a071eac386894303f60f5c1e9854f029a14dc439884313f212dc4c4448b87ae0f4c3644403892a1eac3868223122e21f41db81a909160b1c4d58a3f0e7207ec4fe82af146a0f5c1e986c10ad21bc420189470bda1b22201c2af146a07ec4fe85690be60f4c06c861d200a26f420183331fa9122e24a8a3f03f60abc2c7875b12e9088e15781fb044618942c786b684471adc2eb810b0c1e175c41b81c1035a120c2438222888f0ec42c942af92fa0abc223857d0abe140c24588f712ae218c15188cd0fda201424187ab15122344361870d03ee2352493c3b10b19140e22385750afa239a245c5030be21754245897e91c30a944c64503888e17c431c857d11c10abe2f88503130a0abc25b85f11a85140e15784b70be2350c15781fb121212e448942af888e15d42af81fb0a060abc48b890912fe249c4348843131105762e2847b02ba13fa157c97d0382175c2f882ae93130f441e984268a07111c2af81fb07a20f4c2818869108626244c5842713e1262e49b897c931317c44c245038be2140c4c2c6391219140e4be84470aea140c49b8a108a0725f42eb88370236111c2af83d107ae13fc28185c70dda2d8c49b8a20924f23d4493497f8b8a25f4223855f07a20f5c1ea810716c61a94376850891eb0f441eb88f4891712dc30b405d891601743a1497d888e15f40e888d892ef1d6c0a4446188c2102a496ca1102262382223c1d112ea111c450875b13d9111e4ba85f103f6120c24a83b70d860afc30c84b70eb60f4c1ea8a33147e281c2b7892d088e20f406c906912b217bc25549758e5207444f2496d8352244a2c0c3d707a616024b5c5d316d1233e379850283a325940e887691435195e46781d6888f0f441e990031fd2195c223868887670f4c1ea84c1125a12bc834883c81b3224c06c83b292d3039c0a088dc92cb17cc31c495f8bd627e2496c3d107a61304213490389c21d0a46fc157034e233e85c85328d07101c204862b00160fd20e8c76903a2228448142f38aaa1a0c17948958e1a14c2364c8cf0d91074644a8c83096e074244ac7691205074646f8769124217344968a450abe0f441eb83d307aa257c4e184cb0112261c38680b508f62114427886d0f7614dc2988895029a07448a2895292bf1da446f8921125a29144798583147613a44a9892b83ca126246fc8df0b0624aa46fc5d7125a1da423381fb0b1e2ed4481839f102a1e7446f49518ee220fa496c57d12571da447944cd899a13fa284c47902ba13f2274d0c722c219f45798697218e1a7431e83c3228a45842fa81af0baa228462387432096151c28484e886df0dbc1b486b891730f0435c41fb917207ea492c4d7126907ee26b81fb1906240e3af8a5691731da40fd409f8de6027a43ec5cf0b9228fa2c0c8cf10de14ca0fdc8b910fa135c48185cf0e7216042fa81fb0e0a153c0a681a907ae0f4c51287ab0c3224d4386855f146a14dc2f5892c9173135c45c855f0c3122e626b89030dde21f42e4858103f60f441eb84fd126a22e2481c95103f522e643388b910c621b42a7814d0bea0f5c1e98639054a240c29b870d22c1240e509814312f9160643e81a90b02135c48189590be61c1430c8935128e157c4a488f90bd6250a481c49503f521f60fd858110fa240c24a89589207010c492892690fb07ec1e883d710fa010c2fa863909ae1864152890d1256157c48185cb0d5a1bbc1c488fba1c21cfa43ec1fb0b020ffc47d41fb8b0224cc26b81fb09ae160449985f510fa24a44f6487d89ae160449985f50e0a275c2e481a913a618642af857b10fa17ac4ec49578b9e0f441eb86ef09f9254624a86190b0e23da498c77109fd24b6467886e9257010c2fa8705122d07ee0fd89049253175430b4925872617541da854f0bea0f3c30a81930af6238a48fc39f0d71245646c89d714c6241216ec2dd08f5240635b891291a7024c0cf405f877a017a2c0c5010abe15ec2c0858711a523e62e3887c91eb1bbc2e384fc91d30ef435c487d87a20f5c1ea87390dde13d627a887c91a70f5c1e988eb11ce17b4469886f0a62133c386808911a9234e0d583d707aa220447b88d30b8a17244708c851185234e1ea83d7110223dc2ea877107a213f437686f30da2234a283c38d21f1140e28185970a0d0f7e34183de919f) (q (ReplayFast.packedGroup 6 0xf441eb83d5010a294450a894d13021ce40d585ed0d5a205c4228480810b02ac1eb83d50bca02140d581fb0e721d9440b88450d9103260b1816d07b10216111895880e7058444083e903b900c62c983b300e600c404281d101920c744a340c9911a415c08d80ab07a20f5c27f886910960c7449e887f1285021606c88c3146e171450a403181b200c42dd85950b36217c82083dd14a100c60188133025203240428958819300c4094813302360f441eb83d501fa13fc434886b10961e1409a80ab019203bc49e84eb125d03be06480bf0156036444083e91052088c36480ef142904d609a81290266046c06c875d129a26bc0b482590dea26fc0c5832f1336277a12cc8810d1903f64a380859102224a018c0d9006228dc51f8947010a2c5c3b289d6810b030c05f8085044500c606c803114a228544a680fd018602fc077808513bd03f606c83d107ae03f40e189af07361bd44c0815d89fa437c0a140ef81b20f441ea80ab018602fc06483e9130203bc356899d0902061442c403182ba09644ac8a210062030c05f887c80630f4c1ea81c5038618cc2d28363029a40bc06a8a33097600c212cc5e507ae0f4c11180fd04b221bc299814d0c66218212cc3d107ae1dc427e86f50eca268a111c0c3017e21f4430415d87a20f5458b80ab018602fc064808512b224bc49e86ad0902212443388f4810b0fa411140738b260ecc1e883d707a606ac2f6808509ea230c3a0873506f601cc510815d162e02ac12c853310de211c43f8a3284b32c5c0a68157138a0d1407d819c82bb0f441eb83d5023604d427f84cd137221a4435835306ba212c3c285210de6057423c8259059d01ce27a88c307a20f5c82b888d008e046c44584ff00e6218a1bdc7410766164c27a88c3010a0f441ea8a3f125a415c44680470156222c039884506f501ce2f681ab07ae0f4c1ea886d102e01cc2994735810a1cd451f878312f51cd627a88c3010a17b40d583d107ae0f4c4709057111a011c08d888b09fe1334039873510c51d061d9859309ea230c04285ed03560f441e98741119a0e6c0648783038628fc4f6811b026607a441b84cc919b06ac1e8896f131a25ec0f4888d008e046c6eb84cc918716f42df8a108e83164c1d984f5010a17b43a0884510c622244618a2113da07a4290860c91870f441eb83d520ae2234055811b09fe28441bdc37b09011d0627a80850bda06ac1e883d707a60f5443688170a66230c3a089cf144207a40238dd691870f441e9905713da07a46eb8ddb1bbe366c34a842b1ba222fc12c8de48e830f441e980c30e8222344f681e9106f375c6ed8ddf08560fca3a0c0ab0236222c03980470a42057451f4521897628ca039c3d107a601ca27ac0850bda06ac06c83d107ae0f4c1ea8a51146e285482b888d008e1714445811b09fe218c43688170a6601ce6eb8e11039e01cc6d740858bda06ac06c83d107ae0f5439c84f5208204d407e80850b7602ac0618817108a14843648765130213ac50a46c987a20f544b784eb139d13d639d87390bda06ac1eb83d507ba217c41b88170b02218c0ab88f5072201944de43dd81b228dc27a89ae8767164c06c85e1010624dc06590410392415c46e80cf06ca0d8c09481670766253452886c9146e26bc0d584f487670f74430874082cf07241b1888103ba1a3c0b383b307d12206075888082d305a4131888181ce009a3a0c74112b10f762f2811b0a4e0f441e981ab106e28fc4f684cd03d2375c6ed8ddf10a210ac1ee819915be271241bc1ab0eca20da43ec3e9228921863b2893290a30f5c1e988de906f275c27a89a28d9303642f58a2a89eb1ce41e883d707aa171c37a84f48c4b1dac3b389e4899b0f441eb83d50b7a13322c9c0d911de1d9c47943bb87a60f5425588510c1905ce13183bb0bba077481781730b5e0f6443083f884c703ac13145378ece254a275c6ad090112be2ed87d6893717ec3d644038ece24821fcc1411f0d0ece2d78860855f03ac4b44047873e178c02381cb009600a41fc865d1221088e1da849b106d07ee3b589ec806f085c01b41d181b20c744a640d981b2088c27582af03f60ecc0e889190c4a100a0aec3d107ae0f540ae41d1895e074406c822309d60abc0fd84830f561b0c38685930a6e1b24312c6250b1d1b2606c84830d86074425787ab0e1a164c1d989128a6f0ecc48044af8766088c0fd855f0806158c35b890888070ecc15786b712310ece11182af03f60ecc4ff856f076612bc11185c907a20f5c4988402895f036411182af024223ac16389ac8807100c1d982af01b2120c36181d110a628a41e983d5095e17bc06a88931291100e1d982af01b2125452384830d8606a40e8822307ae0f4c1ea888110a612ac51443b38766100c2f682230b9206a406c83d107ae0f4c24a87ab0e1a14c4245886f0e721dc447b84ff058e04844dc44038aca088a1d9c22303f60ecc49c856508050ece11181d101b2158c1d9840381b2047c06a822307a607441ea854f029a00c42e483d107ae1eac386853710de1dc427f812111ca0b1c4d443b389061eac361870d0b26250a0e8c4b703a216ec08541d1855e07ec0e889ff096e18642af80d9092a1eac0858a070e1a175c39c89090352257c24541d1896e042c2eb85d303a2175425b86190abe03641d984030bd612e451087ab0e72) (ReplayFast.packedGroup 6 0x1d5a019c39d007a0fc445f86610e8900c633083f0805f028c09a802f00621d9c01981e7076e254c47985fb22c216741ab4033805e1d9c0198a2f03a204d42fd84af010a028c3618031005e170c2f380470775021609a802f02ce026c042404783a204d424d802f0976286a019c0330a6e00ba019c135076e00bc3b380a30d8604bc01987930d9628bc02389a0806700bc3b38a45005e17a43b3856710a200cc38689c30146074409a83b70eaa16944198697168e16c401785670bd20e4c09780310b8606a405d8581029a05a432084c503aa05fc1934169814604d41b8818a8177074409a8833005e159c0518393025e0f4c1ac80bb0c821b940b4814d03170cac192829902ff0d1405186c311a2011c4724169805e17a41eb83d30cad02ee34b840b0c8619d47104033805e17a42b38851026a0edc3b380a303a20e4c09780310b8606a424589c302d21d340e987170d0a12bc05d869f0b5600cc54d416987a20f4c71a8e1d1c5219fc2158406814704bc09a802f006205a41db805b01e61e4c375870d0ece254c52289c303ce028a0b4c031005e05a40f381d1026a42f402d80f302a217dc46483450ac105a60e88135005e42f407985a50bee1584419850d0d4a1abc3b3802f0062286c517817f130d011e017803103ce00bc2f383d307aa011a097c1350c5618b409781d10726144a097c02f025e15b43b38a3a825f074409a818b006200bc2e183d107aa1d9c0b481cb168e2a6c2d286a5217a11e4361884520d204ba0e5c62d03a218ac09a83930a2600bc3b38a3b006206a41e884d10cc226d40e581210c0213346dd815111e6066470941d1805e1d743b38a568317062c0178767145d062e01784c3097605a609a802f14361d7452b83930bbe1acc3a441358c4a00ba06cc5db09461d0a051c02f0bca0f5c1e980a2808f076406e8168805f036409a8a51005e28dc0c589df07260edc1e788ef068e0d144d78047137d072e01883d7013d06f62ed87470e860d9435986af03a61bac88281d4805f036409a8a510bb600bc5208a2b0bd6062c4ef83930fae17ec65c894d135e06f44df806511dd06f61eb83d30e22055c83288d6831703640e8418589ca0a52017c0d9005e17dc3aa83b703f500be2fb80d9026a294438e8719137e00bc2a68547030a26bc0238a370bb600ec3428369188e128c35d8c490e8500ee3ab803b06c610bc2dc86990e91061606c813514a20e6401785510e32062c0c280d90bee084c42d802f01b204d452883d307aa1b0c34b90b3149628ac50a84bd095623bc2f781bc8317036409a8a51073200bc0a6871d137e1c34407818b042a1d3c34286cb0d3e16ac4ce837707560aa4184821712c106f60b5894c8317036409a8a51073200bc2a88719030b1aec268874507a20f4c32e86531fd500be06c871d137e1c5438c813514a200c41e883d5031628dc2e48215005e1aec02389af073211a4268868513021d142ef83870d4a285405a8481109e1eec3f581bd15aa072c4ce82a313bd011e01885c907060aac3798333024221e4023402f8062036451b85c9137e04d4528862d0d2e00bc4d7870705560ccc54d86b50396277a017c0d90d9626745158a4b0d3e1a5c3a7813514a200c41e883d507321a143a290b30b5628541bb84bd005e088c4c08387016a1aac23d818515a9088e16c82d501b209dc07d819d11dd085606c85f7042742f40fd41cb806203640f291451299062e06c813514a217dc25781fa82fb1b141d78286808f00c41e883d702421412018c04701b200c40e58a370aca29042fb856f140223bc48d855f0426294482b888d0f4204a4049818b02de10140be85550dce1562109c0470269072e06c80471236072c08989df04261d7c528421381b2011c48d8a630397011c06c88ee82fb03640238a37135e1bcc018856f1402246c1cf85e30abe0f441e9821308ae3fb40be870682eb134c32641698f8612d2023c0470805028e0ab81a7217214ea023c0310eba028c0ba804702ce021445d8169039615b451241cb8bce178c3d48031014606ac0e581cd20ae223401881e911b22454445856b080a00220e5d0570fb2085435288150dda02ac446811b07a20f5c1ea8dd70c06181440b83791e96218c24781cb1421007635d87930ec60f0400e41cb87a20f5c2de8504808f0e7c02283d107a6011c3048f4883170f6482b417d8caa194c48841758ada28fa051c0310eba062c0518a630ace291a051c18b0abe05d40be83ed044605bc0b2802709be17740d685f70b72028c1614175831615c40be83730cc204dc50381cb02ea124a111c17d026e17dc89c878d07be067a0c5c8f70ace062c47541c791963d3a0b4c56d128d059e2b3816880e7071c161836506c6030c05f8072819f237406585e1019e04a40b341698ada28d20b0c5f909be17740d681df0d1e14940bc40858ada239a018c085006203640b0816914a2290406c85e30f5207ee4ef81d18ed2292a0c5c5dd031505a63b3816114ae05a404285e303171ea43124175851a04dc0e5416980621d9c52241618eba04d606c875b149504be51783d307aa179c25540fd89ce05d4097879e81df17dc3d640318062021606c8403123500c61d9859301b200c40898a6320f2071c161836506c6030c05f8073010a03bc51085bf14a103be06c85c10b962852042c0ab01b2))) (q (q (ReplayFast.packedGroup 6 0x12e40e8430d869a0154270830d0c8a2a0c5378a710d56320c320843f096e135c1cc839f0d8629ec0048a7314b6173405a84ed05d229f442282bf20d20e6c53f46458c8a1da45488a990d56320c320843f096e135c1cc839f0d862ae40048aa314c2173405a84ed05d22aec42282bf20d20e6c55e46458bba190e1cf8641917206e632081b88bbb2b040f28a6a89c309e4321830d037317cc2ea88a106de13840dc87570eaa01fc33e80390c8a1c82270c5f30baa228464183991972135c3a387490b1e1bf45b58087004214f401d41b986c61d1c3a481b909c21bec2ee46458a7a311a321c279061a19061de85f30baa228435c8c8306de3a2c26b8089151219f42c7803922121a74481455987321ae2140c337042e00dc1bd81cf05010e6e2f5845f097224721a6c673054a0ce619c82a30ce50ce65498aed153a2b3c355833914d217341c380b515aa1fa440e834c867319cc57684bb21690c7625e85ef0ab10c1e32583390e250ac63f1906e80ab015418382b1159e2bb41cd8ad9063a29a423682a5152511b62e686ab016a054c16082e887370ac45408307159e2bb456c813505462a72183c6730563015424a805505620e6c5608a9515a217542368a9f074e19045358307012e1a9419d874907322aaa320c5f30baa0e7c3ec881511d22dac32d86bd0d2e0084320803a88db2a5456888b907320e7c5558a6b0676236c2528a82873711b43b48ab715322a4404c8a61063a0e6a320c5610a7a2282236c769156e2a44355846d14c217340a980b50f6e212c1748ab888db0e7c45c42b180aa19042368a8d15820cfc54f85f3099620041588ab288db11b43b48ab68c8301541ce88b884ef1a5413b46319fde40342118e6e822f119408b462988b619e4229446d80aa0e7445c85d50c5211b43b4839b873629da314c7691531015602a90b6869b0ba456c4055869a18a4318834d054a015431446338d82308202ac75b02922a5435683ff021629ac55385d100aa1bbc57146318eb62b42314caf115a60ffc53685cd054a2a5c2738153016a1edc42582e915b90d36186875f0eb62b02186caf10ed22b0a158c34d0619016e1cc81b100b60d048b0869f0e36074c26881790cbe0ac2312c37d074e0f2202cc7b110da0162310c2a500350fe63b383f889770edc172802c88931f04404803687f31d745b0417399be0ff466d4141897623c2048c26302e6039c04883f902820d9406183d902ee138a050c203042e3ca2016c391076e06b43ec888d20ae0a8c0a88835221202840798377061e00b200dc5fb078611248a28893035e0e4c02d8151014a006a30fc1772289123e3b5848e8c27080c12e46038ed62cea300c76b1a4917e63b58c408bcf176c62480848bc31aac69d45dd8d321af216ac2d502c117065bb86ad179516c662a86a718a503a607480ed004d16ae1f1885c8b471dac5d142d585460b522cdc7671aad0af63fd87e3057a26622cac3b70bee0e4c0a890bd054a1d5436380a50696434454d45938ece2a0a2c0c2430a3915c637882708ad70eac58a455984860ebc22f86c5191515463b38b1c8a6f1d9c54f45258ece330a290c76716ed143e355850e85ab122c0b08a8905aa146e1a5815085ab17dc1db87550e321ea42d590bd072611ec884869f05aa2a6a286cc59050e30d2132c767152903f607e82648a0f1d743b38c668a0b12ec42b44f58bc61ea2275c68105f5139e35386ab152d139635386ab16f10b561bb82d502a1133639c85a2898b0ec4283420988560822261c39f0c8912d61cc84d10e8d128e2518d1f09763492251c4c30992345a1cdc13515710e5e65c8cac84b31d9c63e417987321bf43a241618ed6124a09fc5dd0bf20584061868e81fb17e407e813f018602fc440817903bd04fe2fc80fd027e09640bc8881073504fe1cb813f0385126e3b38b3a89271d9c560448f8ece347a1cdd02f06da0e6c347447588ea1d12245c7670eba2bc2240c75d0ece327a23fc75d0ece35ea23dc03908fd11e65f58287182511a63b3875d183d10ce2fb84328497092c0544457800a115c73182351f7d115e11c8ac4885f3d1c79a82331e8510ae3b587670eba34ea205c56d1a5910166708cdd07c6336a026c3f10cc20132201c5df0c3d0fb60ea877a87bf155c2a9816f104d0bce0b585f905e6448a1eecf4f14063d521ebc0410096067a1eac69d014e11921e9c62d0eaa0f4601c87568777444465786ef19510ece1f7851a873716a4054437382de0dca036c16f0aaa01b40cf437b866e1df21bcc76715f90dce0b2802686bb1d743b38bca86b31d9c53543578ece2d621a9c7671a010cbe3b38c5e864b1d9c5e14309902a06e43ec42d98ed22d62128c29f04a21af2167c6c506290a5614c876d05290a663b38d32852b1dac699428d8d8a19b2143c2ab06661ad2134c3b50bea120c1ab87aa8447160c30941d187c611ea0e5c1cb03a10856361870d01e5084e3b48d80805f00bc3ba41fb805e1dba0e8c02f0c51072e017877883171a8c6f78ee482ff09a431841698ece360205cc3c3035e0e4c02d80b9014a18848b041358bde04d20b3c39d0d7104d636280dd03b21f0c33640d18bea0ed41c988e301a21d2a097c20d053a25e205dc7630e4e00ea051c6850c86154a023c5f7008d02162fb84df0bb61d0c3a486fb008f0d8c1b48793188e) (ReplayFast.packedGroup 6 0xa1c6988d2b044f15e426f82270bee1dec1f687150dee0bc2138c1b30022321459c8cab17ee091c69580d90021091e37981210c964164168409984060cf43ea402d821a0e4c01683b7051a026417787732166080c79a86b3088904360d9824718f5026604c810c84c32a4c0d98abf15020a8c130424789e2348a100c1b3157d06f63868a74836706cc3b482471ace06f4681820107822bb46428b5d03ca09c46be85f7030a1e5c3aa8cd50d961aec14384e71aed06f63b481b3037a08062ce8bc6837b1da41238d6703660ea4631837d0ce232140718b5d19aa079419d83c910421ecc3258d7701b303640de86af0d661bdc0ea86ea83671da45768769048e359c6318c9b0366340c2ee8335190a2d740f282d30c4906ce3b481b3178e0b8c57641b38ed22bb43b48c631936090c1be82471ace177c6428b5d03ca0c141cc8665068635dc2e482c50f621f840dd811b06321d2410081b2858b1da41238d67190a2d740f282c519350c163b482471ace326c6318c8516ba07941d3837d19aa0c143b482471ace326c6428b5d05a70794169435f84062db2146c28d171504365d7810d19110d4605e87f309390cfe04984d302050c3626083be81c7177c1a182ad05220e641e086fd01c50c1e0d1819d0b0a05643488f7a85e7181c43281b883671a942ff40d9836606f406c86fb0d9a1baa178c52d07bd061617886af0d660fb435d86f903090bc62ef89410366100c37e86cd0ef5089e37d83b283a70374362882b0f720c52071c6f903a6075484d80e3044e13420e9c5df0d0a038c0e942ef97b613c460742cb8d5e1acc0e9428d98d213c466442858d66100a130cad909e22a7212bc4c70f11026604c8640848f0f142338010848b0bcc476424188be138210dc8090ef908662ed8c5683971e0c18440118022359c3b48d1c821b13c46ac40ed86fe0c1a01ac6c5097a117c35385cb0e7206ac2f783af0cda0be4429885b06a209141238847116a204c3e387f705d2217428a81db050a00d432786df021a086410d81ca8023082402a833f0022348c0768ce517ee0a8469b8c7b0d8a085c12082850fea213414685ef0b022e82120c0d501ba224c5d042258e220cdc0ab84cf20c200da0dcc3830cdd05e61c1846b0de6095a076c783167217340d4839d1a6e0b8c1508ba118f60ebc691845f097a1b142f780dd0cda214c8348897133e0be41af8a890e92204c69885db09b634aa063c46b0f4a181a008c2091a6e30fc35584ed0b3a0f045d0801119ca0eb40638b39037217341c38d2308be12f42f782e908da21144279069100a21b43dd830d037e34c408d85f708c61d5436186cd0d961c3425886bb039e139c695849f19560e6426881790cbe0bc417782a92089031e67286ab20ae223453187a10156046c6958cab08961714379838105560b2c3ff884b05d2348a008cd37187e1aac69180ed167206e42e6838705d2213c3f58bf70022031c1308cab048210ea076c59d174217bc25e845f20ae223453187a10156032408d888b1a5632ac04580ed044a01ec2e283fb05d22114424906910ce12ac2ae86c3086634c2186c8d7099e0c32276cc3f18f6090c69b864d19ca0eac3228ba11176224c69880d509da348a322cc3f1a6e191463d464d987e34dc63d82e31742191618e8d228c87022c013433f867e10b2320cb1b161e0c745a744c5985631a418e8cc8867f13143b482a100aa17743c18b5d039a079419f45e781ba0a32275c3e31f9102761de909b013a13ac3ac44c580aa1da42f3859d178e318c18484c516b9179e631830916ba13142eecbc70b0317ec1e18650898b0794262457b825604e401343098bc641045318308867f2f1c1d48d6f06fe326c0ec87c5103e306c19f83c8898b0ea426244e78af2137c2f344c5812e0cfc60d4099869a02642368c8e869b314409a8c22863715e443b430d9a5632e465542718932189c6bb8cb919a906e661f80b51671027e26d8565013d060630387a5093d057e08d815e80ab06e40c0834d00aa09c408f854f0f56151c49f4271854a0c345688149152a2b6c6418f6b07fe117c5788ae30e522a9c377857b04e212e4004430d8b020a8c24a875b15ba2a5c542831d154106e60c082a503020d3418680d10372139c56841b9823e0ed406884a50a9e010c0d784830f5619f403f80a50c3600e4390862d0636131407c80f7041e111408588910ba22a3c52e8a87016a06e2186c181069a01541868ad10b031254273c75b15a50c361ff830d09ce25dc08585d1054606e2273c75b154d0c3624a84830be61eac5788a6d15d62a5c5428add0d861c3427385cd016a17b4174884520d221b4336839b039e2b3441d84d70e0a2b920dcc1b90eb62b8a0dcc5cb0dde1d6c54a8a9f0d5a16020c0c5dd069a01540dc818115820f0c0b3830c8bbb01541a681b903020f0c0b387690aeb1d7c57844e18bd63522186c75b158506063ce81810bba2a0a0c0c75b0ed22adc561879d14c217341ce85d514ee132c4508c8311722abc25b84d70e922a640048ab90d4a037422f86c50bde06042588abd10a615d442385ab157506e61a6830d037213841a6830d0eb606e632081b915e119063b48ac3037312940dc44ed8bd6117c25e8944861b0c34270875b061913863af8ac0861b0d3402a830d156e2b4c53c81e50c8629920e8c5c508be)) (q (ReplayFast.packedGroup 6 0x374167413f855e04fa100c313213a0fbc23040d781ae3ee20f1c1db1ce106561b2858a8133003c00581868023004404c805b01e2057c8a2802b03660a942ce86bf04fe224c0f1819503e615242ec41e384fe1afc5e88c091836303c25e8ea3016a266c583419583ea065417d862b041d00460f182a50021078e04c801102f745141e181af079a224c8b090c7022b029408a40f181ee224a06bcfd1046a39d204cc02b03660a9415186bf04fe02640f180f10a5203ec07b8101040207ec06b817b04fe1afc74880051f1a11c46b4875b1acd08062948af7040e10cc0bd810483f73f747da82331f9d03c60d982a501e207cc04c802b0d7e09fc15185d9214219ec17d805508fa06740d1882f0b0a1a420facfdd03a73f3c11b8e72832b3ed47ee82391ce503c601581b3054a09fc35f82a302f63ed405e820f053a0564315862d0d9e42f42d685a50a4614ac810409983660a8c04c83b7088a18bc315862d0d9e03cc6a28721068a015204cc02b03660a94151817b03c60f3413f86bf01e214a407d80f702020414544809882f7078c0fa878b032a080c0e98c651896308c0bd803518a1065666084c5171502661a58093032a2c5c7af900f1e023a9c0db809881e300041db80f103f607e4107820d0c5618b400686cf04a60c3c07941fb85160c2c079869f21f903c6000843501e23ed4107820d0c5e18b4006800f0f29078e5e88c0916da2f6c60d831d181d076e318841f084a39aa0e9c35f16e906e603f82bb0e1106ce0158208831f00346ec417b96ea308c06e8c5080e3040c038889082f308a4190415f81ea224a0a7c8bf04ed00ae01582a5029d055603a81a2829f00ac01e8010828b00fc0ce40ed83ca03b2096c0bd0f950476159812d09c503be294827481731ddc403837a8163079404f409996922d3c25c8b4080c72f6c06e8c0e80a3054c582839a805b1c7c195402b805606cc69b83b7005a2654576402d8056306c66a833d0f1606cc69b83930ee6318c25d8b5d070e0edc1518c9b048600b405c8065178e340c21a82ab042e37ac3cd8f28805b2bb4015c02b054600ac0168215013100b604c802b01620d14196802d00a230ac6118bd11866314415582170d8a12ec05c8b0f16ea2ea43248c5d0ff21ea40dc821880a300ac1c980b10ee60f2c04c8345065a01446348bdb18e20e04101866300c60aac05c8b81217a1e5c2d28c95168e235c37682c9100d018e0318fb50d2e1b1c23d86871f75018e08e847480a300ac1c980b10ee60f2c04c8345097602e43c7814f00a232845c58cc9098a0eac0e98cc101de3342028c4350406018c36186c500a21e5c67d826103c63dba031c2030702090c40c8b93075e090c67d806301ba42cc0a28314829f2db45f48c0f075a074c18e8c1701de30220a2c2b10fdd02b604980ac8163054401540ad8b0a069204cc02b013200ac15180ad005602c465c805515022a745588a8b15c2177c11287a915cd02c60158393124e02b2012c341055a063c34591810cee0092056c02b054600ac19c8937005a02b404c8144815b00ac28d802b0672177c1c98ad701322aa42ef893707261e3c1d88151168e42cc196865b0d4a1abc22286eb0d862a045458ad9153a080c06e8243075e37cc18a82bd0fdd018e6388cfb063a33d2015c2a70b3a0a9c0158201002206cc0168ba1190a038c0c28ce51a62231c1cc85df066e09c438884cf0aca21b445287470dda1cda015c2a70b3a06cc5d082a7195630fc1008011190a2ce41c383c11a4605ec672844b00561b0c03187971a61018e15585ef02ae1c4446b881b05e6201c40680d5095234ac3d988750a7614e416284d90b2e157c688854302be0cfa015c1b3195605ec67282ab17420eb415382010022112c69185ef187e321459c89db005a018c06a881b1a62089c69586f3037205e43fc87ff0ff602c405687c50fbe229c0ed8155029e07ec3c388c7040608ec11f82fd005615bc39b4063836632ac0bd8ce505562e841d682a7040200442258d23187e321459c8387035200b41468d31044e34ac0dc81790ff21ffc055889b067e0d2468886911c12130403186d8851b32ac67282ab08962e840088d230bde2ce461f852702ae1c4446b82f3101a34ac43a828d058a344404984d30b0a0fac4e4807708a50b162b483c6851b112c463834904063c24294830682f706cc1538011195630fc6428b39070e00b4463820306b6004419e8c85167205ec06c8d2a82f7048437987cf0c0d04361c38b3e80b703e4449402d836600b402d8c3f0172016c01681b3187e02660d7859d0036224c0bd859480b700b408680b9021a026402d802c84c3323c10b8c0e80b706bc2ce801b00b61654449410d805a167415340b98172224a04cc02d013216742c0802c8133026428d802d013205ec00d4099836632ac1a7809917ed00b601681b3187e098410a802d036630fc151802d185609840d98c3f16ea04342ef8151068a30cc31387a918b904360168b75069a312a016c10d005a09840d98215174104360168261021a0a8c0d9801101c606146728d31093209c665c8d2a821b00b4130810d042b0d1c0a8402d84c206cc0168ba1042a0a8c5c0421597162db4101833d01320d145c982ab042e0eac11d87dd0fda20142b58215060100b6130802d054606cc0088cab190a2ce41388ce50c4e) (ReplayFast.packedGroup 6 0x8645e940b9963a2c9c58483e704322bf2040c175076e265404081a903ce16045b78b83171a0e0c1ae839300ca0a9421a8b950a421dcc1d582ab042e1c4412182031bd602e20f4c20304861ce41d582ab06622e9c39e83608103182c3048175076e265408985e5163a2c9c0f48afd07f20e4c03282a507ce020458841e996120edc4ca8b2705c645848638893228a0f9c5a8870d0d8603540a682ab06620b043be41758ece1dac560876b0ece18042f2842b03d2044c59d8c7d03d6339c1718ba30ace0ef42e181d9037205043df87c10f8a344c24787b320c6222401e860d1882252c458811b015605d413682f883d707a421585811746069c3e0906302ae1794388883b0c4e0e5c17c405980b2192a0f4c1130bca182430582fb0eda07ac0f48285003645848638893228a0b8c38686c301aa05345a883e70582208a17dc76702262cec2c082d285e7179c3e1806284330cc41d7821883bf0fa40ef42f182420f8c3da849e8583202c406878110ea14420e8c2c103a109b626d826d0d86128444a875285df2c2c59082031601044e08984bb02c2044c114c78305e1044e245822908560e4408980650902160423f823f08d208941ae415d8dea05720a0c5bf028108a617782f304510be63b38d2c85e70a84178cc850611058e0b184f885df0a8c215406988be138442285aa808b01141b188dd019601a2176cd7b0242336209dc13b069202b2172c34903490b565c188bb192d0b4e0da81e705090b2609083e3119d0b165be8a8284af171412b421b8bd60b120a7c6a3029d083e2f5830c804b0e3401241db8abe076a106c2b9043504c615c81308147028c3a4405d887a017201dc03b0ea104be1fe8426809f1c2c0ac80bd041a083c294812f009e002c3158e4285630edc1c985db05620a8c0328b470f521d245b5910921161d4a15ec72500050ac6049858512160fac26986290d16116a157c1590a52069214ec09903390a5637986dc83db090c0f6428d8d5a1782145d00f1fde11dc75041ed85560cc43d340818356055c040411d82c604720bac58502e9013e02781f307b905ae22f857081030eac15585e50666159c38880810606167c0f640eb91da03ac073813b02d615e446984df04890a26155833305e50a1657e81eb174509de04c88fd20ee034a13ac6e10cd509c669a815719d109861d28b9684bb1bbc59a42598eba166a11fc767106108ee26990c4847318ac3168284846f253c32c890f1cd908d620d900284670dc41b382ec842b0ae410a8229854605820ddc3870b8606ea113c6bd164a16e210dc01b042a05841db859303ce122c1728358842b04c400d8161076e0e342458cb90b1a164c3b38ab309322b8a103c767172908063b38b6e83671d9c2d1413182620b1c0d981dd8ece2ba20dcc5e903b212fc3de41b382620b1c16a417f811e190a0bdc5a9049504c6048801b052a1d9c2d1876b0bfa082465c8d2d0b7a15b40988b3b03ce05ec2f48601094623c20bdc5fd041204c459d81e70732177c01e90b30d5e18042fc84b50e4e1b0c136403581ba00d2098c7a105a902460988537058e0242098c76718d502463b582588037160400d809105aa04c43108aac82631d84555412d8eba3362048c01b0ed600e2034c091055e04c40ee8069020504563ae876719b100e63b38cac803716043b5801b05aa0e5401c401b85aa124c00d848a80730f0c0d790c722c200e433e824d02fd03ce1f181d1036e13fa077c50502a503b610d87f081af06bc1e190c722c2224c08a914481030aac1d586d507c9018e1d7879880c30ea407640118a320972002c011000a016c01581b3054a0a8c863823922c200e40bd862d025a224c03080f100c601c43ad8c1c80e3115c36b85d880c7431c8b0805b01e2057c60d88a900e10016015808100c603d407b80f9002206cc49b82a3054a00ac06b8233046e08541c182430eb630746b88bc904060ebc10380050fde1b5c3e84005800a1fcc31f40d7876e318c6c1878b1936306c5ae85cf044e1a9439e812d080242f43aa807f00c219f401c82010c5a06e434580d680c700ac03180818512335a031c011036624dc3c782a3054a00ac07784d301fe020411480630eb635c2031c2370f1e1b140798c1d16da2f4403185cf047503ce11b8383096e1e3c07982158eb63192079c6c5040603cc5e486a906ea14bc36c40f384861b141d780dd0bde13c410382f900121fd42cc85a1109a08542b9830d0a2e3412040c4b718c6360c5e38c9b183635bc6a9838104861ce41d780dd0bde02043618573062a340c3fa8a89109a0efc6be40819aa635bc3c580f31a8a42f40408d7d0b4a16bc1fe83511d7903be0d98011126e0a9401580ef046a08dc1c1823f18ca30746b88bc90486080c1d782070fde1f8c12e86a50dae04b4002423f8eb603ba11dc3af042908e6884862b20a908563548243062a08543f7423796be2c3c57d8b07169e0e14354824304060ebc12e8971040d08d6077823383660a8c01582298eb63272077c011036624dc3c782a3054a00ac6318d830f162f1c64d8c1b16ba35bc1c0873904860ebc06e85cf044e1a9439e812d1d8e08a42b983151a061fbc54487e301de02ac12d42298d8603cc4518ec2844f090c1c0825d0fce0ca210cc2ab042e069c0ab854081df03bc0814215870a1ce445a857e840f)))) (q (q (q (ReplayFast.packedGroup 6 0x211c3b8881301e6377a0b0c0ad0d7e3fd20aec01b050634e20acc3c101b504c62f584db0ac60ff429940d789c2218a034c1a90b9a01a2058c01b026202c4015875f1afd02c609880b104aa056406b811b074105660ac8c831142135426b855f0b060b640ae87691ac635d46a8849f0f4a0b220aecb8919a6331c65f81e508d905663af821282630164002c01b00090166058825500b2035c27483a080b31da4028c0b1026201643af80511796320c45084d509ae157c2c18bb117562efc2e6815880a317cc0f2809f0c4e1dfc6bd8cff19060ef426a84d70eae35b46af8d4b0d8601420acc4db05e10166098875f15fa2d840d585ed0baa320c45084b709aa135c2af858300ba2d445a58b4316aa0ff422f85c507c60a5426d886320d221b402c84ad0a66073c6eb414187fa17141f184b9052a254421341318ebe2c9c0d48cd90baa320c45084b709aa135c2c1805d171a332c6618cbb199e17b40f2845f0b9a02d41f184db1bae0b72058c769016204c43af8d808263006c0988004827717b40ec845f07fa12e406e908082631d7c09880b116c20504381861d1a0e451444982890e2235cc0a680e71af6208c406813b02a321d410d8d5682832f2c2f981e5013e11cc6bd413f8b3a1602098c769016203be3af8cd8816302c400d802b01de04b600d839d005622e41ce85d50e921d1c35889f508a2442401040b181621da461640b18162046e00d802b022b12942c041138036228401540b181621da45bb40b1803600ac05880ef8b062282058c76918be31640588b1081db03b480c8fe10e5a4092076cfd920361ccc7f140e383c6076c31884211fe5036606c8c150de22f7a06cc6ef0de62f8a01cc5c7007102ee11b889117d902e668a85631a5d02b669d8c430d563482051c0a30ebe256a051cc1f0ed22fea050c75b1745024635486a71875020682b8a63102a1f6432d85e3035a17cc64189f50a161c1c26186e3090e0082022c13f008901665aa8b5104822d2a027c3a904c100e61f1815c803b1c2c0ac81c48037016400e804f003602b41518130803700741db8059132a04541c981510dd212ec15180650102006c21a80a10f52177c29280a303ce00e43b38be08073007402c811507260a943b982a301220194491819b020200e47ab82170992328a051c7671719028602c804f0ece334a02cc01d014201640a840a188d2122c050823f066202e202cc2b900b20d2c544804f03b9028654480a280b300741a280bb01b2026c1148059118a08040f3801d0f52176c3b3847880b3007405d839305720a943b983cb00b208a41a280d905461ea421a85db01c602843b38c91050e31ca050c7670a1a02841238cfe81c715443b383e701422c4202cc01d01760e4c15c82a50ee60f2c1a280d901360a8c02784f5086a351436180590aa2079c3b382d480b3038c0f3876707ce2c4402c8217040637aa071c379040e14840d4882481b3007415183930572013c1db84bb0b0210d4152877301b2038c0f380ed01de044c05087671831044e0278767192d03be027835281db013c19740e3809e0d5a06cc04f064902ee00e8345065a11a405c823e81471d7405140b9855600741db82a50546141c2c0848107020d740d581e9014635142fb86c30eaa15ac38680ec8147013c0b4406787aa16e201ccf3f0c0a3d0200ec76b0bfa08240278299003a019c01c81850261019e00e804f053217f4104848f02c222ec0e581b300ce17a43b3860301b204c41508cb90c0217e420580b8803b058407180a30176013c14c8a890bee17f410487670c06188c14382f909be021427385790d5e03bc00e855281df1acc35786ba81c7028c2fe8c85041102ee02782990bfa082464287670c06227445d82d28147013c14c8a890bee17f410481611176019c0e587670c06188c14382f90bb6137c2738579008e1d1c37b80a30175019e0d981610bfa08240f381cb093501661c081ec809f1d9c02782a300b2044c2fe820901b2038c65c806681c7227410a406781de159c02785fd0412016406c82a10bf20e6408986030c0217942ce81b305a602e424782390bbe038c3a386230df20eb40ab81d5037a019a06cc76b1959016602782a30ece013c2ce81b30bfa082408985e50c02180c0f380590c460a842fc811b01b2123c2b380b8823718042fe8209078217942b380b9091e177c07789550dda1d0c3a386b30596428c3aa81d50b5a18ea077c76b05f102e62e180ee80b3044c02c8602809f013c10680ad0ece05d402780b90a4e188408983591506164416285c30bca2a7c04f8ae3095e16bc56d814103b206e456887bf159600f43d9823b1156099205cc04f091502b63b38aaa81031d9c593404f8ece013a02cc1e70c4d013e0ba83b7132a02e40328393025a05d405c806507261204040858106ba0ebc152850708d20d141db89950406013c087844c809f0a9403283930a0e11a408983f906ca0d144ca85e506460c84386814d00b2075c23f87bf0f6606ec08d80ad04b21a44027842e817305d40408581076e26540898435017207ac5c18c730c4e02420f5c3b7132a086415281ea84332e346518be1066e055c0d38711089107ae1db899504320e4c0a8877304da07ac3138beb0ace027c1018cff1e660ac40cd8691124509b65b78b7701422e5210cc46906ba086411f41eb986a) (ReplayFast.packedGroup 6 0x160402a41558342120a0a9c75b005d050612285a716d103be0778b0b0ed22c42077cb1101de12543ad8b1280d701ac0aa9166823f02d4753410f821e1fcc0f9852903e903f63ad819a81eb2c343548b4c818713945b986a9176502fe2e08bb080872c442878b4a802703f4021889301ea0ed41c881c30392169427b81e101ce004c09981828087010c1c88263017e070c0e485a509ee039c16d8004817f030c05f861e818b136c1f185631c1e140a053c0c5041502164748ce680cf1714284403188be17141f184b90a1100ae0a0802b171a06bc2fa803119b217540338cad01a2153c08f8b63020e24a43a582bf0a7e029c285848508c9019e0188cd91556019c1148b2680cf05040158b8d155600c466c85d500ce334c2be8b6880cf06d455583c50a4e02c2018caab006200ac5c68141094a09a2015c14100ce2c9c01581e5155632b439481530b06021466c415380ce2c9c01581e5195a12540a04085999e1cec3608067164e00ac55581e5195a0504377873b0e52161c2f982a50d2218e435f83db2041011e26f85d50be20dbc04284e70b721a6402386bb0a26008433f831a80631d7c656402b9556054c616802b195a019c59381ab028202c42f882bf0afa18e466786190c2a330c66584d70baa17bc65d8cd907c606f44b38031099a1f1c0dd403189de13cc7a680311eb906ee0dd8cca837b332c3d887c5037707641508c6a82a700ac6568067164e050455580b10be20afc2be8639199e18646618ccb09ae02d40a981d1197500ae1528141029217cc24a810b0c7233642e886bf07b618cc667401b803600aa02ac01b00a906e600d827e8367006c20641a9803610b20cdc01b1939061600d8cee82eb006c682416980362ef20b0c01b03e1057600d8bc68283006c66a413180362bb2095c01b15dd047600d8c6481e7006c60e40ef80362c3a060c01b168102e600d8d708167006c6b340af80362d72056c01b1aa9019e555801b19aa019c656808101dd01f61618137023a160c05f80c902fe067a033c01b07fe335202fc13d0dfe147a029c43f041101063af876916c100be00d8d39005e010469a857d1585010600d802f0abe02cc68a8d3900822e940d785f5094a31fc02f8d211a76349c1fe85eb0d8a0e6c42a884120c6014c1f18d2f0ba2224c8a2814d043614cc38684d900ce07ba02fc01b1a7201042598ba4808334ec00d80b31a2a00bc69c8ac30b0634bc69383fd098201040568d2109aa02bc59e805f195e0eec36081211dfe404c800882f210d017e00d80b91a722b0c6938041015a348426a80b31a2a13041fe802f0b0634bc293805f00fa15140c681931ffe3be42bb84fb0d122214800407d9e3a282c790405f80362b0c693805f10e61e040598d1507fa13040178d390abe160c02080ad1a4213540578b3d01e610a403e80b907c2174c2f68527029a09c40e782ad0686083c256819d0d8a11740958c7f092e1ebc060405f803602cc68a83fd005e34e42c18d2f09b617b4293855f026214c40a682710e1a017a079c01b016634541fe802f1a72160c69784db0bda149c2af883d107e21b43b881310a62181c0a682710e1a017c65740b9803600bc69c8ac30b0634bc0598d151a4e01040568d2109aa02bc59e85c907fa136c2f685270abe014c41e883f10da1dc4098853109fa0534138870d00be0eea056c01b005e34e42c18d2f09b602cc68a855f07c617140a08053195e20fc5da88470ee203cc59e4041803602cc68a8d2709820ff40178d391586160c69785270abe299c26a8d2102760f8c63f805302c220f4834839a805f02cc68a802f1a6a15a4561801b00822e940178d351a4e17ac0598d1507fa34e42f988af1a4202b405c839b10aa418c29c814d0d2209f432390028173006c69c85f31a7600bc69a80b31a2a349c1fe86c30d8a31fc855855b0d22400a056c01b1a7217cc69d8d270e1a02b436186c5215631fa056c01b0e1a34e42f9802f1a6a02b426d84731a5d02b600d802f1a6a349c69c85f3115e34840598d15073621548318041174a17ac1fe8533011209c2020c01b1a7217d44578d21008234bc2e2802f1a6a136c05980b91a4e117c2528c7f0bd6345469d86c50736214c423816904ae2cf43ce80ac8083006c69c85f508dd00be00d8d390be202cc68a815d1a5e1854017856f008100be0598d1502ba34bc2b7801b1a72186469380b30be218542d38ac3048a2e942f7815d1a5e345401784dd02e9058600d8d390d8610fa0aec01b057e34e2097c5ef05e5032e38c84308167057456140af803634bc69c879d188602bc20880cb1a420fcc1f180b31a75032e00d8d390196104405785d7025e0fdc8bb412f803634e42eb80cb0db6125a059c4c70d561afc7f840af803634e4007800b07b23b940998ac280a713040974041803634e42e985d10d2a10441f883f30d462b1c45f862b00160104029801b1a72175c59e85d31a42310c05680b51d49014e150822d111e2fea017c01b1a72174469785d31a420f8c2eb8b3d13d23d340b080f901fe04041508ecd1d3239a463f8053015e02cc06e82df005d05d600d8d390ba634846938d150b76175c59e85d11a5e05a441f87bf09720f8c22f81a90b4a169c544805519d222ec5d283ad084e0fec2aa814d03ae05d440b884510c603ca0bace13158e38c20b4c1a908be)) (q (ReplayFast.packedGroup 6 0x57c0788253014a099c119809d0c5a1a84034861b100642740dc81d2806f167400d80fd04aa224c06a9145029a16742fd83b5003606bc3ad80b902ea0eac16787f1101200141c680f303660cdc01b82ff0e1a0aa414d875880d33f7c7ee86d31fad017e02f8e7080c30d54400405f809a016420c8e6c80b3109411a404d9cde403420e8ffe8043008402c4045857622a201ec439218500d62d3848880430084019c96500a9008601080590a020084041805f05420a9401e80590066004c01a8d131a5a2fe41f186910ade3fcc10283f31bde0fc4447800b07ae069431590a4806725ac0194035807a01643ce80210106017c15082a500e600d4058802b0be2050438785a7008a05c40b7804d0d22018411b8def05c901866a58c05175601845a1404d881e209c3b14045833e155c2aa882f105900d601080590c3203e407f82a100be020c039804d014e00d42fa8b6902f6077a01ac05f01060a8401e805900e6013405380210c3203e407f879d054a1a4445080450be6227c30a85a904960dcc01a80e1046d011605985f3018a44644918343100100f615280510ed20084152808880671354066866917fa040c0c783f68043020c02f82a1054a157c02c879d0afa161c34880450baa0e74042813f014204b42f98167190606ec40083a3007a00cc3a484b70dda0084352826f00d200244918bff18022d9c24c8be680d31a441ee80cf11fe1da40348c791a52346c671821709d501a606b8b2919c233740b9840519be384403440d78e221cdc45288ad0fda2014436889b0db2035c5bd84cf18ed035e14086c51735033e3b48be517de2fc45eb8bf516ca055c10e40a180b2132c0224085808a0e7402c857d0f3a020c02f82a1054a033c0508d2d17f231f46998ba3044a0212050c0390baa161c348857d016e00c45e18c1903ca028426a805d00420f72067c11b008903163af8c1e814339547ab841b08423d547a7872b040a248a039c4d5019a12cc081818f00e5025644180950842104c73640959cd6106c7f5404580b217cc31c82a10b02161c348857d0f3a020c02f82a5008a008404a803507ba02cc01780a10eb6004c06285cd0071031639c875b002634b46928d330972117c2f783fd018902ce0598040806b00d43b480b78062354201ac035005d02ce0f280af8ed2072204ac14f07e20d8c1e9402182463ddc01040899142054a041c77f00b1020605883ba80e7174c31c84010b5e221a033c5a9160500d66898d09138e2e6463a8bed006a342a02fc05901ee03ec08086190322065c2be80450be6185c2d385a9015205fc08c836b05660ad406d80b70ead016615280518036082201cc57d167600e45ac40478ba2042a009c05500a2004c02f8d6a802702cc02c8d1f002600ac5da80470062070c6b1405f80b21d7c68f405180b2014468f405980260b1c01540518166004c01583bd0ab20142009c2b900b202cc68f81ff0166347c00983ff1695004e0598d1f0be612340098cf700ca0e3c6268c031ad61bc46b181210c0e21ac3c282d11815004e6b180671762004c5a5828900be357a033c0b311ae203443a84cf03fa357a02fc0950165016605980591696175c01c870f1ac501661e281b5016202cc2be85f10ebe1d2c6b540479a3e33dc02c802b008e0c4407580b0808f1d7c6b580b3012a2ec431380471ac5016668f8cb900a31d7c6b540458be60db4124824d07a2036a01cc031007204c4535805509aa321402280d7150500e6018803900a202bc039815c80a300e4018858300a201cc5318083024e04941618bb9179618645d88b77005602ac25b816a80a300c401c809515f900e60188527078a073406b81a90baa298c2c180590cca04f402f85b70dfe16b411e8223050622bc2208fab0132067a018c1a9006200e429383c50be60144040805900ce0794067892b0112156431c83bd078233dc67e813b18e502260678031010200e4033892b03ca0f14293805900a210444b2875f1a0e35ac1a1808907c60bac7a28731038e3d42067c081006200e403381e5078a149c02c8051038a17cc2ac8639078232446af813b1ad9020602884110a4e163c2f988af00a9014601c805114d600c40288ae303ca24ac04f8ab300560ef42ac857480a300c401c8527078a016403382831a9624ac67883bd0ab23112018c1a900a2045401c81a900a22efc2b284db078a149c02c85f30ebe2f2c2ea88a103760e642c386390dda1d245d58bb917621a9401840518352015426a8c830ae900e602881ab00a205442af81cb0b0e00e408a8bbe8073007c04084db003e00ac3ce80cf022a2ddc5d58bcb00722ec2067c0cf0391072e02a84b3150501460a881b500a105460da81510d6e06ae098813f02b9019e0d480d7114201460d480d70baa073429383c50abe06ac25b84d709aa163c1148b5500a22d0c5a58b5109b60e640dd83e308be1d2437686a500cd06ae06b8c830351054606b8c850452015206bc1a903561d7c5788b61176a175c01581510d8217cc35b85870c2e355c6bd86f30aca13546b5818b1ae617141f1845f052a386c06b415196c22ed4015807d0b060f9c30c81570e2221ec6b984d702a2203200fcbb5003e01520e4c75f179507163af8d7a8353006c0d441c38be215f43a541bd888e00aa0ddc5d50da106860c1819b8036351a0c1c4a50966) (ReplayFast.packedGroup 6 0xa34009407186fe0df407740639eae3d3c0608f5480b30d0c156814506c605e2022c0c5200d00ce4838f56801f003c72a402582b209d421f4011843e0562007cf4f01963d52001c00f0eb6000a007c00512ca00cc0a680110006003c010809d004a313c6ae80b702f90096012801100420274019814d0006003c3558088804b01fc04e804500660534008800f000a009444b88990f8a1fb440287e300c61eac241870d0d8607dc02c824301a202fc67c844719890166008802118a90096022801100421afc0198003004a001415185f30f56120c1db831f0d861b6425b861902b60f3c1c6810f00e207ec2278058813b01fc0088003004a003c01080c316f22ecc2e6810d016a1fa440e82e9177501fe0088003004a001403f83ff15fd022609785b080ff0084002807f07fe03ba03fc0050022000c00783ff169a0c745a940458022000c012800f00422dc45ea8c11063a3032019c04500fe00141418033000901fe00282a30be618e402c807f08e6015203fc2bb0f5619f41ff83b70be60fc403f87cd013e169c2aa8827002e002c0a3809c80ff015403f83ff076e1eac163857d1ab605541b283cd0642067441788b680b31a440088021000a18e435f8003004a003c08080fb01ee185c2e88231008e2ecc6ae80dd01aa3b4a023c089051501162418004802312540024003800a031c00780450006004c24a848307fe2eb460f86c316c216ec2e880b5070e00440df87b10f6e1fb43f3856b04b6341c10181bc802312541ff8b6105da0b1c02a4003801e01140638013000a052415180210e761afc356873b00221c8c3778003008e01642238c1302aa33fc11589350d22085c7e740118b961ab412181430a3a004445980ab016a1fb440281c11612080c3d5848300561c34361844703ee0f9a022c0050e52031c00982a3004212542418bad18ce01fc02282bb0ba21c0462c86ef020e161c02a410780760fc47fc40c792ca0012032c8fd0205003e151802100ca00144b2800f00aa031c3ad8c24818f0ffc16385830eb63244009802b15922c72032c00f000a0a8c0108065020e309c4b283ff191a2c7c05a810b19322a84163858318da031c649410b8afa2a82032c005092a001401089650d7d003e00282a300421ca430c850112c603fc08084d50d221d6c08586bf16d60e4c5b1874b0cb617c435e809f0c7a1a6c7d5822f07e2003c0528cb907960ddc15b806500a9042e0e08107163e309c64686ab023d03f65df80fd0ed22e7207ecbbf02d212543ad8bc081a30e1c591407387160e240774009966a00ec59e825d0b8e157c26d84fd10d2210c01d855f16660344039800881e71afc360803701b24072078cf551eb603147a740eb9dee06dc74d40e78c320012071c5a70e1d020e2d4808281b703a41274009884e002206bc42300110356260800881a312e400440cf8ad20022066c41d0011032e20b8008818b105400440c18826002205fc3810c25016e02d829080a3110c028406190720182058c3c5016100960c18024817317dc065401b8ab2006a008c389002102de3dc80628167008415340238e92008c3a1405180aa160c5634005800a0142056c0c3017d029e31e8699130502960d28054814300242a98693046d027e0048689080e08da04ec19f00a9026e2da85b304e6152c195409581c6116c0044089898e0022002c01b041200143ad801b076e2654095407387fa0022034c7db1ebd013622c804d0011017e22a80950011015e11b800880770f8c004c08901361f4c044809b0b1217cc2ea836f00be342401d80091276015c30b9145218e45842af80d507aa12dc0a686c30e1a151c68585b91a1e117c2f584d9096222f429a403b8112026c2c4803b00e6160c55a403b8112026c686806900763292034c0730112026c2c48559077a0f0c0348b990932343c2be8ab480e7022404d88a10b1100ee044809b007601cc143809f00d22a24687405f92ca017a04dc05f092a026c566875b1595026e163809d0136002402f81c3057e029204ec05f013a18740048c0301420ae43bf80a58d82097c3488f60813b028402f803b00e601a43bf8495013a0a1c052409d892a00ec0398009013a0a24052cd4b0eb63532050c2c71976029460180a0814b32dc0528b850012017c03484990efe32d2052c05f076a03444ca8cbb01431d6c65e405f8036017c056409d8342354201dc09d126e00ea04ec089007625942c4403b8112027401d8d12813b0ffc028803b83361e7404483ff0d6e1f4c3ec88150cb6247c1de85d50be61af45b5872f00761d4429e856081131da40448c45013a175405b870f1595027604485f308e62b2a044c01b0ebe02b2042c409002a005c13d40838b5e1852039c7a3165e03040398495168901ce3ad8b4280d301cc67980690ebe336a039c07300120684678407399e206845c8818519da17cc31c8ceb026a31bc45c839f073a2cac2368c3080d333c40d08009054631bc0398ceb034201a2039c965030901a65c8813519d9017e3ad805080b301a40154051826201441638004809b013402c805e80d31bc43798d7a80b7175400d4037806e016c5528c0c80b71aa43538bce806f004c5e986ad183d0096028802500361d6c0794025800a006c0128037054a1d6c08e4025871a224c07391450b3a17ec00d817703620d04012802100b6))) (q (q (ReplayFast.packedGroup 6 0x32c768402f9e363c7c0658e4c80571a440b6819311222304030401f80561aac6534017800a161c3488016803b00142c386910c22160c0c5805d002d004600280550b06161c00d80010022002400e805107e222fc33089f7002d007602a801b002200142be801d0b0e024400285870d21005e00285830afa005a008c0550002006c008801d000a161c00f869100bd007e00285830b0e01fc1f986a30206063c14b843e8023001400885d70b0e15f403c801f033240ac2ad8194803f00142c3857d00f2156c1934011800a161c2be8011003b001407d81971dca15f407b80210a52041400180b105de160c2c382310d2200f4031803301d6030474e81b71df5006e000800500aa008400f82ad0686006c0808093011600bc2c1857d0322065c118814500b20e6400e86bf0d22018c022900f1fee0304803402f8116040407d80f7000a008401a8067005e05fc2bd8162805f0d0c15680a9049e0db41b3803f0312129a00dc0550002006c1a18005034605c481d80e709ae0bac070869100ad006e02a80010686001400f85870b0615f417582ad0006001434880b3003a003c00d8293087d006e00180b30772008400d86bf014601140fa401d877201e43fe910e8023008400e4009831a032477240018002002400183490732001400188b901650026018805500020044002857d0b060cb40048013005e1d7c009807f0042013c01d803916b62f140f28048807701fc01080fd16ae316c0f280968073008403f80ad00fe013c010804303ca24ac023402f80aa001400885830afa00040188009002601fc0178b4d176635846b2892b19f100be02a8011000200c4004875f00250026002857d0b06064c2c3855f000600e4020802f166e0024598402f8042000c020802f00e6000c01785cf009a00ec66e8d19099e1bbc135886e8077000c01785cf004200ec67081570d7e1a44792403b89b600ec37788fa809b000c3ad8d3280830cb40108071075201040f283c9103e1f143af81e50752011c0d380499aca025c6304047986e025c67c4039800a15f42c1855f065a01fc07e803900fe02ba01cc07f000600840178b9f15ea2e3c03985cf0e221bbc39b82f70e7d00c600280010006007c1a44011800a1adc0028031124a00140188055038600140088618806f0afc6f740118006001401086bf020200c400080550d2200e401b8045002204240fc80a2808b01fc010806a806f038c01b40398166015434883490be21c3c2d380370072248c05140398d220b84084806d001e209c02940378be20b344ae8c868063000402a807f0006008404480e7020202cc08986bf007204243418691008e00dc0098031008a248a023c691004500e601080e70d7e040403f800306921a440088037002600c4078807901c2227c49140239ce6405c0669006803b102432380648033008c20340119ce63fdc06b9016801b04a4772400180aa00340008093020203ec07b80050d22004400c8191032e160c118801d007a018a00ec0051dca008435f869100fe000c00e80390086011c0348af8803b008435f807f00061f9443887db03ca004a00cc10101cd00460808c8300090006006800500aa01fc00180210032161c2c1801d0d22000402f86110022002c04c819d026604e402480b1002e008c8b38891004b2c045fa8bef17e62f340c08bdc802f02c400180210d7e020436080132041004600c800500aa161c348807f001a160c00e800100be184400180b3002e004401280299182014a012c02100aa003400280190b0e160c000869100fe007402f86110022000c01480b28023001400180b30042009421f8011010d00960128742804718dc3158b6b0045005e00285870d2201fc2c1801d00be183c00180b3002e0a3c1498756808b0a4c0294017800a161c348807f0b06007402f86110c1e03e400180b3004201ec00b8029814622440088210802f0054014836f014e005c00a8465044d00a63a4874306d20e6428581168003001402a80190b0e1a442c1800d004201e4014860f0c221024203800b0c6e18ac31a8b6b0422008c0428891006e0002014c00500aa00642c3800d12e60154002800d0032161c00180b3004210243238f77080e005408180d3106a014a00ec3f31bde0a7200cc055000a068c006807f014a04440c3807500ee01bc04c8003004202cc00e82770052040c10f84d70be60f0404683f50422224400c401d800a015405280210bae007c00e813701121a440c5804d112203fc82b86bf0d8200dc06c80f3008a3fea014c005034601fc0528111030e01d403b806f0132008413b810309ae1a44014843711220abc65882e705ae016c0fa806b802600c604f80ac80531a4405280210052006415782e701d900a601480a480331a4400180bb016240ec3b4803118310036002805500fe000c010857d016602d405584d7020203fc0d181650032003404180da803315f4052816f003237bc34882af0be2228405c86bf0d8201ac8418667112202842a6809c816b000c02a80b3000a15f406f80b501ee03ec080817f00ce093a05ac0df000602cc002857d034602940b781390af603a405580ff0106093a055c8110009027e0f28042813b1afc01b82bc805300a4076409181c2017a044c501000901fe001859d0165010e02180ef0d5603d2009c003004200bc0488c410d52) (ReplayFast.packedGroup 3 0x5c40cf800f0016012c02b913b2106209c38f9052801f05c40cf83b9006e015c89d82bf029620bc159802d21050026004800d800a088430c40098012001403e8501000a175c0d680030316025402b80ff01f244ec07280b306ca0d8c1b3829f104e3ddc00a85f101362c62004c00501ee03ec080808f011603940068067004e0d9c05440078002001402a8003002203fc05980070012415c0728ee506ca06642488029221d001e02a801b002200740018005016609e42c386910c22183c07c81010afa160c00082f5004202c400b87910032003c0128031000e00ac017403180623b3a003c1cf000e1f240b040319c96)) (q (ReplayFast.packedGroup 2 0x1c004800d01ce135c08080f90166003c058800b0026005489d8010802b015c7d580228027001445080128023156c7bb80e120a5002e1dc800b0812015c05e83d70096029418b80170046004400a40178cba38641284015987a2f34067888e8023007c008888f04063e640668e5880232fe43558bee801f) (ReplayFast.packedGroup 0 0x144b280030042001402a80010036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27970 : (runProg 6 (evenMask 217) (s27970,get4 s27970 0) p27970).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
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
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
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
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 53] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 54] [60] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6511 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 57] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 58] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 57] [12] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 58] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 58] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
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
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h52 h60 h64 h72 h80 h84 h88 h103 h120 h124 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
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
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s27970 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3569,Z7773,(R u1 Z3 1)⟩,⟨Z883,Z4571,Z883,Z883⟩,⟨Z1788,(R Z5376 u84 84),Z1788,Z1788⟩,⟨(R u64 Z2445 64),Z6430,(R u64 Z2445 64),(R u64 Z2445 64)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3738,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R Z1169 u24 24),(R Z4932 u12 12),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1949,Z5546,Z1949,Z1949⟩,⟨(R u113 Z2614 113),(R Z6932 u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u88 (R u72 Z398 72) 88),Z4130,(R u88 (R u72 Z398 72) 88),(R u88 (R u72 Z398 72) 88)⟩,⟨Z1382,(R Z5077 u84 84),Z1382,Z1382⟩,⟨Z2159,(R Z5694 u120 120),Z2159,Z2159⟩,⟨(R Z2993 u124 124),(R Z7278 u52 52),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z561,Z4351,Z561,Z561⟩,⟨(R u29 Z1505 29),Z5230,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨Z2279,(R Z5858 u120 120),Z2279,Z2279⟩,⟨Z3335,Z7519,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3615,(R Z7834 u52 52),(R u65 Z30 65)⟩,⟨Z960,Z4615,Z960,Z960⟩,⟨Z1831,(R Z5423 u103 103),Z1831,Z1831⟩,⟨(R u49 Z2493 49),(R Z6579 u52 52),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3854,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u72 Z1230 72) 88),(R Z4977 u12 12),(R u88 (R u72 Z1230 72) 88),(R u88 (R u72 Z1230 72) 88)⟩,⟨Z1983,Z5593,Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R Z7010 u52 52),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z478,(R Z4175 u120 120),Z478,Z478⟩,⟨Z1407,Z5116,Z1407,Z1407⟩,⟨Z2186,Z5723,Z2186,Z2186⟩,⟨(R Z3049 u124 124),(R Z7371 u52 52),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z614 u80 80),(R Z4407 u120 120),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1552,Z5263,Z1552,Z1552⟩,⟨(R u45 Z2309 45),Z6062,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3385,Z7537,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3654,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨Z1857,(R Z5460 u120 120),Z1857,Z1857⟩,⟨(R u113 Z2517 113),Z6678,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1321,(R (R Z5008 u12 12) u120 120),Z1321,Z1321⟩,⟨Z2036,Z5620,Z2036,Z2036⟩,⟨(R Z2786 u120 120),Z7088,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z503,(R Z4222 u103 103),Z503,Z503⟩,⟨Z1440,Z5152,Z1440,Z1440⟩,⟨Z2222,Z5756,Z2222,Z2222⟩,⟨Z3202,(R Z7416 u80 80),Z3202,Z3202⟩⟩,⟨⟨Z714,Z4496,Z714,Z714⟩,⟨(R u127 (R u93 Z1594 93) 127),Z5296,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u45 Z2332 45),(R Z6234 u80 80),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3463,(R Z7582 u52 52),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3696,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1119 u24 24),(R Z4910 u12 12),(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u109 Z1905 109),Z5497,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u113 Z2556 113),Z6813,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z322 u8 8),(R Z4087 u12 12),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1347,(R Z5037 u12 12),Z1347,Z1347⟩,⟨(R u109 Z2115 109),Z5656,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u113 Z2921 113),Z7185,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z539,(R Z4295 u84 84),Z539,Z539⟩,⟨(R u29 Z1483 29),(R Z5188 u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2243,Z5800,Z2243,Z2243⟩,⟨(R u64 Z3278 64),(R (R Z7476 u52 52) u80 80),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R Z773 u80 80),Z4536,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1712,(R (R Z5348 u84 84) u120 120),Z1712,Z1712⟩,⟨(R u109 Z2364 109),(R (R Z6326 u52 52) u80 80),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3527,(R Z7720 u52 52),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3575,(R Z7785 u52 52),(R u1 Z18 1)⟩,⟨Z907,Z4584,Z907,Z907⟩,⟨(R Z1813 u103 103),(R Z5385 u84 84),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u64 Z2454 64),(R Z6511 u52 52),(R u64 Z2454 64),(R u64 Z2454 64)⟩⟩,⟨⟨(R (R Z167 u8 8) u12 12),Z3758,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R Z1173 u24 24),(R (R Z4946 u12 12) u84 84),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨(R (R Z2675 u120 120) u124 124),Z6950,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),Z4151,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1386,(R (R Z5084 u84 84) u120 120),Z1386,Z1386⟩,⟨Z2165,Z5708,Z2165,Z2165⟩,⟨Z2997,Z7309,Z2997,Z2997⟩⟩,⟨⟨Z593,(R Z4356 u120 120),Z593,Z593⟩,⟨(R u29 Z1509 29),Z5241,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R Z2289 u124 124),(R Z5970 u80 80),(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨Z3352,Z7524,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z35,Z3635,Z7846,Z35⟩,⟨(R Z983 u84 84),(R Z4627 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R Z1843 u52 52),Z5434,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u49 Z2505 49),Z6595,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z244,Z3860,Z244,Z244⟩,⟨Z1254,(R Z4986 u12 12),Z1254,Z1254⟩,⟨Z1996,Z5601,Z1996,Z1996⟩,⟨Z2749,Z7028,Z2749,Z2749⟩⟩,⟨⟨Z486,Z4184,Z486,Z486⟩,⟨Z1411,Z5127,Z1411,Z1411⟩,⟨Z2197,Z5732,Z2197,Z2197⟩,⟨(R u64 (R u60 Z3058 60) 64),(R Z7398 u80 80),(R u64 (R u60 Z3058 60) 64),(R u64 (R u60 Z3058 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4439 u103 103),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1556 29),Z5272,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2315 109),Z6106,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3413,Z7542,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3674,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1070 93),(R Z4694 u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1861,Z5471,Z1861,Z1861⟩,⟨Z2522,(R Z6725 u52 52),Z2522,Z2522⟩⟩,⟨⟨(R u72 Z287 72),(R Z4055 u12 12),(R u72 Z287 72),(R u72 Z287 72)⟩,⟨Z1329,(R Z5016 u12 12),Z1329,Z1329⟩,⟨Z2044,(R Z5627 u103 103),Z2044,Z2044⟩,⟨Z2810,Z7093,Z2810,Z2810⟩⟩,⟨⟨Z509,Z4231,Z509,Z509⟩,⟨(R (R Z1461 u84 84) u124 124),Z5160,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2229,Z5769,Z2229,Z2229⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7444 u80 80),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R Z721 u80 80),Z4514,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R Z1627 u24 24),Z5305,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u45 Z2336 45),(R Z6270 u52 52),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3469,(R Z7591 u52 52),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3712,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R Z4916 u12 12),Z1131,Z1131⟩,⟨Z1925,Z5516,Z1925,Z1925⟩,⟨Z2575,Z6841,Z2575,Z2575⟩⟩,⟨⟨(R u72 Z329 72),(R Z4096 u12 12),(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1354,(R (R Z5043 u12 12) u120 120),Z1354,Z1354⟩,⟨Z2133,Z5661,Z2133,Z2133⟩,⟨(R u113 Z2934 113),Z7206,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z544,(R Z4306 u84 84),Z544,Z544⟩,⟨(R u93 Z1487 93),(R Z5199 u84 84),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u60 Z2250 60),Z5809,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R u64 (R u60 Z3282 60) 64),Z7492,(R u64 (R u60 Z3282 60) 64),(R u64 (R u60 Z3282 60) 64)⟩⟩,⟨⟨Z787,Z4545,Z787,Z787⟩,⟨Z1736,(R Z5358 u84 84),Z1736,Z1736⟩,⟨(R u45 Z2386 45),Z6350,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3533,Z7734,Z3533,Z3533⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7804 u52 52),(R u65 Z22 65)⟩,⟨(R Z932 u84 84),Z4595,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1818,(R (R Z5395 u84 84) u103 103),Z1818,Z1818⟩,⟨Z2472,Z6535,Z2472,Z2472⟩⟩,⟨⟨(R u72 Z180 72),Z3773,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R u88 Z1180 88),(R Z4955 u12 12),(R u88 Z1180 88),(R u88 Z1180 88)⟩,⟨Z1968,(R Z5568 u120 120),Z1968,Z1968⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z6954,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4158 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1391,(R Z5098 u120 120),Z1391,Z1391⟩,⟨Z2176,Z5712,Z2176,Z2176⟩,⟨(R u60 Z3009 60),Z7313,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z600,Z4370,Z600,Z600⟩,⟨(R u93 Z1529 93),Z5248,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R Z2293 u124 124),Z5998,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3359,Z7528,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3642,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z988,(R (R Z4636 u103 103) u120 120),Z988,Z988⟩,⟨Z1849,Z5444,Z1849,Z1849⟩,⟨(R u113 Z2509 113),(R Z6631 u52 52),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨(R u93 Z1287 93),(R Z4997 u12 12),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2001,Z5608,Z2001,Z2001⟩,⟨Z2769,Z7054,Z2769,Z2769⟩⟩,⟨⟨Z492,Z4202,Z492,Z492⟩,⟨Z1415,Z5139,Z1415,Z1415⟩,⟨Z2210,Z5738,Z2210,Z2210⟩,⟨(R u64 (R u60 Z3065 60) 64),(R Z7403 u80 80),(R u64 (R u60 Z3065 60) 64),(R u64 (R u60 Z3065 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4452,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1580 93),(R Z5281 u120 120),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2321 109),Z6134,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨(R u93 Z1083 93),Z4703,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1865,(R Z5483 u103 103),Z1865,Z1865⟩,⟨(R u49 Z2532 49),(R Z6780 u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z293,(R Z4067 u12 12),Z293,Z293⟩,⟨Z1333,(R (R Z5025 u12 12) u120 120),Z1333,Z1333⟩,⟨(R Z2055 u8 8),Z5638,(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u64 Z2842 64),(R Z7139 u52 52),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨Z525,(R Z4238 u120 120),Z525,Z525⟩,⟨(R u29 Z1470 29),(R (R Z5168 u103 103) u120 120),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2235,(R Z5775 u120 120),Z2235,Z2235⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z7450 u80 80),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z731,Z4520,Z731,Z731⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5322 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2356 109),(R Z6295 u80 80),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3496,(R Z7620 u52 52),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),(R Z4923 u12 12),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1937,Z5527,Z1937,Z1937⟩,⟨(R u49 Z2590 49),(R Z6863 u52 52),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4104 u12 12),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1358,(R (R Z5052 u12 12) u120 120),Z1358,Z1358⟩,⟨Z2145,(R Z5668 u120 120),Z2145,Z2145⟩,⟨(R u60 Z2959 60),Z7211,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z548,Z4330,Z548,Z548⟩,⟨(R u93 Z1493 93),(R Z5206 u84 84),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u60 Z2259 60),(R Z5830 u103 103),(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3319,Z7496,Z3319,Z3319⟩⟩,⟨⟨(R (R Z802 u8 8) u12 12),Z4555,(R (R Z802 u8 8) u12 12),(R (R Z802 u8 8) u12 12)⟩,⟨Z1759,(R (R Z5365 u84 84) u103 103),Z1759,Z1759⟩,⟨(R u109 Z2409 109),(R Z6378 u52 52),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3539,Z7743,Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3595,(R Z7820 u52 52),(R u65 Z26 65)⟩,⟨Z942,(R Z4606 u120 120),Z942,Z942⟩,⟨Z1823,(R (R Z5404 u84 84) u120 120),Z1823,Z1823⟩,⟨(R (R Z2486 u80 80) u128 128),Z6558,(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z195 1),Z3827,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1187,(R Z4968 u12 12),Z1187,Z1187⟩,⟨Z1973,Z5575,Z1973,Z1973⟩,⟨(R u113 Z2713 113),Z6994,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z455,Z4167,Z455,Z455⟩,⟨Z1395,Z5108,Z1395,Z1395⟩,⟨Z2182,Z5718,Z2182,Z2182⟩,⟨(R u127 Z3042 127),Z7317,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩,⟨⟨Z607,(R Z4390 u103 103),Z607,Z607⟩,⟨(R u93 Z1533 93),Z5258,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2299 45),(R Z6042 u80 80),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3376,(R Z7533 u52 52),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3649,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1003,Z4656,Z1003,Z1003⟩,⟨Z1853,Z5454,Z1853,Z1853⟩,⟨(R u113 Z2513 113),(R Z6658 u52 52),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3876,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1307,(R (R Z5004 u12 12) u103 103),Z1307,Z1307⟩,⟨Z2031,Z5612,Z2031,Z2031⟩,⟨(R Z2781 u120 120),Z7084,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z499,Z4215,Z499,Z499⟩,⟨Z1424,Z5143,Z1424,Z1424⟩,⟨Z2214,Z5745,Z2214,Z2214⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7408 u80 80),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z688,Z4463,Z688,Z688⟩,⟨(R u93 Z1590 93),(R (R Z5288 u103 103) u120 120),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6154,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3456,(R Z7554 u52 52),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3686,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1114,(R Z4716 u120 120),Z1114,Z1114⟩,⟨Z1869,(R Z5490 u120 120),Z1869,Z1869⟩,⟨(R u113 Z2552 113),(R Z6800 u52 52),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,(R Z4079 u12 12),Z315,Z315⟩,⟨Z1342,(R (R Z5031 u12 12) u103 103),Z1342,Z1342⟩,⟨Z2083,(R Z5648 u120 120),Z2083,Z2083⟩,⟨(R (R Z2863 u24 24) u52 52),(R Z7158 u52 52),(R (R Z2863 u24 24) u52 52),(R (R Z2863 u24 24) u52 52)⟩⟩,⟨⟨(R Z533 u12 12),Z4247,(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u29 Z1476 29),(R Z5179 u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2239,(R Z5791 u103 103),Z2239,Z2239⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z7463 u80 80),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨Z748,Z4531,Z748,Z748⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5332 u84 84) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2360 109),(R Z6314 u80 80),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3505,(R Z7712 u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3729,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1148,(R Z4928 u12 12),Z1148,Z1148⟩,⟨Z1945,Z5536,Z1945,Z1945⟩,⟨(R u113 Z2604 113),Z6887,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u88 (R u72 Z389 72) 88),(R Z4116 u12 12),(R u88 (R u72 Z389 72) 88),(R u88 (R u72 Z389 72) 88)⟩,⟨Z1368,Z5064,Z1368,Z1368⟩,⟨Z2152,Z5678,Z2152,Z2152⟩,⟨Z2979,Z7257,Z2979,Z2979⟩⟩,⟨⟨Z556,(R Z4338 u103 103),Z556,Z556⟩,⟨Z1500,Z5220,Z1500,Z1500⟩,⟨Z2272,Z5845,Z2272,Z2272⟩,⟨Z3325,Z7515,Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4559 u103 103),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1763,(R (R Z5369 u84 84) u120 120),Z1763,Z1763⟩,⟨(R u109 Z2421 109),Z6406,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3563,(R Z7756 u52 52),Z3563,Z3563⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3570,(R Z7776 u52 52),(R u1 Z4 1)⟩,⟨Z894,Z4572,Z894,Z894⟩,⟨Z1789,(R Z5377 u84 84),Z1789,Z1789⟩,⟨(R u64 Z2447 64),Z6502,(R u64 Z2447 64),(R u64 Z2447 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3739,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1170 u24 24),(R (R Z4933 u12 12) u120 120),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z1950,(R Z5547 u120 120),Z1950,Z1950⟩,⟨(R u113 Z2615 113),Z6946,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z4131,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1383,(R Z5078 u84 84),Z1383,Z1383⟩,⟨Z2160,(R Z5698 u120 120),Z2160,Z2160⟩,⟨(R Z2994 u124 124),Z7285,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z562,Z4352,Z562,Z562⟩,⟨(R u29 Z1506 29),(R Z5231 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2281,(R Z5864 u120 120),Z2281,Z2281⟩,⟨Z3337,Z7520,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R Z7835 u52 52),(R u65 Z31 65)⟩,⟨Z962,Z4616,Z962,Z962⟩,⟨Z1833,Z5426,Z1833,Z1833⟩,⟨(R u49 Z2494 49),Z6582,(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3856,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u72 Z1235 72) 88),(R Z4980 u12 12),(R u88 (R u72 Z1235 72) 88),(R u88 (R u72 Z1235 72) 88)⟩,⟨Z1984,(R Z5594 u120 120),Z1984,Z1984⟩,⟨(R Z2731 u125 125),Z7011,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4176 u120 120),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1408,Z5117,Z1408,Z1408⟩,⟨Z2187,(R Z5727 u103 103),Z2187,Z2187⟩,⟨(R u64 (R u60 Z3053 60) 64),(R Z7377 u52 52),(R u64 (R u60 Z3053 60) 64),(R u64 (R u60 Z3053 60) 64)⟩⟩,⟨⟨(R Z616 u80 80),Z4427,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1553,(R Z5264 u120 120),Z1553,Z1553⟩,⟨(R u45 Z2312 45),(R Z6078 u52 52),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3386,Z7539,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3656,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1858,Z5462,Z1858,Z1858⟩,⟨(R u113 Z2518 113),Z6681,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u72 Z284 72),(R Z4051 u12 12),(R u72 Z284 72),(R u72 Z284 72)⟩,⟨Z1323,(R Z5010 u12 12),Z1323,Z1323⟩,⟨Z2038,(R Z5621 u120 120),Z2038,Z2038⟩,⟨Z2787,(R Z7089 u52 52),Z2787,Z2787⟩⟩,⟨⟨Z504,(R Z4223 u103 103),Z504,Z504⟩,⟨Z1442,(R Z5153 u120 120),Z1442,Z1442⟩,⟨Z2223,(R Z5762 u103 103),Z2223,Z2223⟩,⟨(R (R Z3205 u125 125) u128 128),(R (R Z7417 u52 52) u80 80),(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R Z718 u80 80),(R Z4499 u120 120),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5299 u120 120),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u45 Z2333 45),Z6242,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3464,Z7583,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3707,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1121 u24 24),(R Z4911 u12 12),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1906 109),(R Z5499 u120 120),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u113 Z2557 113),Z6831,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4088 u12 12),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1348,(R (R Z5038 u12 12) u120 120),Z1348,Z1348⟩,⟨(R u109 Z2116 109),Z5657,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u113 Z2927 113),(R Z7188 u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z541,(R Z4296 u84 84),Z541,Z541⟩,⟨(R u93 Z1484 93),(R Z5196 u84 84),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2244,(R Z5803 u120 120),Z2244,Z2244⟩,⟨(R u64 Z3279 64),(R Z7480 u80 80),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4538 u120 120),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1723,(R Z5350 u84 84),Z1723,Z1723⟩,⟨(R u109 Z2365 109),(R Z6330 u80 80),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3528,(R Z7721 u52 52),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3577,Z7789,(R u65 Z19 65)⟩,⟨Z926,(R Z4590 u103 103),Z926,Z926⟩,⟨(R Z1814 u103 103),(R (R Z5386 u84 84) u120 120),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u64 Z2455 64),Z6514,(R u64 Z2455 64),(R u64 Z2455 64)⟩⟩,⟨⟨(R u72 Z172 72),Z3759,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨(R u88 Z1175 88),(R (R Z4947 u12 12) u84 84),(R u88 Z1175 88),(R u88 Z1175 88)⟩,⟨Z1962,(R Z5555 u120 120),Z1962,Z1962⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z6951,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z4152,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1388,Z5091,Z1388,Z1388⟩,⟨Z2166,(R Z5709 u103 103),Z2166,Z2166⟩,⟨(R Z2998 u124 124),Z7310,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z594,Z4362,Z594,Z594⟩,⟨(R u29 Z1510 29),Z5242,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2290,Z5974,Z2290,Z2290⟩,⟨Z3353,(R Z7525 u52 52),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3637,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z984 u84 84),(R Z4631 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1846,Z5438,Z1846,Z1846⟩,⟨(R u113 Z2506 113),(R Z6606 u52 52),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z247,Z3861,Z247,Z247⟩,⟨(R u29 Z1255 29),(R (R Z4987 u12 12) u120 120),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,Z5603,Z1998,Z1998⟩,⟨Z2750,Z7029,Z2750,Z2750⟩⟩,⟨⟨Z488,(R Z4192 u84 84),Z488,Z488⟩,⟨Z1412,Z5128,Z1412,Z1412⟩,⟨Z2198,Z5733,Z2198,Z2198⟩,⟨(R u64 (R u60 Z3059 60) 64),(R Z7400 u80 80),(R u64 (R u60 Z3059 60) 64),(R u64 (R u60 Z3059 60) 64)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4443,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1564 29),(R Z5273 u120 120),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2317 109),(R Z6110 u80 80),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3417,Z7543,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3675,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1076 93),(R Z4695 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1862,Z5476,Z1862,Z1862⟩,⟨(R u49 Z2527 49),(R Z6742 u52 52),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u72 Z288 72),(R Z4056 u12 12),(R u72 Z288 72),(R u72 Z288 72)⟩,⟨Z1330,(R (R Z5017 u12 12) u120 120),Z1330,Z1330⟩,⟨Z2047,(R (R Z5628 u103 103) u120 120),Z2047,Z2047⟩,⟨(R u127 Z2828 127),(R Z7122 u52 52),(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨Z510,Z4234,Z510,Z510⟩,⟨(R (R Z1463 u84 84) u124 124),(R Z5161 u120 120),(R (R Z1463 u84 84) u124 124),(R (R Z1463 u84 84) u124 124)⟩,⟨Z2230,(R Z5770 u120 120),Z2230,Z2230⟩,⟨(R Z3209 u125 125),(R Z7445 u80 80),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨Z722,Z4515,Z722,Z722⟩,⟨(R u88 Z1637 88),(R Z5308 u120 120),(R u88 Z1637 88),(R u88 Z1637 88)⟩,⟨(R u45 Z2337 45),Z6274,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3471,Z7592,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3715,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1132 88),(R (R Z4917 u12 12) u120 120),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1928,(R Z5517 u120 120),Z1928,Z1928⟩,⟨(R u49 Z2587 49),(R Z6842 u52 52),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u72 Z331 72),(R Z4099 u12 12),(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1355,(R Z5045 u12 12),Z1355,Z1355⟩,⟨Z2136,Z5663,Z2136,Z2136⟩,⟨(R Z2942 u125 125),Z7207,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z545,(R Z4308 u84 84),Z545,Z545⟩,⟨(R u93 Z1489 93),(R (R Z5200 u84 84) u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2253,(R Z5812 u120 120),Z2253,Z2253⟩,⟨(R u64 (R u60 Z3283 60) 64),Z7493,(R u64 (R u60 Z3283 60) 64),(R u64 (R u60 Z3283 60) 64)⟩⟩,⟨⟨Z793,Z4546,Z793,Z793⟩,⟨Z1749,(R (R Z5359 u84 84) u120 120),Z1749,Z1749⟩,⟨(R u45 Z2393 45),Z6351,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3534,(R Z7735 u52 52),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R Z7805 u52 52),(R u65 Z23 65)⟩,⟨(R Z933 u84 84),Z4599,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1819,(R (R Z5399 u84 84) u120 120),Z1819,Z1819⟩,⟨(R Z2483 u80 80),Z6543,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨(R u72 Z185 72),Z3823,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R u88 Z1181 88),(R Z4961 u12 12),(R u88 Z1181 88),(R u88 Z1181 88)⟩,⟨Z1969,Z5570,Z1969,Z1969⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z6955,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4159 u103 103),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1392,Z5100,Z1392,Z1392⟩,⟨Z2177,(R Z5713 u120 120),Z2177,Z2177⟩,⟨(R Z3025 u63 63),(R Z7314 u52 52),(R Z3025 u63 63),(R Z3025 u63 63)⟩⟩,⟨⟨Z601,Z4379,Z601,Z601⟩,⟨(R u93 Z1530 93),Z5253,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R Z2294 u124 124),(R Z6006 u52 52),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨Z3372,Z7529,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,(R Z4643 u103 103),Z991,Z991⟩,⟨Z1850,Z5449,Z1850,Z1850⟩,⟨(R u113 Z2510 113),Z6634,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z265,Z3873,Z265,Z265⟩,⟨(R u93 Z1292 93),(R (R Z4998 u12 12) u120 120),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2002,(R Z5609 u103 103),Z2002,Z2002⟩,⟨Z2777,(R Z7068 u80 80),Z2777,Z2777⟩⟩,⟨⟨Z496,Z4211,Z496,Z496⟩,⟨(R u60 Z1417 60),(R Z5140 u103 103),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨Z2211,(R Z5739 u120 120),Z2211,Z2211⟩,⟨(R u60 Z3068 60),(R Z7404 u80 80),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4454 u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1581 93),Z5283,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2322 109),Z6138,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,Z7550,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3682,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1091,Z4704,Z1091,Z1091⟩,⟨Z1866,(R (R Z5484 u103 103) u120 120),Z1866,Z1866⟩,⟨(R u113 Z2549 113),(R Z6782 u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z298,(R Z4071 u12 12),Z298,Z298⟩,⟨Z1336,(R Z5027 u12 12),Z1336,Z1336⟩,⟨(R u72 Z2069 72),(R Z5639 u120 120),(R u72 Z2069 72),(R u72 Z2069 72)⟩,⟨Z2843,(R Z7146 u52 52),Z2843,Z2843⟩⟩,⟨⟨Z528,(R Z4239 u120 120),Z528,Z528⟩,⟨(R u29 Z1472 29),(R Z5170 u103 103),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2236,(R Z5779 u120 120),Z2236,Z2236⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z7453 u80 80),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨Z732,(R Z4523 u103 103),Z732,Z732⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5323 u84 84) u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2357 109),(R Z6298 u80 80),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3498,Z7625,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3721,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1136 88),(R Z4924 u12 12),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1939,(R Z5528 u120 120),Z1939,Z1939⟩,⟨(R u49 Z2591 49),(R Z6869 u52 52),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u72 Z380 72),(R (R Z4107 u12 12) u120 120),(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1359,(R Z5057 u84 84),Z1359,Z1359⟩,⟨Z2146,Z5670,Z2146,Z2146⟩,⟨(R u60 Z2962 60),(R Z7242 u52 52),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z550,Z4332,Z550,Z550⟩,⟨(R u93 Z1494 93),Z5213,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R Z2264 u12 12),(R (R Z5833 u103 103) u120 120),(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3320,Z7512,Z3320,Z3320⟩⟩,⟨⟨(R (R Z803 u8 8) u12 12),Z4556,(R (R Z803 u8 8) u12 12),(R (R Z803 u8 8) u12 12)⟩,⟨Z1760,(R Z5366 u84 84),Z1760,Z1760⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z6379 u52 52),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3540,(R Z7748 u52 52),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R Z7821 u52 52),(R u65 Z27 65)⟩,⟨Z943,(R Z4607 u120 120),Z943,Z943⟩,⟨Z1825,(R (R Z5408 u84 84) u120 120),Z1825,Z1825⟩,⟨(R (R Z2487 u80 80) u128 128),Z6559,(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1190,(R (R Z4971 u12 12) u103 103),Z1190,Z1190⟩,⟨Z1974,(R Z5577 u120 120),Z1974,Z1974⟩,⟨(R u113 Z2714 113),(R Z6995 u52 52),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z459,Z4171,Z459,Z459⟩,⟨Z1396,Z5110,Z1396,Z1396⟩,⟨Z2183,Z5719,Z2183,Z2183⟩,⟨(R u127 Z3043 127),(R Z7356 u52 52),(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩,⟨⟨Z611,(R Z4392 u103 103),Z611,Z611⟩,⟨(R u93 Z1534 93),(R Z5260 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2301 45),(R Z6043 u80 80),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3380,Z7534,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3651,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1011 u24 24) u52 52),(R Z4659 u120 120),(R (R Z1011 u24 24) u52 52),(R (R Z1011 u24 24) u52 52)⟩,⟨Z1854,Z5455,Z1854,Z1854⟩,⟨(R u113 Z2514 113),(R Z6662 u52 52),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3877,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1315,(R Z5005 u12 12),Z1315,Z1315⟩,⟨Z2032,(R Z5613 u120 120),Z2032,Z2032⟩,⟨(R Z2782 u120 120),Z7085,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z500,Z4216,Z500,Z500⟩,⟨(R u60 Z1426 60),(R Z5144 u120 120),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2215,(R Z5748 u120 120),Z2215,Z2215⟩,⟨Z3158,(R Z7409 u80 80),Z3158,Z3158⟩⟩,⟨⟨Z694,Z4471,Z694,Z694⟩,⟨(R u93 Z1591 93),(R Z5290 u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,Z6195,Z2329,Z2329⟩,⟨Z3458,(R Z7555 u52 52),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3688,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R Z1116 u24 24),(R Z4904 u12 12),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1870,Z5492,Z1870,Z1870⟩,⟨(R u113 Z2553 113),Z6801,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z316,(R Z4080 u12 12),Z316,Z316⟩,⟨Z1343,(R (R (R Z5032 u12 12) u103 103) u120 120),Z1343,Z1343⟩,⟨(R u45 Z2084 45),Z5653,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2893,(R Z7160 u52 52),Z2893,Z2893⟩⟩,⟨⟨(R Z534 u12 12),(R Z4270 u84 84),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u29 Z1477 29),Z5181,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2240,(R (R Z5792 u103 103) u120 120),Z2240,Z2240⟩,⟨(R u64 (R u60 Z3275 60) 64),(R (R Z7468 u52 52) u80 80),(R u64 (R u60 Z3275 60) 64),(R u64 (R u60 Z3275 60) 64)⟩⟩,⟨⟨Z750,Z4533,Z750,Z750⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5335 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2361 109),(R Z6315 u80 80),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3506,Z7713,Z3506,Z3506⟩⟩⟩,⟨⟨⟨Z139,Z3733,Z139,Z139⟩,⟨Z1160,(R (R Z4929 u12 12) u103 103),Z1160,Z1160⟩,⟨Z1946,Z5537,Z1946,Z1946⟩,⟨(R u113 Z2605 113),(R Z6895 u52 52),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u88 (R u72 Z391 72) 88),Z4123,(R u88 (R u72 Z391 72) 88),(R u88 (R u72 Z391 72) 88)⟩,⟨Z1369,Z5068,Z1369,Z1369⟩,⟨Z2156,(R Z5682 u103 103),Z2156,Z2156⟩,⟨Z2989,(R Z7259 u52 52),Z2989,Z2989⟩⟩,⟨⟨Z557,Z4343,Z557,Z557⟩,⟨(R u29 Z1501 29),Z5224,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨Z2273,(R Z5848 u120 120),Z2273,Z2273⟩,⟨Z3327,(R Z7516 u52 52),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4560 u103 103),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1765,(R Z5371 u84 84),Z1765,Z1765⟩,⟨(R u127 (R u109 Z2424 109) 127),Z6410,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3564,Z7760,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7779,(R u1 Z5 1)⟩,⟨Z904,(R Z4576 u120 120),Z904,Z904⟩,⟨Z1800,(R (R Z5378 u84 84) u120 120),Z1800,Z1800⟩,⟨(R u64 Z2452 64),Z6506,(R u64 Z2452 64),(R u64 Z2452 64)⟩⟩,⟨⟨(R Z165 u12 12),Z3741,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R Z1171 u24 24),(R Z4935 u12 12),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z1953,Z5549,Z1953,Z1953⟩,⟨(R u113 Z2616 113),Z6948,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z406,Z4147,Z406,Z406⟩,⟨Z1384,(R Z5079 u84 84),Z1384,Z1384⟩,⟨Z2161,Z5700,Z2161,Z2161⟩,⟨(R Z2995 u124 124),(R Z7293 u80 80),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z563,(R Z4354 u120 120),Z563,Z563⟩,⟨(R u29 Z1507 29),Z5237,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2283,Z5935,Z2283,Z2283⟩,⟨Z3339,Z7522,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3632,(R Z7840 u52 52),(R u65 Z32 65)⟩,⟨Z979,(R Z4623 u103 103),Z979,Z979⟩,⟨Z1836,(R Z5427 u120 120),Z1836,Z1836⟩,⟨(R u49 Z2497 49),Z6586,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3858,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u72 Z1241 72) 88),(R Z4981 u12 12),(R u88 (R u72 Z1241 72) 88),(R u88 (R u72 Z1241 72) 88)⟩,⟨Z1986,Z5598,Z1986,Z1986⟩,⟨Z2734,Z7017,Z2734,Z2734⟩⟩,⟨⟨(R Z483 u12 12),Z4182,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1409,(R Z5119 u103 103),Z1409,Z1409⟩,⟨Z2188,(R (R Z5728 u103 103) u120 120),Z2188,Z2188⟩,⟨(R u60 Z3055 60),(R Z7383 u52 52),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨(R Z617 u80 80),Z4434,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1554 29),Z5266,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2313 109),Z6082,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3390,(R Z7540 u52 52),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3671,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1056 29),(R Z4679 u120 120),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1859,Z5468,Z1859,Z1859⟩,⟨(R u113 Z2519 113),Z6682,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u72 Z285 72),(R Z4052 u12 12),(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1327,(R (R Z5013 u12 12) u103 103),Z1327,Z1327⟩,⟨Z2041,Z5623,Z2041,Z2041⟩,⟨Z2797,Z7091,Z2797,Z2797⟩⟩,⟨⟨Z506,(R Z4224 u103 103),Z506,Z506⟩,⟨Z1445,Z5155,Z1445,Z1445⟩,⟨Z2224,(R Z5763 u103 103),Z2224,Z2224⟩,⟨(R (R Z3206 u125 125) u128 128),(R Z7434 u80 80),(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R Z719 u80 80),Z4507,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨Z1606,Z5301,Z1606,Z1606⟩,⟨(R u45 Z2334 45),Z6250,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3465,Z7585,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3708,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1124 88),(R Z4912 u12 12),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨(R Z1920 u103 103),Z5501,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2558 113),(R Z6833 u52 52),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z325 u8 8),(R (R Z4091 u12 12) u103 103),(R Z325 u8 8),(R Z325 u8 8)⟩,⟨Z1349,(R Z5040 u12 12),Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z5658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u113 Z2928 113),Z7202,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z542,(R (R Z4298 u84 84) u120 120),Z542,Z542⟩,⟨(R u93 Z1485 93),(R Z5197 u84 84),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u60 Z2245 60),Z5805,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨(R u64 Z3280 64),(R Z7481 u80 80),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨Z780,(R Z4539 u120 120),Z780,Z780⟩,⟨Z1734,(R Z5352 u84 84),Z1734,Z1734⟩,⟨(R u45 Z2383 45),(R Z6331 u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3530,Z7724,Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7797 u52 52),(R u65 Z20 65)⟩,⟨(R Z930 u84 84),(R Z4591 u103 103),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1815,(R Z5388 u84 84),Z1815,Z1815⟩,⟨Z2457,Z6518,Z2457,Z2457⟩⟩,⟨⟨(R u72 Z174 72),Z3763,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u88 Z1177 88),(R (R (R Z4948 u12 12) u84 84) u120 120),(R u88 Z1177 88),(R u88 Z1177 88)⟩,⟨Z1963,Z5557,Z1963,Z1963⟩,⟨(R (R Z2677 u84 84) u120 120),Z6952,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R u1 Z421 1),Z4155,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1389,Z5093,Z1389,Z1389⟩,⟨Z2174,Z5710,Z2174,Z2174⟩,⟨Z2999,Z7311,Z2999,Z2999⟩⟩,⟨⟨Z595,Z4363,Z595,Z595⟩,⟨(R u93 Z1527 93),(R Z5243 u120 120),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R Z2291 u124 124),Z5978,(R Z2291 u124 124),(R Z2291 u124 124)⟩,⟨Z3355,Z7526,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3639,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z985 u84 84),(R Z4632 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1847,(R Z5439 u120 120),Z1847,Z1847⟩,⟨(R u113 Z2507 113),Z6610,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z255,Z3862,Z255,Z255⟩,⟨(R u93 Z1281 93),(R Z4989 u12 12),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,(R Z5604 u120 120),Z1999,Z1999⟩,⟨Z2754,Z7039,Z2754,Z2754⟩⟩,⟨⟨Z489,Z4194,Z489,Z489⟩,⟨Z1413,(R Z5134 u120 120),Z1413,Z1413⟩,⟨Z2199,(R Z5734 u120 120),Z2199,Z2199⟩,⟨(R u60 Z3062 60),(R Z7401 u80 80),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4447,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1565 29),Z5275,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2318 109),Z6126,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3422,Z7544,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1077 93),(R Z4696 u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1863,(R Z5477 u120 120),Z1863,Z1863⟩,⟨(R u49 Z2528 49),(R Z6773 u52 52),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4059 u12 12) u84 84),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨Z1331,(R Z5019 u12 12),Z1331,Z1331⟩,⟨(R Z2052 u8 8),Z5633,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u127 Z2831 127),Z7130,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨Z512,Z4235,Z512,Z512⟩,⟨(R (R Z1464 u84 84) u124 124),Z5163,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨Z2231,Z5772,Z2231,Z2231⟩,⟨(R u127 Z3254 127),(R Z7446 u80 80),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R u88 Z1643 88),(R Z5316 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u45 Z2338 45),Z6278,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3472,(R Z7612 u52 52),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3716,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1133 88),(R Z4919 u12 12),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1935,Z5519,Z1935,Z1935⟩,⟨(R u49 Z2588 49),(R Z6850 u52 52),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u72 Z332 72),(R Z4102 u12 12),(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1356,(R (R Z5047 u12 12) u120 120),Z1356,Z1356⟩,⟨Z2138,(R Z5664 u103 103),Z2138,Z2138⟩,⟨Z2946,Z7208,Z2946,Z2946⟩⟩,⟨⟨Z546,Z4326,Z546,Z546⟩,⟨(R u93 Z1490 93),(R Z5203 u84 84),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u60 Z2254 60),(R (R Z5819 u103 103) u120 120),(R u60 Z2254 60),(R u60 Z2254 60)⟩,⟨(R u64 Z3284 64),Z7494,(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩,⟨⟨(R (R Z798 u8 8) u12 12),Z4547,(R (R Z798 u8 8) u12 12),(R (R Z798 u8 8) u12 12)⟩,⟨Z1753,(R Z5363 u84 84),Z1753,Z1753⟩,⟨(R u45 Z2395 45),Z6358,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3536,Z7738,Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3593,Z7810,(R u65 Z24 65)⟩,⟨Z934,Z4603,Z934,Z934⟩,⟨Z1820,(R Z5401 u84 84),Z1820,Z1820⟩,⟨(R (R Z2484 u80 80) u128 128),(R Z6546 u52 52),(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩⟩,⟨⟨(R Z191 u84 84),Z3824,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u88 Z1183 88),(R (R Z4962 u12 12) u120 120),(R u88 Z1183 88),(R u88 Z1183 88)⟩,⟨Z1971,Z5572,Z1971,Z1971⟩,⟨(R u49 Z2682 49),Z6957,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4160 u103 103),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,Z5105,Z1393,Z1393⟩,⟨Z2178,Z5715,Z2178,Z2178⟩,⟨(R u127 Z3037 127),Z7315,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩,⟨⟨Z605,Z4382,Z605,Z605⟩,⟨(R u93 Z1531 93),(R Z5254 u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2297 45),Z6010,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3373,Z7531,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z992,Z4651,Z992,Z992⟩,⟨Z1851,(R Z5450 u120 120),Z1851,Z1851⟩,⟨(R u113 Z2511 113),Z6647,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨(R u93 Z1299 93),(R Z5002 u12 12),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2003,Z5610,Z2003,Z2003⟩,⟨Z2778,(R (R Z7076 u52 52) u80 80),Z2778,Z2778⟩⟩,⟨⟨Z497,Z4212,Z497,Z497⟩,⟨(R u60 Z1420 60),Z5141,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2212,Z5741,Z2212,Z2212⟩,⟨(R u64 (R u60 Z3071 60) 64),(R (R Z7405 u52 52) u80 80),(R u64 (R u60 Z3071 60) 64),(R u64 (R u60 Z3071 60) 64)⟩⟩,⟨⟨Z671,(R Z4455 u120 120),Z671,Z671⟩,⟨(R u93 Z1582 93),(R Z5286 u103 103),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2324 109),(R Z6146 u52 52),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R Z7552 u52 52),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3683,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1095,(R Z4714 u120 120),Z1095,Z1095⟩,⟨Z1867,(R Z5486 u103 103),Z1867,Z1867⟩,⟨(R u113 Z2550 113),(R (R Z6787 u52 52) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z300,(R Z4075 u12 12),Z300,Z300⟩,⟨Z1337,(R (R Z5029 u12 12) u103 103),Z1337,Z1337⟩,⟨(R u72 Z2071 72),(R Z5643 u120 120),(R u72 Z2071 72),(R u72 Z2071 72)⟩,⟨(R u64 Z2848 64),Z7148,(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z529,(R Z4240 u120 120),Z529,Z529⟩,⟨(R u29 Z1473 29),(R Z5174 u120 120),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2237,Z5781,Z2237,Z2237⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R Z7455 u52 52) u80 80),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z741,(R Z4524 u103 103),Z741,Z741⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5325 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2358 109),(R Z6306 u80 80),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3500,Z7702,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3722,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1137 88),(R Z4925 u12 12),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1940,Z5532,Z1940,Z1940⟩,⟨(R u113 Z2602 113),(R Z6871 u52 52),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u88 (R u72 Z382 72) 88),(R (R Z4108 u12 12) u120 120),(R u88 (R u72 Z382 72) 88),(R u88 (R u72 Z382 72) 88)⟩,⟨Z1360,Z5062,Z1360,Z1360⟩,⟨Z2150,Z5675,Z2150,Z2150⟩,⟨Z2965,Z7245,Z2965,Z2965⟩⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨(R u93 Z1496 93),Z5217,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2269,(R Z5839 u120 120),Z2269,Z2269⟩,⟨Z3321,Z7513,Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4557 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1761,(R Z5367 u84 84),Z1761,Z1761⟩,⟨(R u109 Z2412 109),Z6382,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3542,Z7749,Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3613,Z7824,(R u65 Z28 65)⟩,⟨Z957,(R Z4608 u120 120),Z957,Z957⟩,⟨Z1827,(R Z5410 u84 84),Z1827,Z1827⟩,⟨(R u49 Z2490 49),Z6563,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1193,(R Z4974 u12 12),Z1193,Z1193⟩,⟨Z1975,Z5579,Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7003 u52 52),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z466,Z4172,Z466,Z466⟩,⟨Z1402,(R Z5111 u120 120),Z1402,Z1402⟩,⟨Z2184,Z5720,Z2184,Z2184⟩,⟨(R u127 Z3044 127),Z7362,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩,⟨⟨(R Z612 u80 80),Z4403,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1535 93),Z5261,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2306 45),Z6046,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3382,Z7535,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3652,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1013 u52 52),(R Z4660 u120 120),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨Z1855,Z5458,Z1855,Z1855⟩,⟨(R u113 Z2515 113),(R Z6666 u52 52),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3878,(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1316,(R Z5006 u12 12),Z1316,Z1316⟩,⟨Z2033,Z5615,Z2033,Z2033⟩,⟨(R Z2783 u120 120),Z7086,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z501,Z4219,Z501,Z501⟩,⟨(R u60 Z1428 60),Z5146,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨Z2218,(R Z5753 u103 103),Z2218,Z2218⟩,⟨(R u64 Z3169 64),(R Z7412 u80 80),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z695,Z4487,Z695,Z695⟩,⟨(R u127 (R u93 Z1592 93) 127),Z5293,(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2330 45),(R Z6210 u52 52),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3460,Z7559,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3689,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1117 u24 24),(R (R Z4905 u12 12) u84 84),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1871,Z5494,Z1871,Z1871⟩,⟨(R u113 Z2554 113),Z6810,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z320,(R Z4082 u12 12),Z320,Z320⟩,⟨Z1344,(R (R Z5034 u12 12) u103 103),Z1344,Z1344⟩,⟨(R u45 Z2090 45),Z5654,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u49 Z2895 49),Z7165,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u12 12),(R Z4280 u84 84),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨(R u29 Z1479 29),(R Z5183 u120 120),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2241,(R Z5794 u103 103),Z2241,Z2241⟩,⟨(R u64 (R u60 Z3276 60) 64),(R Z7471 u80 80),(R u64 (R u60 Z3276 60) 64),(R u64 (R u60 Z3276 60) 64)⟩⟩,⟨⟨(R Z771 u80 80),Z4534,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5341 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2362 109),(R Z6318 u80 80),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3508,(R Z7718 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z1165,(R Z4930 u12 12),Z1165,Z1165⟩,⟨Z1947,(R Z5538 u120 120),Z1947,Z1947⟩,⟨(R u113 Z2612 113),Z6898,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u72 Z392 72),Z4124,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1380,(R Z5069 u120 120),Z1380,Z1380⟩,⟨Z2157,(R (R Z5683 u103 103) u120 120),Z2157,Z2157⟩,⟨Z2990,(R Z7266 u52 52),Z2990,Z2990⟩⟩,⟨⟨Z559,Z4347,Z559,Z559⟩,⟨(R u29 Z1502 29),Z5225,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2275,(R Z5853 u120 120),Z2275,Z2275⟩,⟨Z3328,Z7517,Z3328,Z3328⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4563,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R (R Z5374 u84 84) u103 103),Z1770,Z1770⟩,⟨Z2435,(R Z6426 u52 52),Z2435,Z2435⟩,⟨Z3566,Z7761,Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R Z7782 u52 52),(R u1 Z12 1)⟩,⟨Z906,Z4583,Z906,Z906⟩,⟨(R Z1812 u103 103),(R Z5380 u84 84),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2453,(R Z6510 u52 52),Z2453,Z2453⟩⟩,⟨⟨(R (R Z166 u8 8) u12 12),Z3756,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R Z1172 u24 24),(R (R Z4937 u12 12) u84 84),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z1954,(R Z5551 u103 103),Z1954,Z1954⟩,⟨(R u113 Z2617 113),Z6949,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z408 1),Z4148,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1385,(R Z5083 u84 84),Z1385,Z1385⟩,⟨Z2162,(R Z5703 u120 120),Z2162,Z2162⟩,⟨(R Z2996 u124 124),Z7307,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z564,(R Z4355 u120 120),Z564,Z564⟩,⟨(R u29 Z1508 29),(R Z5239 u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2286,Z5958,Z2286,Z2286⟩,⟨Z3351,Z7523,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3633,Z7844,(R u65 Z34 65)⟩,⟨Z980,(R Z4625 u103 103),Z980,Z980⟩,⟨(R Z1839 u52 52),Z5429,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u49 Z2498 49),Z6589,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u88 (R Z1249 u84 84) 88) u120 120),(R Z4985 u12 12),(R (R u88 (R Z1249 u84 84) 88) u120 120),(R (R u88 (R Z1249 u84 84) 88) u120 120)⟩,⟨Z1987,Z5599,Z1987,Z1987⟩,⟨Z2748,(R Z7022 u52 52),Z2748,Z2748⟩⟩,⟨⟨(R Z485 u12 12),Z4183,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1410,(R Z5123 u120 120),Z1410,Z1410⟩,⟨Z2189,(R Z5730 u103 103),Z2189,Z2189⟩,⟨(R u60 Z3056 60),Z7390,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z618,(R Z4438 u103 103),Z618,Z618⟩,⟨(R u29 Z1555 29),(R Z5269 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2314 109),Z6102,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3405,Z7541,Z3405,Z3405⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3672,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1057 29),Z4687,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1860,(R Z5469 u120 120),Z1860,Z1860⟩,⟨(R u113 Z2521 113),Z6683,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u72 Z286 72),(R Z4054 u12 12),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1328,(R Z5014 u12 12),Z1328,Z1328⟩,⟨Z2042,(R Z5626 u103 103),Z2042,Z2042⟩,⟨Z2803,Z7092,Z2803,Z2803⟩⟩,⟨⟨Z507,Z4227,Z507,Z507⟩,⟨Z1451,(R Z5157 u103 103),Z1451,Z1451⟩,⟨Z2225,(R (R Z5764 u103 103) u120 120),Z2225,Z2225⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7438 u52 52) u80 80),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z720 u80 80),Z4513,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u64 Z1625 64),(R Z5303 u120 120),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u45 Z2335 45),Z6258,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3467,Z7586,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3710,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1125 88),(R (R Z4913 u12 12) u103 103),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1924,(R Z5504 u120 120),Z1924,Z1924⟩,⟨Z2574,Z6834,Z2574,Z2574⟩⟩,⟨⟨(R u72 Z328 72),(R Z4095 u12 12),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1353,(R Z5042 u12 12),Z1353,Z1353⟩,⟨(R u109 Z2122 109),(R Z5659 u120 120),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2933 113),Z7205,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z543,(R (R Z4300 u84 84) u120 120),Z543,Z543⟩,⟨(R u93 Z1486 93),(R Z5198 u84 84),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u60 Z2248 60),(R Z5807 u120 120),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨(R u64 (R u60 Z3281 60) 64),Z7491,(R u64 (R u60 Z3281 60) 64),(R u64 (R u60 Z3281 60) 64)⟩⟩,⟨⟨Z781,(R Z4540 u120 120),Z781,Z781⟩,⟨Z1735,(R Z5353 u84 84),Z1735,Z1735⟩,⟨(R u45 Z2384 45),(R Z6334 u80 80),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3531,Z7725,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R Z7803 u52 52),(R u65 Z21 65)⟩,⟨(R Z931 u84 84),(R Z4592 u103 103),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R Z1817 u103 103),(R (R Z5392 u84 84) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2466,Z6533,Z2466,Z2466⟩⟩,⟨⟨(R u72 Z178 72),Z3767,(R u72 Z178 72),(R u72 Z178 72)⟩,⟨(R u88 Z1179 88),(R (R Z4950 u12 12) u84 84),(R u88 Z1179 88),(R u88 Z1179 88)⟩,⟨Z1966,(R Z5561 u103 103),Z1966,Z1966⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6953 u52 52),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z429,Z4156,Z429,Z429⟩,⟨Z1390,Z5097,Z1390,Z1390⟩,⟨Z2175,Z5711,Z2175,Z2175⟩,⟨(R u60 Z3002 60),Z7312,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨Z599,Z4364,Z599,Z599⟩,⟨(R u93 Z1528 93),Z5247,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R Z2292 u124 124),Z5986,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨Z3357,Z7527,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3641,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u84 84),(R (R Z4635 u103 103) u120 120),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1848,Z5441,Z1848,Z1848⟩,⟨(R u113 Z2508 113),(R Z6630 u52 52),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z256,Z3866,Z256,Z256⟩,⟨(R u93 Z1286 93),(R Z4991 u12 12),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2000,Z5606,Z2000,Z2000⟩,⟨Z2768,(R Z7047 u52 52),Z2768,Z2768⟩⟩,⟨⟨Z491,Z4195,Z491,Z491⟩,⟨Z1414,Z5138,Z1414,Z1414⟩,⟨Z2209,Z5736,Z2209,Z2209⟩,⟨(R u64 (R u60 Z3064 60) 64),(R Z7402 u80 80),(R u64 (R u60 Z3064 60) 64),(R u64 (R u60 Z3064 60) 64)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4451,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5280,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2319 109),Z6131,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3427,(R Z7546 u52 52),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3679,Z87,Z87⟩,⟨(R u93 Z1082 93),Z4702,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1864,Z5479,Z1864,Z1864⟩,⟨(R u49 Z2530 49),(R Z6779 u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z291,(R Z4064 u12 12),Z291,Z291⟩,⟨Z1332,(R Z5024 u12 12),Z1332,Z1332⟩,⟨(R Z2053 u8 8),(R Z5634 u120 120),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z7131 u52 52),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z524,Z4236,Z524,Z524⟩,⟨(R (R Z1465 u84 84) u124 124),(R Z5167 u103 103),(R (R Z1465 u84 84) u124 124),(R (R Z1465 u84 84) u124 124)⟩,⟨Z2232,Z5774,Z2232,Z2232⟩,⟨(R u127 Z3255 127),(R (R Z7447 u52 52) u80 80),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z729,Z4519,Z729,Z729⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5318 u84 84),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u45 Z2339 45),(R Z6294 u80 80),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3489,(R Z7618 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3718,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 Z1134 88),(R Z4922 u12 12),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1936,Z5522,Z1936,Z1936⟩,⟨(R u49 Z2589 49),(R Z6857 u52 52),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u72 Z334 72),(R Z4103 u12 12),(R u72 Z334 72),(R u72 Z334 72)⟩,⟨Z1357,(R Z5049 u12 12),Z1357,Z1357⟩,⟨Z2140,Z5667,Z2140,Z2140⟩,⟨(R u60 Z2958 60),(R Z7209 u52 52),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z547,Z4327,Z547,Z547⟩,⟨(R u93 Z1491 93),(R (R Z5204 u84 84) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u60 Z2256 60),(R (R Z5828 u103 103) u120 120),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3317,(R Z7495 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R (R Z799 u8 8) u12 12),Z4548,(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨Z1755,(R Z5364 u84 84),Z1755,Z1755⟩,⟨(R u45 Z2397 45),Z6370,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3538,(R Z7742 u52 52),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R Z7818 u52 52),(R u65 Z25 65)⟩,⟨Z941,Z4604,Z941,Z941⟩,⟨Z1822,(R Z5403 u84 84),Z1822,Z1822⟩,⟨(R (R Z2485 u80 80) u128 128),Z6550,(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩⟩,⟨⟨Z194,Z3826,Z194,Z194⟩,⟨(R u88 Z1184 88),(R Z4964 u12 12),(R u88 Z1184 88),(R u88 Z1184 88)⟩,⟨Z1972,(R Z5573 u120 120),Z1972,Z1972⟩,⟨(R u113 Z2708 113),(R Z6986 u52 52),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4163,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R Z5107 u103 103),Z1394,Z1394⟩,⟨Z2181,(R Z5717 u103 103),Z2181,Z2181⟩,⟨(R u127 Z3038 127),Z7316,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩,⟨⟨Z606,Z4384,Z606,Z606⟩,⟨(R u93 Z1532 93),Z5256,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2298 45),Z6014,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3375,Z7532,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3647,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z997,Z4655,Z997,Z997⟩,⟨Z1852,Z5452,Z1852,Z1852⟩,⟨(R u113 Z2512 113),(R Z6654 u52 52),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z268 u8 8),Z3875,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1304,(R Z5003 u12 12),Z1304,Z1304⟩,⟨Z2030,Z5611,Z2030,Z2030⟩,⟨Z2780,Z7082,Z2780,Z2780⟩⟩,⟨⟨Z498,Z4214,Z498,Z498⟩,⟨(R u60 Z1422 60),Z5142,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨Z2213,(R Z5743 u120 120),Z2213,Z2213⟩,⟨(R u60 (R Z3076 u52 52) 60),(R Z7407 u80 80),(R u60 (R Z3076 u52 52) 60),(R u60 (R Z3076 u52 52) 60)⟩⟩,⟨⟨Z682,(R Z4456 u120 120),Z682,Z682⟩,⟨(R u127 (R u93 Z1583 93) 127),(R Z5287 u103 103),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u109 Z2326 109),Z6150,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R Z7553 u52 52),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3684,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1105,(R Z4715 u120 120),Z1105,Z1105⟩,⟨Z1868,Z5489,Z1868,Z1868⟩,⟨(R u113 Z2551 113),Z6798,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z314,(R Z4078 u12 12),Z314,Z314⟩,⟨Z1341,(R (R Z5030 u12 12) u103 103),Z1341,Z1341⟩,⟨(R u72 Z2074 72),Z5645,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨(R u64 Z2854 64),(R Z7152 u52 52),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z531,Z4246,Z531,Z531⟩,⟨(R u29 Z1474 29),Z5176,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2238,(R Z5784 u120 120),Z2238,Z2238⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R Z7462 u52 52) u80 80),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z747,Z4527,Z747,Z747⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5329 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2359 109),(R Z6311 u80 80),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3501,(R Z7706 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3725,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1146,(R Z4926 u12 12),Z1146,Z1146⟩,⟨Z1943,Z5535,Z1943,Z1943⟩,⟨(R u113 Z2603 113),Z6876,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u88 (R u72 Z385 72) 88),(R Z4115 u12 12),(R u88 (R u72 Z385 72) 88),(R u88 (R u72 Z385 72) 88)⟩,⟨Z1362,Z5063,Z1362,Z1362⟩,⟨Z2151,(R Z5676 u120 120),Z2151,Z2151⟩,⟨Z2978,(R Z7251 u52 52),Z2978,Z2978⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5218 u120 120),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2270,(R Z5843 u120 120),Z2270,Z2270⟩,⟨Z3323,Z7514,Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4558 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1762,(R Z5368 u84 84),Z1762,Z1762⟩,⟨(R u127 (R u109 Z2420 109) 127),Z6387,(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3543,(R Z7754 u52 52),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3614,Z7825,(R u65 Z29 65)⟩,⟨Z959,Z4614,Z959,Z959⟩,⟨Z1829,(R (R Z5413 u84 84) u120 120),Z1829,Z1829⟩,⟨(R u49 Z2492 49),(R Z6578 u52 52),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3832,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1200,(R (R Z4975 u12 12) u120 120),Z1200,Z1200⟩,⟨Z1976,(R Z5582 u120 120),Z1976,Z1976⟩,⟨(R u113 Z2720 113),Z7004,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z469,(R Z4174 u120 120),Z469,Z469⟩,⟨Z1406,Z5113,Z1406,Z1406⟩,⟨Z2185,(R Z5721 u120 120),Z2185,Z2185⟩,⟨Z3045,(R Z7364 u52 52),Z3045,Z3045⟩⟩,⟨⟨(R Z613 u80 80),Z4404,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1536 93),Z5262,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2307 45),Z6058,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3384,Z7536,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3653,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1015 u24 24) u52 52),Z4667,(R (R Z1015 u24 24) u52 52),(R (R Z1015 u24 24) u52 52)⟩,⟨Z1856,Z5459,Z1856,Z1856⟩,⟨(R u113 Z2516 113),Z6674,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u72 Z275 72),Z3879,(R u72 Z275 72),(R u72 Z275 72)⟩,⟨Z1318,(R Z5007 u12 12),Z1318,Z1318⟩,⟨Z2035,Z5619,Z2035,Z2035⟩,⟨(R Z2784 u120 120),Z7087,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z502,Z4220,Z502,Z502⟩,⟨(R u60 Z1431 60),Z5148,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨Z2219,Z5755,Z2219,Z2219⟩,⟨Z3183,(R Z7415 u80 80),Z3183,Z3183⟩⟩,⟨⟨Z696,Z4495,Z696,Z696⟩,⟨(R u93 Z1593 93),(R Z5294 u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z6214,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3462,Z7580,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1118 u24 24),(R Z4906 u12 12),(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z1873 45),(R Z5495 u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),(R Z6812 u52 52),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z321 u8 8),(R Z4084 u12 12),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1345,(R Z5036 u12 12),Z1345,Z1345⟩,⟨(R u109 Z2110 109),(R Z5655 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u49 Z2901 49),Z7174,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z537 u12 12),(R Z4294 u84 84),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1481 29),Z5185,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨Z2242,(R Z5798 u120 120),Z2242,Z2242⟩,⟨(R u64 (R u60 Z3277 60) 64),(R (R Z7474 u52 52) u80 80),(R u64 (R u60 Z3277 60) 64),(R u64 (R u60 Z3277 60) 64)⟩⟩,⟨⟨(R Z772 u80 80),Z4535,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5345 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2363 109),(R Z6323 u80 80),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3512,(R Z7719 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3737,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1167,(R Z4931 u12 12),Z1167,Z1167⟩,⟨Z1948,Z5540,Z1948,Z1948⟩,⟨(R u113 Z2613 113),Z6918,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u88 (R u72 Z395 72) 88),(R Z4128 u84 84),(R u88 (R u72 Z395 72) 88),(R u88 (R u72 Z395 72) 88)⟩,⟨Z1381,Z5071,Z1381,Z1381⟩,⟨Z2158,(R Z5689 u120 120),Z2158,Z2158⟩,⟨Z2991,Z7269,Z2991,Z2991⟩⟩,⟨⟨Z560,Z4350,Z560,Z560⟩,⟨(R u29 Z1503 29),(R Z5227 u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨Z2277,Z5855,Z2277,Z2277⟩,⟨Z3333,Z7518,Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4567,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1787,(R Z5375 u84 84),Z1787,Z1787⟩,⟨Z2444,(R Z6427 u52 52),Z2444,Z2444⟩,⟨Z3568,(R Z7770 u52 52),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27970 ok27970)
