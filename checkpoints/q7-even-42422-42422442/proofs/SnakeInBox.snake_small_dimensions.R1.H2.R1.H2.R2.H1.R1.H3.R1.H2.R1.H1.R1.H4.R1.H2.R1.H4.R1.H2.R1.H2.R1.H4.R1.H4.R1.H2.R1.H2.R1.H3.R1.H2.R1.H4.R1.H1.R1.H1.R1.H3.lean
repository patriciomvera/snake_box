import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s37113 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 7231862345302922264590) (lf 57349)) (node (lf 125906229436549) (lf 810742500590780460) (lf 140750776631366) (lf 125906229436549)) (node (lf 8412670172895966150788) (lf 819750794927980590) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 828747553654112278) (lf 1892581) (lf 1892581))) (node (node (lf 13356032135) (lf 3162467) (lf 8560226080294565445652) (lf 13356032135)) (node (lf 1062952877763625100) (lf 1135023663994601556) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 59928820162629) (lf 1008906378532208694) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726059) (lf 891813891691561016) (lf 15906726059) (lf 15906726059))) (node (node (lf 6420178585566483398790) (lf 734173611149213724) (lf 8560118002699601379364) (lf 6420178585566483398790)) (node (lf 34638441930775) (lf 7527172387765978988572) (lf 34638441930775) (lf 34638441930775)) (node (lf 48933972254741) (lf 15033172046) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727329415253) (lf 138005084799064) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118208171532435) (lf 918844288233209928) (lf 8560172056890246201400) (lf 118208171532435)) (node (lf 4094009373) (lf 10603839518) (lf 4094009373) (lf 4094009373)) (node (lf 1663131) (lf 828747552983023628) (lf 1663131) (lf 1663131)) (node (lf 17249067261) (lf 9002893888271801679880) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335429) (lf 3506497) (lf 7305793436785970806798) (lf 1335429)) (node (lf 319525) (lf 954858788178526254) (lf 1062977062656868440) (lf 319525)) (node (lf 1035937878814244998) (lf 918829986730311726) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7852597349) (lf 747687708499165220) (lf 7852597349) (lf 7852597349))) (node (node (lf 5033287691) (lf 3482023) (lf 8560027923010472411158) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 7822131141761518780444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707854109071898132676) (lf 7822338327135587500096) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906676909) (lf 891820488761327684) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 1008895937332641822) (lf 9076689887159191650340) (lf 1204243)) (node (lf 135801968320663) (lf 117658213859356) (lf 135801968320663) (lf 135801968320663)) (node (lf 9003002017000365523092) (lf 138553498501216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 1099008061853302892) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 1269787) (lf 1135019264605519939) (lf 9002947957855609290808) (lf 1269787)) (node (lf 4362592287) (lf 7895990184446622285868) (lf 4362592287) (lf 4362592287)) (node (lf 15101304989) (lf 1130537656284774412) (lf 15101304989) (lf 15101304989)) (node (lf 3318163) (lf 140746615881736) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483200005) (lf 3391821) (lf 9076861011850404134926) (lf 2483200005)) (node (lf 466953) (lf 100065222443062) (lf 466953) (lf 466953)) (node (lf 44535120437257) (lf 8264961099116549947444) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 1062939682415673380) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3416479) (lf 1153029266813255702) (lf 112709673787531)) (node (lf 8929043885775664726162) (lf 6641611578635998052380) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1712209) (lf 8265105220901695832128) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 140754334285892) (lf 17114718439) (lf 17114718439))) (node (node (lf 14295408787) (lf 1008913530458210348) (lf 1153049058962374692) (lf 14295408787)) (node (lf 105565532897460) (lf 7527055295275178770462) (lf 105565532897460) (lf 105565532897460)) (node (lf 122609976533143) (lf 1130494775062216712) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204310192311) (lf 6124958618387998687240) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 14362001475) (lf 8560181070686570725444) (lf 1302559)) (node (lf 9371810785588483047582) (lf 7822284272944942678060) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523603999) (lf 936833944174329870) (lf 8523603999) (lf 8523603999)) (node (lf 3211535) (lf 8560027917512914272268) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4764803079) (lf 3539287) (lf 747678907909849108) (lf 4764803079)) (node (lf 7315234859) (lf 1008916277358231624) (lf 7315234859) (lf 7315234859)) (node (lf 128106595131529) (lf 9298167918430513791028) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257831) (lf 1130517866820010022) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046286980775231620) (lf 95668451541038) (lf 9076861016248450646038) (lf 7527046286980775231620)) (node (lf 134702322573461) (lf 9371756723147742019612) (lf 134702322573461) (lf 134702322573461)) (node (lf 1008921229187940496) (lf 7896161336625625464904) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1153052362330144976) (lf 138002668650576) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 47832447049751) (lf 1144013272338382900) (lf 8560226090190170095654) (lf 47832447049751)) (node (lf 2056383) (lf 864777995108745246) (lf 2056383) (lf 2056383)) (node (lf 1549291054346960968) (lf 1130534357481406472) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 14020088513050138345532) (lf 8560036922513145774088) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1843393) (lf 1134992877669023772) (lf 140750642413636) (lf 1843393)) (node (lf 97926681115943860034904130) (lf 9298077842039919706156) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 15101305041) (lf 891797948303196180) (lf 15101305041) (lf 15101305041)) (node (lf 3522845) (lf 1062926485121859596) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 548869) (lf 3277107) (lf 8560027918612425900046) (lf 548869)) (node (lf 1026919682161262724) (lf 918828891647868972) (lf 1153051260267364422) (lf 1026919682161262724)) (node (lf 47834057990151) (lf 9371765740242601426990) (lf 47834057990151) (lf 47834057990151)) (node (lf 1876131) (lf 1130512368188047382) (lf 1876131) (lf 1876131))) (node (node (lf 9731907719) (lf 3211625) (lf 1098959680724205588) (lf 9731907719)) (node (lf 7449468967) (lf 1144037460319125600) (lf 7449468967) (lf 7449468967)) (node (lf 100344827939109294114947140) (lf 8265105215404137693238) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 101165472350264) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 783713206245908614) (lf 10940022812) (lf 1153022670682914852) (lf 783713206245908614)) (node (lf 65424633258007) (lf 7822338307344378200092) (lf 65424633258007) (lf 65424633258007)) (node (lf 102762974726248130400632900) (lf 17046683726) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936101522781798452) (lf 1062977065811017832) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7896026205551422750854) (lf 954873077803057187) (lf 9076680890955053170744) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 9298113863140357341214) (lf 12953559213) (lf 12953559213)) (node (lf 6510321741) (lf 891797947766325260) (lf 6510321741) (lf 6510321741)) (node (lf 17249050849) (lf 8560181037701221892104) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1335431) (lf 3195205) (lf 9002893891570336563214) (lf 1335431)) (node (lf 466983) (lf 1144009972528431150) (lf 1071986461069115480) (lf 466983)) (node (lf 44535120453701) (lf 963865983540903982) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315693605) (lf 882795697320525860) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624270987) (lf 3228021) (lf 747680007421476886) (lf 13624270987)) (node (lf 532525) (lf 9371657643955939688476) (lf 532525) (lf 532525)) (node (lf 8707854107422429315212) (lf 9298077853035035983936) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127590605) (lf 107762542116932) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5570224147) (lf 783720904101576748) (lf 8707800041680603316260) (lf 5570224147)) (node (lf 9076626847213796245654) (lf 139648446742556) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48934106587159) (lf 85221278965768) (lf 48934106587159) (lf 48934106587159)) (node (lf 69826975260759) (lf 140754334613612) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1302683) (lf 117653516173379) (lf 1071957873766629432) (lf 1302683)) (node (lf 4228243487) (lf 7084360466799689891884) (lf 4228243487) (lf 4228243487)) (node (lf 16980353229) (lf 1130485979371716622) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 9003074032256896827400) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000343173) (lf 3178833) (lf 6789077440436839301140) (lf 10000343173)) (node (lf 1400875) (lf 12214992950) (lf 1400875) (lf 1400875)) (node (lf 57730333810761) (lf 8265006135112823734324) (lf 57730333810761) (lf 57730333810761)) (node (lf 7986815079) (lf 1130537657895387172) (lf 7986815079) (lf 7986815079))) (node (node (lf 95117487743109) (lf 3539325) (lf 9002902903167637831702) (lf 95117487743109)) (node (lf 64324987412501) (lf 783712102304301084) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750395977) (lf 138551351017536) (lf 53331750395977) (lf 53331750395977)) (node (lf 140203773452463) (lf 138001997561926) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14295474325) (lf 900815593925050414) (lf 7305739406784581795878) (lf 14295474325)) (node (lf 516147) (lf 9371729702649489375262) (lf 516147) (lf 516147)) (node (lf 1108007568553951382) (lf 1130511267736879112) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1144050111280234678) (lf 6125057697579801018376) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10671546511) (lf 17046683715) (lf 1153030369411907652) (lf 10671546511)) (node (lf 17248559289) (lf 9298023798844391161900) (lf 17248559289) (lf 17248559289)) (node (lf 17114587351) (lf 1062934733740933134) (lf 17114587351) (lf 17114587351)) (node (lf 3195157) (lf 1153012773467504652) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3293529) (lf 7674674278363839266836) (lf 2617434119)) (node (lf 7315234829) (lf 112159850348620) (lf 7315234829) (lf 7315234829)) (node (lf 8560226109437932765320) (lf 9372080995515052818484) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16577781959) (lf 1130531060959739942) (lf 16577781959) (lf 16577781959))) (node (node (lf 43432789794827) (lf 109964250185800) (lf 7305658340891777351716) (lf 43432789794827)) (node (lf 134702591025301) (lf 7896026204447548293148) (lf 134702591025301) (lf 134702591025301)) (node (lf 5839151123) (lf 138551887888456) (lf 5839151123) (lf 5839151123)) (node (lf 140753462165712) (lf 1130533262801600592) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 10256777044238822162438) (lf 1144014371850010678) (lf 1062940778773020710) (lf 10256777044238822162438)) (node (lf 1400987) (lf 105563719991326) (lf 1400987) (lf 1400987)) (node (lf 1810643) (lf 1130538755527983112) (lf 1810643) (lf 1810643)) (node (lf 9445872513900345000124) (lf 7231952413996934955016) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 352291) (lf 810734804009386014) (lf 1153051260133146692) (lf 352291)) (node (lf 97926681115943859833552900) (lf 11543363628) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 843877) (lf 137998642118676) (lf 843877) (lf 843877)) (node (lf 3473695) (lf 9076861010750892507148) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 747675609374965774) (lf 155659)) (node (lf 100617059360903) (lf 11543904300) (lf 1062963868517204048) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 8265006131814288850990) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 1044920335768289302) (lf 1892515) (lf 1892515))) (node (node (lf 110510650499205) (lf 3195245) (lf 1153049057888632852) (lf 110510650499205)) (node (lf 131403384971431) (lf 6346391615862070296604) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886871749) (lf 138550679928886) (lf 130305886871749) (lf 130305886871749)) (node (lf 16980484331) (lf 1062950677531951160) (lf 16980484331) (lf 16980484331))) (node (node (lf 9731956873) (lf 878296495940796446) (lf 8560172045895129923620) (lf 9731956873)) (node (lf 101717107957927) (lf 9371864809538799108124) (lf 101717107957927) (lf 101717107957927)) (node (lf 134705007206597) (lf 123159530176596) (lf 134705007206597) (lf 134705007206597)) (node (lf 134706483601589) (lf 1099005862830047336) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237129) (lf 13422362691) (lf 8560181064089500958776) (lf 1237129)) (node (lf 16980091061) (lf 123155906297886) (lf 16980091061) (lf 16980091061)) (node (lf 8389369941) (lf 85221547114508) (lf 8389369941) (lf 8389369941)) (node (lf 3162371) (lf 8560226073697495678984) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 936826793724870670) (lf 7158066364012550996100)) (node (lf 7046897703) (lf 98965710815284) (lf 140753863868504) (lf 7046897703)) (node (lf 48933703852103) (lf 117659421818926) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443580645) (lf 891802894427799588) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957888523) (lf 3252619) (lf 7305739397988488773654) (lf 24740957888523)) (node (lf 3557187603) (lf 7379472334386467536924) (lf 3557187603) (lf 3557187603)) (node (lf 61028331806791) (lf 1008911876090347584) (lf 61028331806791) (lf 61028331806791)) (node (lf 9298226494919463764140) (lf 1062957274601717828) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 46731190509587) (lf 864785697394393132) (lf 1153035864822644772) (lf 46731190509587)) (node (lf 35737953558581) (lf 7084324430306089467934) (lf 35737953558581) (lf 35737953558581)) (node (lf 65426781003799) (lf 1130480481410842632) (lf 65426781003799) (lf 65426781003799)) (node (lf 69826975031351) (lf 140754334629998) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537050976269) (lf 138546787237955) (lf 8707908139066776682552) (lf 33537050976269)) (node (lf 12953575599) (lf 8264952087519248678956) (lf 12953575599) (lf 12953575599)) (node (lf 6510338135) (lf 747682759824424974) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 6051171644292049518604) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074117765) (lf 3162451) (lf 6789140490831622602772) (lf 11074117765)) (node (lf 11745468587) (lf 105562780581952) (lf 11745468587) (lf 11745468587)) (node (lf 114912455614661) (lf 7527172400960118521908) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449927751) (lf 140754334023716) (lf 7449927751) (lf 7449927751))) (node (node (lf 95118293049477) (lf 3506559) (lf 1044917583902081046) (lf 95118293049477)) (node (lf 64324987297813) (lf 9371729701549977747484) (lf 64324987297813) (lf 64324987297813)) (node (lf 123709085556937) (lf 7896125307828606435400) (lf 123709085556937) (lf 123709085556937)) (node (lf 16040960209) (lf 1130533262130511942) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516339626117) (lf 107214061289518) (lf 9002839861568947552294) (lf 99516339626117)) (node (lf 1564861) (lf 98966650126366) (lf 1564861) (lf 1564861)) (node (lf 53332287348821) (lf 1130517864806744072) (lf 53332287348821) (lf 53332287348821)) (node (lf 1040507) (lf 8560027915313891016712) (lf 1040507) (lf 1040507))) (node (node (lf 1302673) (lf 774704907478728732) (lf 8781587035567761784900) (lf 1302673)) (node (lf 614467) (lf 7896107278036934131756) (lf 614467) (lf 614467)) (node (lf 53332690018385) (lf 1130537656418992142) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277079) (lf 7305793435686459179020) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3490139) (lf 9002839851673342902292) (lf 10134560903)) (node (lf 130304812884133) (lf 1135019265948090444) (lf 130304812884133) (lf 130304812884133)) (node (lf 5302231115) (lf 8265006136212335362102) (lf 5302231115) (lf 5302231115)) (node (lf 1621353597059760200) (lf 1130534359494672422) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 9961448981879698046982) (lf 13087408206) (lf 8707610890496253411364) (lf 9961448981879698046982)) (node (lf 6936804533563976614036) (lf 9371765730346996776988) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 117661435084876) (lf 14295916691) (lf 14295916691)) (node (lf 7986896979) (lf 1130537660848177232) (lf 7986896979) (lf 7986896979))) (node (node (lf 12282159251) (lf 954868679756505152) (lf 8781695105466144456742) (lf 12282159251)) (node (lf 1548349) (lf 900806792127774750) (lf 1548349) (lf 1548349)) (node (lf 1827027) (lf 698136016963354636) (lf 1827027) (lf 1827027)) (node (lf 14093884496544902398014) (lf 8707691939896383438856) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400995) (lf 918821195066474526) (lf 8707800060372300988486) (lf 1400995)) (node (lf 125908377215173) (lf 8265105209906579554348) (lf 125908377215173) (lf 125908377215173)) (node (lf 876647) (lf 1130533258775068692) (lf 876647) (lf 876647)) (node (lf 3227941) (lf 9002677718788222386190) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7231952417295469838350) (lf 77978150488493595035746308)) (node (lf 1035927981531652258) (lf 864786795630952494) (lf 140751447720016) (lf 1035927981531652258)) (node (lf 127007083520135) (lf 900815588220796974) (lf 127007083520135) (lf 127007083520135)) (node (lf 1990819) (lf 1071941933532561430) (lf 1990819) (lf 1990819))) (node (node (lf 1138699) (lf 3244399) (lf 7231862349700968775702) (lf 1138699)) (node (lf 1071961176664260774) (lf 7084261378811794538524) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306155323533) (lf 900825483825446976) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104127639725) (lf 1130537659237564472) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 114908697043081) (lf 864777994370547742) (lf 8560181053094384680996) (lf 114908697043081)) (node (lf 100617327796375) (lf 1144000075715428380) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098999269653364932) (lf 123159664394326) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 140753058619496) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1515669) (lf 112163272900684) (lf 1153030368606601272) (lf 1515669)) (node (lf 9298023808193998979228) (lf 9372080983420424912926) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 8389369885) (lf 1062934733606715404) (lf 8389369885) (lf 8389369885)) (node (lf 3227907) (lf 1044909887320686600) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2483101701) (lf 3260743) (lf 1062927584633487374) (lf 2483101701)) (node (lf 860197) (lf 1144013271063314484) (lf 9076897092324469669996) (lf 860197)) (node (lf 48933166964745) (lf 138550143057966) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676933) (lf 90168208588836) (lf 15906676933) (lf 15906676933))) (node (node (lf 42334217805837) (lf 3187075) (lf 9076626829067826954262) (lf 42334217805837)) (node (lf 12148170899) (lf 8264916049926136627228) (lf 12148170899) (lf 12148170899)) (node (lf 61028197556239) (lf 8265096213702441074752) (lf 61028197556239) (lf 61028197556239)) (node (lf 69826438094895) (lf 1130537660042870852) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10182981046450943836164) (lf 918841537910636588) (lf 8707908128071660404772) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 8264916051025648255006) (lf 106115288719541) (lf 106115288719541)) (node (lf 135804116164807) (lf 698140414741495816) (lf 135804116164807) (lf 135804116164807)) (node (lf 140204310421687) (lf 7305541231908302716936) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10537312397) (lf 963886881576763476) (lf 1153052358839484472) (lf 10537312397)) (node (lf 17114325175) (lf 819749695416352812) (lf 17114325175) (lf 17114325175)) (node (lf 8523604055) (lf 882790748645785614) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 7231862344203410636812) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 738671708655091732) (lf 13221798021)) (node (lf 15772016811) (lf 1144019868133081152) (lf 15772016811) (lf 15772016811)) (node (lf 114912455614601) (lf 112162266251316) (lf 114912455614601) (lf 114912455614601)) (node (lf 6912794663) (lf 1130511269750145062) (lf 6912794663) (lf 6912794663))) (node (node (lf 6346382602072256233604) (lf 86871082819614) (lf 1107967979624792086) (lf 6346382602072256233604)) (node (lf 101716973740197) (lf 7896017197248293535772) (lf 101716973740197) (lf 101716973740197)) (node (lf 14027432081) (lf 963880277192065096) (lf 14027432081) (lf 14027432081)) (node (lf 17248919785) (lf 1130538759688732742) (lf 17248919785) (lf 17248919785))) (node (node (lf 7822230220957683957892) (lf 11678277678) (lf 1153029267886997542) (lf 7822230220957683957892)) (node (lf 2056381) (lf 9297978755151535980574) (lf 2056381) (lf 2056381)) (node (lf 12691792317210438565960) (lf 1130531058946473992) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056435) (lf 6789149491433807593480) (lf 2056435) (lf 2056435))) (node (node (lf 1581213) (lf 864776900026302492) (lf 1062957271447437380) (lf 1581213)) (node (lf 1663171) (lf 918828887218683948) (lf 1663171) (lf 1663171)) (node (lf 1585320401457348688) (lf 747682760227078164) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 891789697939456012) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3408225) (lf 891794095985967124) (lf 11208351879)) (node (lf 1062952877763674276) (lf 1179726) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 13758980235) (lf 7896107283534492270646) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 140748629696550) (lf 7449976939) (lf 7449976939))) (node (node (lf 96216999387271) (lf 1179715) (lf 7231952429390097743908) (lf 96216999387271)) (node (lf 9002857884217955877012) (lf 8265006121918684200988) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972369429) (lf 139651667968076) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 127553751547992) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429708439) (lf 1135012670153392192) (lf 1153052357631524902) (lf 14429708439)) (node (lf 8389140541) (lf 112160789856286) (lf 8389140541) (lf 8389140541)) (node (lf 1728715) (lf 738675560435449868) (lf 1728715) (lf 1728715)) (node (lf 9445881521099734106302) (lf 7674728314962298044424) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 88255274414894044026257412) (lf 10604380190) (lf 1044943972181147718) (lf 88255274414894044026257412)) (node (lf 8412670172896167502018) (lf 9371954890327439704108) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 876611) (lf 738675561106538518) (lf 876611) (lf 876611)) (node (lf 3227943) (lf 7674521152677973508110) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90117) (lf 3326257) (lf 7305649321597894688782) (lf 90117)) (node (lf 810742502000967812) (lf 819749699845537836) (lf 9003056051943247773766) (lf 810742502000967812)) (node (lf 1630279) (lf 7896026214343152943150) (lf 1630279) (lf 1630279)) (node (lf 1925349) (lf 1130504671606538262) (lf 1925349) (lf 1925349))) (node (node (lf 7305658333200028598407) (lf 3195235) (lf 1044916484390453268) (lf 7305658333200028598407)) (node (lf 1433647) (lf 1144030863249358932) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 12214452278) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 1130512370469748792) (lf 16040943819) (lf 16040943819))) (node (node (lf 711647915559436422) (lf 774708756574732316) (lf 8707691955289546227748) (lf 711647915559436422)) (node (lf 31339772698647) (lf 900805692616146972) (lf 31339772698647) (lf 31339772698647)) (node (lf 64327403610133) (lf 1135030259721961550) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329300565) (lf 138005219033176) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145171) (lf 109956397858851) (lf 8707746009480191049784) (lf 118209782145171)) (node (lf 8389107757) (lf 1134993975838097438) (lf 8389107757) (lf 8389107757)) (node (lf 9224371956932425629850) (lf 1130504670935449612) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 141304359002305) (lf 1153029265873731592) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597573) (lf 3522881) (lf 7674728318260832927758) (lf 1597573)) (node (lf 3825524773) (lf 963865987433283630) (lf 1071984262045827160) (lf 3825524773)) (node (lf 8486466154191170060422) (lf 7822338317239982850094) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7047258181) (lf 1130494776941264932) (lf 7047258181) (lf 7047258181))) (node (node (lf 9597722763) (lf 3359091) (lf 9002749780780306956310) (lf 9597722763)) (node (lf 385069) (lf 8264852999531353325596) (lf 385069) (lf 385069)) (node (lf 8117504253868195217548) (lf 7896125303430559924288) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980484301) (lf 1130512371275055172) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 10603749406) (lf 1153030367264423972) (lf 1543675923)) (node (lf 7010591510958326464662) (lf 123155772080156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 139653010145376) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 1130537662727225452) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 1144026463994478659) (lf 9076734934150581715000) (lf 237595)) (node (lf 8523358271) (lf 8264925065921484406828) (lf 8523358271) (lf 8523358271)) (node (lf 14832804045) (lf 1130538755796418572) (lf 14832804045) (lf 14832804045)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630683653) (lf 3457357) (lf 1153052356020912142) (lf 4630683653)) (node (lf 860217) (lf 954863186225037366) (lf 860217) (lf 860217)) (node (lf 57730333745221) (lf 100067638165556) (lf 57730333745221) (lf 57730333745221)) (node (lf 9003074085041038983332) (lf 1130533259848810532) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 95118293049483) (lf 3441021) (lf 7674737329858134196246) (lf 95118293049483)) (node (lf 1482805) (lf 6715398554930970476572) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 117660629778496) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040911023) (lf 936857584546742342) (lf 16040911023) (lf 16040911023))) (node (node (lf 117110136283283) (lf 11543085091) (lf 9003074047650059616292) (lf 117110136283283)) (node (lf 516157) (lf 783713201815928862) (lf 516157) (lf 516157)) (node (lf 135804116066455) (lf 828747552714588168) (lf 135804116066455) (lf 135804116066455)) (node (lf 135805189939383) (lf 8559928836122088685576) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 10551960965571011592206) (lf 1135024762163740739) (lf 8707755023276515573828) (lf 10551960965571011592206)) (node (lf 1581121) (lf 7896071249239915102252) (lf 1581121) (lf 1581121)) (node (lf 15101321431) (lf 1130517865209397262) (lf 15101321431) (lf 15101321431)) (node (lf 3244303) (lf 9002749775282748817420) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543626759) (lf 3178841) (lf 8560036929110215540756) (lf 1543626759)) (node (lf 59926403964941) (lf 13422952520) (lf 59926403964941) (lf 59926403964941)) (node (lf 128107132035209) (lf 9371954894725486215220) (lf 128107132035209) (lf 128107132035209)) (node (lf 16577847527) (lf 91269867700262) (lf 16577847527) (lf 16577847527))) (node (node (lf 7527046286980976582788) (lf 107214061830190) (lf 9076897045045469675542) (lf 7527046286980976582788)) (node (lf 103916265447589) (lf 7084369465202851627036) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 116561655005256) (lf 1728595) (lf 1728595)) (node (lf 140753462198504) (lf 1044949473161969744) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 10256632915856606773254) (lf 864791188308672547) (lf 8707800042780114944038) (lf 10256632915856606773254)) (node (lf 1466539) (lf 7822284265248361283614) (lf 1466539) (lf 1466539)) (node (lf 778333) (lf 1098963530357309448) (lf 778333) (lf 778333)) (node (lf 141304224719085) (lf 8707610875103090622472) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1008911880251736208) (lf 1144000076923781148) (lf 8707908145663846449220) (lf 1008911880251736208)) (node (lf 97926090784102505085681668) (lf 9371864818334892130348) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17248821469) (lf 936833944576983060) (lf 17248821469) (lf 17248821469)) (node (lf 3359007) (lf 140746884317196) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 90119) (lf 3391797) (lf 8781388847497343172622) (lf 90119)) (node (lf 1368103) (lf 94567664304172) (lf 9076897071433748742214) (lf 1368103)) (node (lf 98531217821735768226848834) (lf 7527136368864564609070) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925351) (lf 1130517865746268182) (lf 1925351) (lf 1925351))) (node (node (lf 110510650499207) (lf 3260777) (lf 140747421188116) (lf 110510650499207)) (node (lf 7449468943) (lf 16912613500) (lf 7449468943) (lf 7449468943)) (node (lf 100344237589254090412032012) (lf 123157516910646) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 138001058037816) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 783713206178758790) (lf 10469531676) (lf 7305793448880598712356) (lf 783713206178758790)) (node (lf 65424633159703) (lf 8265060165114212745244) (lf 65424633159703) (lf 65424633159703)) (node (lf 102762974726248130400632852) (lf 117661971955796) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724904574675183108148) (lf 1130533264412213352) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1237141) (lf 963880277192015907) (lf 1153029269094957112) (lf 1237141)) (node (lf 16980123837) (lf 117658348077086) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 1130512367516958732) (lf 8389402717) (lf 8389402717)) (node (lf 17249050817) (lf 8707754990291166740488) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1597575) (lf 3227973) (lf 7674737325460087685134) (lf 1597575)) (node (lf 319497) (lf 864790094165835828) (lf 1108015258624950360) (lf 319497)) (node (lf 48933166964805) (lf 1008901980485697582) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852564549) (lf 1130511269615927332) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3309941) (lf 8560036930209727168534) (lf 13624500363)) (node (lf 167130062766124) (lf 6420241642551826022428) (lf 167130062766124) (lf 167130062766124)) (node (lf 8707854109071898083468) (lf 9371864829330008408128) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590573) (lf 138001863344196) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7748434236364146507923) (lf 878297596391964716) (lf 8781587017975575740452) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 9372080982320913285148) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 65426915254343) (lf 108862054031430) (lf 65426915254343) (lf 65426915254343)) (node (lf 69826975260727) (lf 1099009161364930670) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1269907) (lf 117660831105102) (lf 1098979471933505592) (lf 1269907)) (node (lf 8523341871) (lf 7379508371979579588652) (lf 8523341871) (lf 8523341871)) (node (lf 14832738461) (lf 738668406630473742) (lf 14832738461) (lf 14832738461)) (node (lf 3547567) (lf 9076861008551869251592) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074084997) (lf 3211601) (lf 675621313871790100) (lf 11074084997)) (node (lf 3154485291) (lf 1135007171320184886) (lf 3154485291) (lf 3154485291)) (node (lf 48933703852041) (lf 105565196386356) (lf 48933703852041) (lf 48933703852041)) (node (lf 7047274567) (lf 1107975678689460260) (lf 7047274567) (lf 7047274567))) (node (node (lf 112709673787525) (lf 3359103) (lf 936831191771381782) (lf 112709673787525)) (node (lf 31339638464533) (lf 7822203199355556839452) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502292552) (lf 139650862661696) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1144045712696983726) (lf 1044943975603830854) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 12147925125) (lf 918829992434565166) (lf 7674674288259443916838) (lf 12147925125)) (node (lf 516123) (lf 7084360459103108497438) (lf 516123) (lf 516123)) (node (lf 1108003719927611542) (lf 891797947497889800) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1112522164304265398) (lf 6789140484234552836104) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 12819095695) (lf 1144052854756982908) (lf 936856480538820676) (lf 12819095695)) (node (lf 1153027620231151800) (lf 9371810775139363586092) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 14967038111) (lf 1130533258372415502) (lf 14967038111) (lf 14967038111)) (node (lf 3277077) (lf 7231952416195958210572) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3342681) (lf 828743701202665492) (lf 4764917767)) (node (lf 59926403915789) (lf 954875280852942924) (lf 59926403915789) (lf 59926403915789)) (node (lf 1044945627757707400) (lf 7527136373262611120182) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16577781927) (lf 1062940781927301158) (lf 16577781927) (lf 16577781927))) (node (node (lf 25840603750407) (lf 112159850332227) (lf 7674593222366639472676) (lf 25840603750407)) (node (lf 103915996881045) (lf 8264961085922410414108) (lf 103915996881045) (lf 103915996881045)) (node (lf 102158438002440724053245970) (lf 139651399532616) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140753327947984) (lf 1071971070926241872) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10256777044239291965446) (lf 918839882200670272) (lf 1071947978161979430) (lf 10256777044239291965446)) (node (lf 2056363) (lf 9298023791147809767454) (lf 2056363) (lf 2056363)) (node (lf 1810635) (lf 140747891343368) (lf 1810635) (lf 1810635)) (node (lf 9445872513899808129212) (lf 7674674271766769500168) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 417827) (lf 819742003264143390) (lf 1153055658179723332) (lf 417827)) (node (lf 117111747322053) (lf 1144008871808450604) (lf 117111747322053) (lf 117111747322053)) (node (lf 942181) (lf 1044920335634071572) (lf 942181) (lf 942181)) (node (lf 3490079) (lf 1153055654421626892) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548875) (lf 3391803) (lf 8560036925811680657422) (lf 548875)) (node (lf 127005875364007) (lf 1135001673762045996) (lf 1071971067906162768) (lf 127005875364007)) (node (lf 98531217821735768159698950) (lf 105564793733166) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1990891) (lf 1130531059885998102) (lf 1990891) (lf 1990891))) (node (node (lf 13490004101) (lf 3244397) (lf 9076861015148939018260) (lf 13490004101)) (node (lf 131404458746023) (lf 6420178592157042720796) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 139650191573046) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 1130533261190987832) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059465) (lf 819744752982736926) (lf 8781532974780047196196) (lf 114908697059465)) (node (lf 101717107859607) (lf 954848888547295260) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510330671253) (lf 138552693194836) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461525) (lf 1130537662458789992) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 13423370312) (lf 8707755016679445807160) (lf 1515671)) (node (lf 12684992669) (lf 9371954882630858309662) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 137998105247756) (lf 6241820701) (lf 6241820701)) (node (lf 3187075) (lf 8707800026287440527368) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1089541) (lf 3162439) (lf 8560226076996030562318) (lf 1089541)) (node (lf 7046750217) (lf 954862086713409588) (lf 140753998102616) (lf 7046750217)) (node (lf 57729796874311) (lf 123156980039726) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638241477) (lf 1130512369127571492) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143932939) (lf 3277175) (lf 828744800714293270) (lf 42333143932939)) (node (lf 7717953587) (lf 7527046286976412385308) (lf 7717953587) (lf 7717953587)) (node (lf 44535523106831) (lf 12885540928) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 1130533261996294212) (lf 1957999) (lf 1957999))) (node (node (lf 29139004465157) (lf 900814488306475052) (lf 1044925280483475492) (lf 29139004465157)) (node (lf 3825655861) (lf 7527046288075924013086) (lf 3825655861) (lf 3825655861)) (node (lf 65426780905495) (lf 698136016694919176) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798732086116386390070) (lf 140754334679156) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 10478164998020038606868) (lf 138551552344142) (lf 9003056044246666379320) (lf 10478164998020038606868)) (node (lf 17114341567) (lf 98967589650476) (lf 17114341567) (lf 17114341567)) (node (lf 6510338127) (lf 1130494775464869902) (lf 6510338127) (lf 6510338127)) (node (lf 3293449) (lf 666609716570521612) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13221601413) (lf 3195219) (lf 7231862348601457147924) (lf 13221601413)) (node (lf 11611234443) (lf 954868683783176256) (lf 11611234443) (lf 11611234443)) (node (lf 128106595147973) (lf 900818886755680308) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927719) (lf 828753601303609382) (lf 7449927719) (lf 7449927719))) (node (node (lf 112710479093893) (lf 3539327) (lf 1062931982679998486) (lf 112710479093893)) (node (lf 93089501971846011145191444) (lf 7379508363183486566428) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 112163608428616) (lf 14027432137) (lf 14027432137)) (node (lf 17248936169) (lf 1130534361642156102) (lf 17248936169) (lf 17248936169))) (node (node (lf 117108525670533) (lf 954858784151855150) (lf 1153022670817132582) (lf 117108525670533)) (node (lf 1548467) (lf 819741998834958366) (lf 1548467) (lf 1548467)) (node (lf 48934106603593) (lf 85221278679048) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007731) (lf 8707601867903835865096) (lf 1007731) (lf 1007731))) (node (node (lf 1581215) (lf 783712106733486108) (lf 9002947964452679057476) (lf 1581215)) (node (lf 680003) (lf 109962706092076) (lf 680003) (lf 680003)) (node (lf 53332555800657) (lf 1130538755930636302) (lf 53332555800657) (lf 53332555800657)) (node (lf 3293463) (lf 7674728317161321299980) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208302727) (lf 3539291) (lf 1153022669609173012) (lf 11208302727)) (node (lf 130303739076749) (lf 1144026465202847820) (lf 130303739076749) (lf 130303739076749)) (node (lf 7181295691) (lf 105565330604086) (lf 7181295691) (lf 7181295691)) (node (lf 15638257865) (lf 1098969578946330662) (lf 15638257865) (lf 15638257865))) (node (node (lf 9961593105863866925062) (lf 116561319952468) (lf 9002758795676143108132) (lf 9961593105863866925062)) (node (lf 9002857885867424759972) (lf 7379562406379015110684) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 16309215443) (lf 123158993305676) (lf 16309215443) (lf 16309215443)) (node (lf 111830139851395719213236274) (lf 1130538760359821392) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14429642899) (lf 963875879145439267) (lf 9003056034351061729318) (lf 14429642899)) (node (lf 4362575925) (lf 109961766567966) (lf 4362575925) (lf 4362575925)) (node (lf 1827019) (lf 1130481581190922252) (lf 1827019) (lf 1827019)) (node (lf 14093884496544365527102) (lf 9076626821371245559816) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1466531) (lf 86871082909726) (lf 9002947965552190685254) (lf 1466531)) (node (lf 117111478853765) (lf 117659287601196) (lf 117111478853765) (lf 117111478853765)) (node (lf 942183) (lf 1071941933398343700) (lf 942183) (lf 942183)) (node (lf 3309861) (lf 6051207674188580175886) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1106053) (lf 3375425) (lf 828740402667782158) (lf 1106053)) (node (lf 1035923583015338118) (lf 900815592649981998) (lf 9076861048134287851600) (lf 1035923583015338118)) (node (lf 127008023044231) (lf 7822320302841473335342) (lf 127008023044231) (lf 127008023044231)) (node (lf 8929278100447367282850) (lf 1130537656955863062) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3285391) (lf 7305649325995941199894) (lf 1006739467)) (node (lf 1071952929991475342) (lf 7379409283991684235292) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629957) (lf 109964048269376) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307900154029) (lf 1130538758749208632) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 14026940557) (lf 900806791725080606) (lf 8707755005684329529380) (lf 14026940557)) (node (lf 135801968418983) (lf 116558702215196) (lf 135801968418983) (lf 135801968418983)) (node (lf 990909030104334484) (lf 9371954913417183887446) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980628) (lf 140754334580840) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 12416360585) (lf 954875276826345539) (lf 936849883469054008) (lf 12416360585)) (node (lf 1564735) (lf 6715398563727063498796) (lf 1564735) (lf 1564735)) (node (lf 15101305045) (lf 1130533258238197772) (lf 15101305045) (lf 15101305045)) (node (lf 3260675) (lf 1062924286098604040) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630585349) (lf 3293511) (lf 1071934784022446094) (lf 4630585349)) (node (lf 3825508361) (lf 864791193677463606) (lf 1153056760375722092) (lf 3825508361)) (node (lf 57729259986953) (lf 139649654702126) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676901) (lf 137999715860516) (lf 15906676901) (lf 15906676901))) (node (node (lf 9887797121270128132100) (lf 3219847) (lf 7674728322658879438870) (lf 9887797121270128132100)) (node (lf 16308936883) (lf 94568469331996) (lf 16308936883) (lf 16308936883)) (node (lf 61028197523471) (lf 116561118134336) (lf 61028197523471) (lf 61028197523471)) (node (lf 13503516619794991923246) (lf 1130538759554515012) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182981059645083369476) (lf 94568939372588) (lf 8781695104366632828964) (lf 10182981059645083369476)) (node (lf 12416639157) (lf 94568603549726) (lf 12416639157) (lf 12416639157)) (node (lf 118211661586583) (lf 738675560167014408) (lf 118211661586583) (lf 118211661586583)) (node (lf 135805995245751) (lf 630578720528236552) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12684861581) (lf 14227767363) (lf 1153055657374416952) (lf 12684861581)) (node (lf 12819226783) (lf 8264961094718503436332) (lf 12819226783) (lf 12819226783)) (node (lf 6376054815) (lf 1130511268139532302) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 7305649320498383061004) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3375445) (lf 8560027921910960783380) (lf 1105927)) (node (lf 15771984011) (lf 109960827093064) (lf 15771984011) (lf 15771984011)) (node (lf 128106595147913) (lf 12080234548) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040927463) (lf 891803996086911014) (lf 16040927463) (lf 16040927463))) (node (node (lf 7526974222789667537028) (lf 94567664025635) (lf 140747555405846) (lf 7526974222789667537028)) (node (lf 134702591025331) (lf 8264952078723155656732) (lf 134702591025331) (lf 134702591025331)) (node (lf 15101206729) (lf 13422411848) (lf 15101206729) (lf 15101206729)) (node (lf 15906709713) (lf 140750776918086) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237015) (lf 954862087988478004) (lf 891803991590617126) (lf 1237015)) (node (lf 1564851) (lf 9371765731446508404766) (lf 1564851) (lf 1564851)) (node (lf 12691792317210438565960) (lf 1062934733338279944) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2056427) (lf 7231871349203642138632) (lf 2056427) (lf 2056427))) (node (node (lf 1843357) (lf 900805697045331996) (lf 1071964470836396100) (lf 1843357)) (node (lf 1728707) (lf 7822338316140471222316) (lf 1728707) (lf 1728707)) (node (lf 1585320401457315920) (lf 828747553519894548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 8707754992490189996044) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 8560181044298291658772) (lf 13355835527)) (node (lf 1062944631225090188) (lf 138548129792078) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15772246155) (lf 109963377180726) (lf 15772246155) (lf 15772246155)) (node (lf 7449960523) (lf 140754334040102) (lf 7449960523) (lf 7449960523))) (node (node (lf 96217938927759) (lf 1597584) (lf 7305739405685070168100) (lf 96217938927759)) (node (lf 9002857885867424645268) (lf 105563585773596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 46734814781461) (lf 963886874261880910) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577880243) (lf 138004279394392) (lf 16577880243) (lf 16577880243))) (node (node (lf 12282159239) (lf 1135012667535679552) (lf 7305793459875714990136) (lf 12282159239)) (node (lf 4094074925) (lf 9371864810638310735902) (lf 4094074925) (lf 4094074925)) (node (lf 2056403) (lf 1130493675819008012) (lf 2056403) (lf 2056403)) (node (lf 9445881521099733975230) (lf 882780299661443080) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499013) (lf 1134993977180651550) (lf 1062958370959065158) (lf 99517413499013)) (node (lf 7822338331541218279556) (lf 138550008840236) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 942147) (lf 1130493676490096662) (lf 942147) (lf 942147)) (node (lf 3260711) (lf 9076473702282449567758) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 7674584203072756809742) (lf 155653)) (node (lf 1026919682631049378) (lf 864785696119324716) (lf 1153049061244076102) (lf 1026919682631049378)) (node (lf 47834058006599) (lf 8264961095818015064110) (lf 47834058006599) (lf 47834058006599)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885))) (node (node (lf 1122313) (lf 3309923) (lf 1062930883168370708) (lf 1122313)) (node (lf 3154468879) (lf 14362476630) (lf 3154468879) (lf 3154468879)) (node (lf 59928820162573) (lf 116560447045686) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 936849887965347896) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 783705509597364358) (lf 783715955829489692) (lf 9002839860469435924516) (lf 783705509597364358)) (node (lf 65424767508519) (lf 109961632350236) (lf 65424767508519) (lf 65424767508519)) (node (lf 51132995510293) (lf 1144037459110920270) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727329169461) (lf 17180876888) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 118208171532423) (lf 109956397858883) (lf 8781532985775163473976) (lf 118208171532423)) (node (lf 8389107741) (lf 1144001175227056158) (lf 8389107741) (lf 8389107741)) (node (lf 1810525) (lf 882790748511567884) (lf 1810525) (lf 1810525)) (node (lf 17249067233) (lf 7674737322161552801800) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1138823) (lf 3547567) (lf 882783598196326414) (lf 1138823)) (node (lf 2617548809) (lf 11678122030) (lf 1099005860212703320) (lf 2617548809)) (node (lf 1035945575395639430) (lf 112161863598126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7852630117) (lf 828752501791981604) (lf 7852630117) (lf 7852630117))) (node (node (lf 11476770955) (lf 3178869) (lf 9076536757075279380502) (lf 11476770955)) (node (lf 4362461229) (lf 86871887822876) (lf 4362461229) (lf 4362461229)) (node (lf 8707800064226900869260) (lf 8265060184905422045248) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16980484269) (lf 936856485035114564) (lf 16980484269) (lf 16980484269))) (node (node (lf 5570207763) (lf 1134996726899245086) (lf 936838888352776228) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9298167905236374257692) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 9372081019704308629600) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 1108015261108060268) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 253979) (lf 116553870327875) (lf 1044936275599753272) (lf 253979)) (node (lf 4228309023) (lf 95669054717996) (lf 4228309023) (lf 4228309023)) (node (lf 16980353237) (lf 140747891376140) (lf 16980353237) (lf 16980353237)) (node (lf 3416479) (lf 9003056017858387312648) (lf 3416479) (lf 3416479)))) (node (node (node (lf 4630814725) (lf 3359055) (lf 6051207677487115059220) (lf 4630814725)) (node (lf 860169) (lf 963870385479794742) (lf 860169) (lf 860169)) (node (lf 48933166948361) (lf 7527136372163099492404) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892455) (lf 1071946881670430756) (lf 1892455) (lf 1892455))) (node (node (lf 112710479093899) (lf 3473789) (lf 891795195497594902) (lf 112710479093899)) (node (lf 31339638579221) (lf 7379481341585722294300) (lf 31339638579221) (lf 31339638579221)) (node (lf 53331750412365) (lf 123158187999296) (lf 53331750412365) (lf 53331750412365)) (node (lf 17114718383) (lf 1130517868967493702) (lf 17114718383) (lf 17114718383))) (node (node (lf 10537312389) (lf 1135001672419213347) (lf 9076861023945032040484) (lf 10537312389)) (node (lf 499739) (lf 8264925058224903012382) (lf 499739) (lf 499739)) (node (lf 1108007568553951430) (lf 1130504670667014152) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1144050111280365782) (lf 675614716802023432) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 10551960982613777399830) (lf 15033172035) (lf 8781541999571487998020) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 8265006130714777223212) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 17114603743) (lf 1044920335231418382) (lf 17114603743) (lf 17114603743)) (node (lf 3326223) (lf 1153011673955860492) (lf 3326223) (lf 3326223)))) (node (node (node (lf 2617368583) (lf 3211609) (lf 7231952420594004721684) (lf 2617368583)) (node (lf 3020201997) (lf 1135017066924834888) (lf 3020201997) (lf 3020201997)) (node (lf 1044949476249747652) (lf 138550545711156) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040911047) (lf 137999850078246) (lf 16040911047) (lf 16040911047))) (node (node (lf 1171471) (lf 100065222246435) (lf 6789149506826970382372) (lf 1171471)) (node (lf 101716973625493) (lf 819740899323330588) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 117661166649416) (lf 5839167571) (lf 5839167571)) (node (lf 130857723298000) (lf 1130531063778312272) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10256777031044682629126) (lf 12214362166) (lf 1153035864956862502) (lf 10256777031044682629126)) (node (lf 1466523) (lf 7896071241543333707806) (lf 1466523) (lf 1466523)) (node (lf 104576584825608356753915930) (lf 1130537656016338952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9445872513900345131228) (lf 9002758780282980319240) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 303139) (lf 774706006990356510) (lf 1153049061109858372) (lf 303139)) (node (lf 97926681079912863791333380) (lf 963864884029276204) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17248821457) (lf 1130517865612050452) (lf 17248821457) (lf 17248821457)) (node (lf 3408159) (lf 9003056020057410568204) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 9076536752677232869390) (lf 155655)) (node (lf 3691372583) (lf 954857688666898476) (lf 1153055658313941062) (lf 3691372583)) (node (lf 98530627489893313900199942) (lf 864786791201767470) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1990887) (lf 85222218203158) (lf 1990887) (lf 1990887))) (node (node (lf 13490004103) (lf 3309929) (lf 8707908119275567382548) (lf 13490004103)) (node (lf 61026049777679) (lf 17046831230) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344827939109294114947084) (lf 9298167919530025418806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792233005) (lf 1044936279022436408) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 79724190736521) (lf 1144003926019784732) (lf 7674728330355460833316) (lf 79724190736521)) (node (lf 93694038668630720082395158) (lf 112160655638556) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470319301) (lf 9298122900026426048596) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1071984265065775208) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10134659209) (lf 963880282359513160) (lf 7674737348549831868472) (lf 10134659209)) (node (lf 12685058221) (lf 9298122870339612098590) (lf 12685058221) (lf 12685058221)) (node (lf 6510321693) (lf 936833944040112140) (lf 6510321693) (lf 6510321693)) (node (lf 17248821441) (lf 1153030365385375752) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 1204363) (lf 3260741) (lf 891790797451083790) (lf 1204363)) (node (lf 860199) (lf 900818891184865332) (lf 140753326932056) (lf 860199)) (node (lf 57729259987013) (lf 11677581358) (lf 57729259987013) (lf 57729259987013)) (node (lf 6778560549) (lf 891802890870751259) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3162487) (lf 8707610882799672016918) (lf 7453250302387237781643)) (node (lf 1466419) (lf 6641602571436743295004) (lf 1466419) (lf 1466419)) (node (lf 61028331806795) (lf 954868679756595264) (lf 61028331806795) (lf 61028331806795)) (node (lf 130307497500845) (lf 1044942876092203076) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 810742501865848876) (lf 9002947946860493013028) (lf 1220629)) (node (lf 9076653868811560468630) (lf 6420241643651337650206) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 48934106488855) (lf 130852286586990) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975162455) (lf 1130537662861443182) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 1269899) (lf 639043) (lf 1107986671322464312) (lf 1269899)) (node (lf 8523341855) (lf 7527082324569524437036) (lf 8523341855) (lf 8523341855)) (node (lf 16980353181) (lf 738675560569667598) (lf 16980353181) (lf 16980353181)) (node (lf 3178761) (lf 1153051256106614792) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13221568645) (lf 3244369) (lf 8559964871516177481748) (lf 13221568645)) (node (lf 3020251147) (lf 1144014370574942262) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874249) (lf 9298023803242437673012) (lf 57729796874249) (lf 57729796874249)) (node (lf 7047274535) (lf 1130538757407031332) (lf 7047274535) (lf 7047274535))) (node (node (lf 95118293082253) (lf 3383707) (lf 9076734915458884042774) (lf 95118293082253)) (node (lf 64325255864357) (lf 95667980976156) (lf 64325255864357) (lf 64325255864357)) (node (lf 1513254010252525640) (lf 9372081002112122585152) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 16040960233) (lf 1130531063107223622) (lf 16040960233) (lf 16040960233))) (node (node (lf 14295408773) (lf 918841538044854318) (lf 828753596807315494) (lf 14295408773)) (node (lf 1007679) (lf 7527082316872943042590) (lf 1007679) (lf 1007679)) (node (lf 1108007568553853078) (lf 1130512367248523272) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1144050110474928310) (lf 7674584199774221926408) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 8191210140077751713934) (lf 1144052852273938499) (lf 8560226106682844512324) (lf 8191210140077751713934)) (node (lf 565315) (lf 7527172396562072010796) (lf 565315) (lf 565315)) (node (lf 17114587295) (lf 1071941932995690510) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 7674674273965792755724) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3359067) (lf 8560117993903508357140) (lf 4765048839)) (node (lf 95119232770189) (lf 963882480107700300) (lf 95119232770189) (lf 95119232770189)) (node (lf 1044949476249747592) (lf 864791189248278582) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15503777959) (lf 1130533259983028262) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 112163273441356) (lf 747687704002871332) (lf 43432789794823)) (node (lf 134702859460757) (lf 100066027552796) (lf 134702859460757) (lf 134702859460757)) (node (lf 14430150867) (lf 13690847308) (lf 14430150867) (lf 14430150867)) (node (lf 1990771) (lf 1130534362313244752) (lf 1990771) (lf 1990771))) (node (node (lf 84023517546408279781031942) (lf 105558351282211) (lf 140748629147686) (lf 84023517546408279781031942)) (node (lf 2056347) (lf 9371810767442782191646) (lf 2056347) (lf 2056347)) (node (lf 2056413) (lf 140746616168456) (lf 2056413) (lf 2056413)) (node (lf 9335178535360133824700) (lf 828737104132898824) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351843) (lf 864777999537930270) (lf 936857580050448454) (lf 1351843)) (node (lf 125907840344261) (lf 8265096202707324796972) (lf 125907840344261) (lf 125907840344261)) (node (lf 827459) (lf 1130531059751780372) (lf 827459) (lf 827459)) (node (lf 3522847) (lf 6051198666989325418510) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 286739) (lf 3506491) (lf 9076545759876487626766) (lf 286739)) (node (lf 127005875298439) (lf 1144008873016803372) (lf 1098992666073038928) (lf 127005875298439)) (node (lf 127008023060679) (lf 9371810776238875213870) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925315) (lf 1062934734277804054) (lf 1925315) (lf 1925315))) (node (node (lf 13490069641) (lf 3309933) (lf 6125057705276382412822) (lf 13490069641)) (node (lf 131403384938639) (lf 6641539521041959993372) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 9372080996614564446262) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906726061) (lf 1071957876786708536) (lf 15906726061) (lf 15906726061))) (node (node (lf 14026940559) (lf 819741998096760862) (lf 7674737337554715590692) (lf 14026940559)) (node (lf 135802102669479) (lf 10469621788) (lf 135802102669479) (lf 135802102669479)) (node (lf 134705007206549) (lf 139652204838996) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664461493) (lf 1108013062084804712) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416376969) (lf 1135017065582231619) (lf 9002902921859335503928) (lf 12416376969)) (node (lf 16980091053) (lf 138549069316126) (lf 16980091053) (lf 16980091053)) (node (lf 8389369933) (lf 1044920335097200652) (lf 8389369933) (lf 8389369933)) (node (lf 3195139) (lf 9002947931467330224136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 872488965) (lf 3211591) (lf 9076734911060837531662) (lf 872488965)) (node (lf 466981) (lf 12080775220) (lf 9076861061328427384936) (lf 466981)) (node (lf 44535120453641) (lf 9298167915131978907694) (lf 44535120453641) (lf 44535120453641)) (node (lf 15638241445) (lf 936838892849070116) (lf 15638241445) (lf 15638241445))) (node (node (lf 24740957888517) (lf 3342711) (lf 8560117995003019984918) (lf 24740957888517)) (node (lf 92487031301390908245950482) (lf 774704903049543708) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 52232238784527) (lf 1135012667535769664) (lf 52232238784527) (lf 52232238784527)) (node (lf 69826438324303) (lf 1071964473856475204) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509573) (lf 918828887084204067) (lf 1062939679261392932) (lf 46731190509573)) (node (lf 4362543159) (lf 774706002561171486) (lf 4362543159) (lf 4362543159)) (node (lf 103367511432038939215151174) (lf 1130481580922486792) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 13798700558169410289718) (lf 140754334695542) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 10478164998020038606860) (lf 963886874261880867) (lf 1153049060304551992) (lf 10478164998020038606860)) (node (lf 12819292335) (lf 9297969755648862617644) (lf 12819292335) (lf 12819292335)) (node (lf 8523620447) (lf 828747553117241358) (lf 8523620447) (lf 8523620447)) (node (lf 3326217) (lf 6051207673089068548108) (lf 3326217) (lf 3326217)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 7305649324896429572116) (lf 11074183301)) (node (lf 15772000427) (lf 12886081600) (lf 15772000427) (lf 15772000427)) (node (lf 110514274869385) (lf 109963242962996) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986798663) (lf 1130504672680280102) (lf 7986798663) (lf 7986798663))) (node (node (lf 112711552835717) (lf 89620667826204) (lf 1071939182068957206) (lf 112711552835717)) (node (lf 93091568025198314593337380) (lf 7527082315773431414812) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 9371864833728054919240) (lf 114912724066449) (lf 114912724066449)) (node (lf 16040927441) (lf 1098987171132375110) (lf 16040927441) (lf 16040927441))) (node (node (lf 117110136348821) (lf 954870335063883822) (lf 882796792335859750) (lf 117110136348821)) (node (lf 1548459) (lf 8264961087021922041886) (lf 1548459) (lf 1548459)) (node (lf 53332287348809) (lf 137997836812296) (lf 53332287348809) (lf 53332287348809)) (node (lf 2072827) (lf 9002749773083725561864) (lf 2072827) (lf 2072827))) (node (node (lf 1843359) (lf 810733704497758236) (lf 1153035866970128452) (lf 1843359)) (node (lf 1614019) (lf 9298059827641410191404) (lf 1614019) (lf 1614019)) (node (lf 12986944728738600517712) (lf 140754333843470) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326231) (lf 882782498684698636) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13355786375) (lf 3318163) (lf 882786896731209748) (lf 13355786375)) (node (lf 130304812884109) (lf 116557896908878) (lf 130304812884109) (lf 130304812884109)) (node (lf 99740291179273090748661770) (lf 9371810780636921724982) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241481) (lf 1130537658029604902) (lf 15638241481) (lf 15638241481))) (node (node (lf 9961593105864873598982) (lf 1179683) (lf 9076545771971115532324) (lf 9961593105864873598982)) (node (lf 9002857885867424759956) (lf 864776895597117468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9298167931624653324364) (lf 14430134419) (lf 14430134419)) (node (lf 16577896691) (lf 140751448268880) (lf 16577896691) (lf 16577896691))) (node (node (lf 10671546503) (lf 12886237248) (lf 1153049059096592422) (lf 10671546503)) (node (lf 4362575917) (lf 918821190637289502) (lf 4362575917) (lf 4362575917)) (node (lf 2056415) (lf 698139315498287116) (lf 2056415) (lf 2056415)) (node (lf 141304358953199) (lf 1153022668803866632) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1351717) (lf 954849992085504030) (lf 9076734941847163109446) (lf 1351717)) (node (lf 125908377247941) (lf 123156845821996) (lf 125908377247941) (lf 125908377247941)) (node (lf 843843) (lf 1130537656821645332) (lf 843843) (lf 843843)) (node (lf 3162407) (lf 6124994650483552600078) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3408193) (lf 9076626824669780443150) (lf 1138821)) (node (lf 1035927981061849222) (lf 918829991159496750) (lf 1153055658985029712) (lf 1035927981061849222)) (node (lf 1035945575462789314) (lf 7896107279136445759534) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1876069) (lf 1130538756467507222) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3309935) (lf 7674584207470803320854) (lf 2885787659)) (node (lf 1071961176664260750) (lf 7526983236581629083676) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 121509793800333) (lf 9371846814931498893376) (lf 121509793800333) (lf 121509793800333)) (node (lf 16980484325) (lf 140749837656120) (lf 16980484325) (lf 16980484325))) (node (node (lf 14026940553) (lf 86866653634590) (lf 8781541981979301953572) (lf 14026940553)) (node (lf 105015642742935) (lf 9298113862040845713436) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098999269653364884) (lf 138552827412566) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980596) (lf 1071986464089030764) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1515657) (lf 13690830883) (lf 8560226100085774745656) (lf 1515657)) (node (lf 4362592311) (lf 7527055302971760164908) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 1071941932861472780) (lf 15101305037) (lf 15101305037)) (node (lf 3285391) (lf 1098953083654438920) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409392645) (lf 3342663) (lf 1098956382189322254) (lf 1409392645)) (node (lf 7046897701) (lf 900819990696493110) (lf 7046897701) (lf 7046897701)) (node (lf 48933703852101) (lf 7822239241346715402292) (lf 48933703852101) (lf 48933703852101)) (node (lf 16443547845) (lf 1044925283906158628) (lf 16443547845) (lf 16443547845))) (node (node (lf 9887797121271134789636) (lf 3375485) (lf 882787996242837526) (lf 9887797121271134789636)) (node (lf 12282388627) (lf 9297933718055750565916) (lf 12282388627) (lf 12282388627)) (node (lf 100948774286038799349235726) (lf 9298113881832055013440) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718443) (lf 140750642962500) (lf 17114718443) (lf 17114718443))) (node (node (lf 10537312403) (lf 107213927071788) (lf 9003056033251550101540) (lf 10537312403)) (node (lf 12953526455) (lf 7084333437505344225310) (lf 12953526455) (lf 12953526455)) (node (lf 135804116164759) (lf 1130493675550572552) (lf 135804116164759) (lf 135804116164759)) (node (lf 140204310323415) (lf 1152998479547695112) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 103914386137229) (lf 14228676692) (lf 7674737355146901635140) (lf 103914386137229)) (node (lf 17114325167) (lf 100067101294636) (lf 17114325167) (lf 17114325167)) (node (lf 8523604047) (lf 891797947900542990) (lf 8523604047) (lf 8523604047)) (node (lf 3293453) (lf 7674584201973245181964) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1543577607) (lf 3391829) (lf 6789149498030877360148) (lf 1543577607)) (node (lf 1417261) (lf 954873081829687368) (lf 1417261) (lf 1417261)) (node (lf 128107132035269) (lf 116560312827956) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577798375) (lf 1130512369261789222) (lf 16577798375) (lf 16577798375))) (node (node (lf 7527046280383705464964) (lf 94568939913260) (lf 8707908120375079010326) (lf 7527046280383705464964)) (node (lf 99517816152213) (lf 98966515908636) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027399313) (lf 1135017065582280776) (lf 14027399313) (lf 14027399313)) (node (lf 17248919761) (lf 140754334302278) (lf 17248919761) (lf 17248919761))) (node (node (lf 30238650327059) (lf 12080144436) (lf 8560181054193896308774) (lf 30238650327059)) (node (lf 1564843) (lf 7379562407478526738462) (lf 1564843) (lf 1564843)) (node (lf 1549287205854937160) (lf 1130533257969762312) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 2072701) (lf 7674593206973476683784) (lf 2072701) (lf 2072701))) (node (node (lf 1581201) (lf 85771571281948) (lf 1098986069003272260) (lf 1581201)) (node (lf 1613893) (lf 7896125292435443646508) (lf 1613893) (lf 1613893)) (node (lf 1585320401323098192) (lf 1130504671472320532) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3473693) (lf 936825694213242892) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 1153030366190682132) (lf 11208417415)) (node (lf 1062952877763674252) (lf 139647641436238) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1053954476615417994) (lf 8265060179407863906358) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040960235) (lf 882806692436803640) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911371) (lf 138549405024380) (lf 7674674287159932289060) (lf 96217938911371)) (node (lf 1499191) (lf 9298023790048298139676) (lf 1499191) (lf 1499191)) (node (lf 64327135158293) (lf 14227767374) (lf 64327135158293) (lf 64327135158293)) (node (lf 9224480056519836713138) (lf 129752774836312) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 1144019869408149568) (lf 7674728341350577111096) (lf 14429642887)) (node (lf 4094074909) (lf 963857187447881758) (lf 4094074909) (lf 4094074909)) (node (lf 1728667) (lf 747682759690207244) (lf 1728667) (lf 1728667)) (node (lf 9445881521099197104318) (lf 8560172030501967134728) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 125906229502117) (lf 1144001176435408926) (lf 1071965570348023878) (lf 125906229502117)) (node (lf 8412634141899923931268) (lf 139649520484396) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 548899) (lf 747682760361295894) (lf 548899) (lf 548899)) (node (lf 3309863) (lf 6125057700878335901710) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286725) (lf 3195187) (lf 738668410120208398) (lf 286725)) (node (lf 1026915284114751620) (lf 900814493138354220) (lf 9076861042636729712710) (lf 1026915284114751620)) (node (lf 56630687948871) (lf 100067235512366) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876163) (lf 891797948437413910) (lf 1876163) (lf 1876163))) (node (node (lf 1188989884648439812) (lf 3178857) (lf 1071938082557329428) (lf 1188989884648439812)) (node (lf 3154436111) (lf 15033565280) (lf 3154436111) (lf 3154436111)) (node (lf 59928551661581) (lf 9298113876334496874550) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 1130517868027969592) (lf 1941613) (lf 1941613))) (node (node (lf 783713206245908618) (lf 864780749122306076) (lf 9076626836764408348708) (lf 783713206245908618)) (node (lf 65424767508503) (lf 918820091125661724) (lf 65424767508503) (lf 65424767508503)) (node (lf 64327135043605) (lf 16912449614) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 17181925464) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 118209782210711) (lf 109964249645128) (lf 9002893914660080746552) (lf 118209782210711)) (node (lf 12953559221) (lf 116558836432926) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 1130511268005314572) (lf 6510321749) (lf 6510321749)) (node (lf 17249067201) (lf 891787498916200456) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1204359) (lf 3178821) (lf 8560172033800502018062) (lf 1204359)) (node (lf 7046750245) (lf 1135002773273673774) (lf 140753058463832) (lf 7046750245)) (node (lf 1646665) (lf 954858784151945262) (lf 1646665) (lf 1646665)) (node (lf 7315693637) (lf 1130504672546062372) (lf 7315693637) (lf 7315693637))) (node (node (lf 13624254603) (lf 3195253) (lf 6789149499130388987926) (lf 13624254603)) (node (lf 532527) (lf 9297870667660967264284) (lf 532527) (lf 532527)) (node (lf 8707854109071898132620) (lf 112163071557696) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906480301) (lf 1130517868833275972) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422740499) (lf 1144003926154002462) (lf 8560226089090658467876) (lf 3422740499)) (node (lf 9076653869361651925142) (lf 138548935098396) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426915254355) (lf 139654889193596) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 1130538762238869612) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 116561319460942) (lf 1062950674377670712) (lf 1286299)) (node (lf 8523341879) (lf 9297942734051098345516) (lf 8523341879) (lf 8523341879)) (node (lf 14832803997) (lf 140754333827084) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 1153049057083326472) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9463472261) (lf 3457359) (lf 6124994653782087483412) (lf 9463472261)) (node (lf 7046897673) (lf 1008906381753581622) (lf 7046897673) (lf 7046897673)) (node (lf 57729259970569) (lf 864790089736650804) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449944167) (lf 1130534359360454692) (lf 7449944167) (lf 7449944167))) (node (node (lf 112711552835723) (lf 3506557) (lf 8560181045397803286550) (lf 112711552835723)) (node (lf 64325255864371) (lf 7527055294175667142684) (lf 64325255864371) (lf 64325255864371)) (node (lf 53331750412361) (lf 9298167925027583557696) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485231) (lf 108862053744710) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 12147990677) (lf 1144008874291871788) (lf 7231952430489609371686) (lf 12147990677)) (node (lf 1007677) (lf 95668115193886) (lf 1007677) (lf 1007677)) (node (lf 999917328870719638) (lf 882790748243132424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1144050111280365750) (lf 8707538817509052563464) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 10551960982613777399822) (lf 16912449603) (lf 9002902928456405270596) (lf 10551960982613777399822)) (node (lf 17248559295) (lf 105564659515436) (lf 17248559295) (lf 17248559295)) (node (lf 15101321375) (lf 1130531059349127182) (lf 15101321375) (lf 15101321375)) (node (lf 3178773) (lf 7674593209172499939340) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764852231) (lf 3277145) (lf 7305739396888977145876) (lf 4764852231)) (node (lf 7315234853) (lf 1144024266179592264) (lf 7315234853) (lf 7315234853)) (node (lf 936859236700815496) (lf 139650057355316) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040911015) (lf 1044926383417786406) (lf 16040911015) (lf 16040911015))) (node (node (lf 25840603750411) (lf 105564056191040) (lf 7231871364596804927524) (lf 25840603750411)) (node (lf 134702591025317) (lf 7822239228152575868956) (lf 134702591025317) (lf 134702591025317)) (node (lf 7718232147) (lf 123158724870216) (lf 7718232147) (lf 7718232147)) (node (lf 140753462198480) (lf 1062963871671484496) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 10256777044239291965458) (lf 1135007169977540662) (lf 1044926379995103270) (lf 10256777044239291965458)) (node (lf 2056371) (lf 8265006123018195828766) (lf 2056371) (lf 2056371)) (node (lf 1827037) (lf 1107970729612066824) (lf 1827037) (lf 1827037)) (node (lf 9445872513900345131196) (lf 1153012773199069192) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 319523) (lf 783713206245113886) (lf 9076861041537218084932) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1008900880974069804) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 85222083985428) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3440927) (lf 1153049057351761932) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 548871) (lf 3424567) (lf 6789149494732342476814) (lf 548871)) (node (lf 88859811120685952352403462) (lf 963864887921655852) (lf 1044949469739286608) (lf 88859811120685952352403462)) (node (lf 98531217785703672605851654) (lf 7822284274044454305838) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 137998776336406) (lf 1892547) (lf 1892547))) (node (node (lf 9731907717) (lf 3178861) (lf 9003056024455457079316) (lf 9731907717)) (node (lf 96218744414351) (lf 1144052853481914492) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912724082885) (lf 9371954895824997842998) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429720636300764741676) (lf 1130531062167699512) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9731956877) (lf 774708756708950046) (lf 882795692824231972) (lf 9731956877)) (node (lf 93696104730989123407855654) (lf 9298077833243826683932) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 117112149942421) (lf 9371909876321398472788) (lf 117112149942421) (lf 117112149942421)) (node (lf 139104664576181) (lf 1130534363923857512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12416376981) (lf 963880284506996808) (lf 891813887195267128) (lf 12416376981)) (node (lf 12685058205) (lf 9371909846634584522782) (lf 12685058205) (lf 12685058205)) (node (lf 6241820749) (lf 1130517865075179532) (lf 6241820749) (lf 6241820749)) (node (lf 1157564759124213952) (lf 936823495189987336) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1335435) (lf 3293509) (lf 8560181040999756775438) (lf 1335435)) (node (lf 3825524745) (lf 918833289694380084) (lf 1108019656671527000) (lf 3825524745)) (node (lf 40136939708425) (lf 116559910174766) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906709733) (lf 891802896575283236) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3211639) (lf 7231952421693516349462) (lf 1155085)) (node (lf 3691421747) (lf 6715389547731715719196) (lf 3691421747) (lf 3691421747)) (node (lf 44535523139599) (lf 963875879145553984) (lf 44535523139599) (lf 44535523139599)) (node (lf 139104127393965) (lf 1130531062973005892) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 29139004465171) (lf 819749701120606252) (lf 9076734923155465437220) (lf 29139004465171)) (node (lf 1515577) (lf 6641602572536254922782) (lf 1515577) (lf 1515577)) (node (lf 65426915254295) (lf 698134917183275016) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975162423) (lf 1108016360619688046) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 1286173) (lf 1597518) (lf 140749837107256) (lf 1286173)) (node (lf 12953575607) (lf 7822230229749414133804) (lf 12953575607) (lf 12953575607)) (node (lf 9298167940976408625308) (lf 738668412469018638) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3211529) (lf 1153055654153191432) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10000375941) (lf 3342673) (lf 6125057704176870785044) (lf 10000375941)) (node (lf 7181017131) (lf 918839886764146752) (lf 7181017131) (lf 7181017131)) (node (lf 57730333745161) (lf 9371810779537410097204) (lf 57730333745161) (lf 57730333745161)) (node (lf 7986864231) (lf 140748495478820) (lf 7986864231) (lf 7986864231))) (node (node (lf 112711552868493) (lf 3408255) (lf 1153035863883120662) (lf 112711552868493)) (node (lf 64325255864341) (lf 9297942725255005323292) (lf 64325255864341) (lf 64325255864341)) (node (lf 1513262256791060552) (lf 918844280381472840) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 17248936173) (lf 1062958374113345606) (lf 17248936173) (lf 17248936173))) (node (node (lf 14295670933) (lf 95668451000366) (lf 8560118003799113007142) (lf 14295670933)) (node (lf 94905178124558540946620442) (lf 810734799580200990) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 9076798001593970114710) (lf 936833943771676680) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1024123) (lf 738665111585325064) (lf 1024123) (lf 1024123))) (node (node (lf 1302685) (lf 711654512695427100) (lf 8707800059272789360708) (lf 1302685)) (node (lf 581699) (lf 900814488709169196) (lf 581699) (lf 581699)) (node (lf 1843297) (lf 1130534357884059662) (lf 1843297) (lf 1843297)) (node (lf 3211543) (lf 8707691942095406694412) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3391835) (lf 8707691946493453205524) (lf 9597689991)) (node (lf 130303739125925) (lf 13691387980) (lf 130303739125925) (lf 130303739125925)) (node (lf 1044949476249731208) (lf 7822284278442500816950) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908841) (lf 1071947981182058534) (lf 1908841) (lf 1908841))) (node (node (lf 43433863667727) (lf 10939924558) (lf 8560036937906308562980) (lf 43433863667727)) (node (lf 134702322458773) (lf 9297978754052024352796) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309199059) (lf 116561923440716) (lf 16309199059) (lf 16309199059)) (node (lf 7986913395) (lf 1098992668690514000) (lf 7986913395) (lf 7986913395))) (node (node (lf 10671546515) (lf 105558351306816) (lf 8707908129171172032550) (lf 10671546515)) (node (lf 9224227824150015983770) (lf 7527172388865490616350) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 1810587) (lf 140754333794312) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 8560117987306438590472) (lf 2089087) (lf 2089087))) (node (node (lf 1368227) (lf 900806796556959774) (lf 8560226107782356140102) (lf 1368227)) (node (lf 112713432342661) (lf 116559775957036) (lf 112713432342661) (lf 112713432342661)) (node (lf 827427) (lf 1062934734143586324) (lf 827427) (lf 827427)) (node (lf 3195173) (lf 666610816082149390) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548883) (lf 3522875) (lf 1153012773601722382) (lf 548883)) (node (lf 819750800901554310) (lf 819750799357165614) (lf 1107999865461997648) (lf 819750800901554310)) (node (lf 118210990497927) (lf 7527172397661583638574) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990851) (lf 1130533258909286422) (lf 1990851) (lf 1990851))) (node (node (lf 900799099506311300) (lf 3342701) (lf 6789140491931134230550) (lf 900799099506311300)) (node (lf 855780147877691534) (lf 6715326497336932417564) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 7527172407557188288576) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 1130534360702631992) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731940489) (lf 864780749256523806) (lf 891802892078989348) (lf 9731940489)) (node (lf 135802102669463) (lf 1134992876326469660) (lf 135802102669463) (lf 135802102669463)) (node (lf 134704470204565) (lf 9372081013107238862932) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1130538761970434152) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 112161125417036) (lf 9076689898154307928120) (lf 1220745)) (node (lf 16980091037) (lf 139648580960286) (lf 16980091037) (lf 16980091037)) (node (lf 6241755165) (lf 1130531059214909452) (lf 6241755165) (lf 6241755165)) (node (lf 3219847) (lf 1153035862943596552) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1409359877) (lf 3227975) (lf 1044913185855569934) (lf 1409359877)) (node (lf 303113) (lf 1135006071808557108) (lf 9076870070726705397868) (lf 303113)) (node (lf 57730333745223) (lf 9371954891426951331886) (lf 57730333745223) (lf 57730333745223)) (node (lf 16443613413) (lf 1130517866685792292) (lf 16443613413) (lf 16443613413))) (node (node (lf 42333143932933) (lf 3449251) (lf 9002839852772854530070) (lf 42333143932933)) (node (lf 12282405043) (lf 7822194192156302082076) (lf 12282405043) (lf 12282405043)) (node (lf 61028331806735) (lf 1144019866924728384) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826438291535) (lf 1130534361507938372) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46732801187861) (lf 918828892922937388) (lf 1107975676206186532) (lf 46732801187861)) (node (lf 4362543157) (lf 7895981169550786134046) (lf 4362543157) (lf 4362543157)) (node (lf 103366625961301253300994070) (lf 698139315229851656) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 140204310421719) (lf 7231754255613330292744) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 85837127663780156267462668) (lf 963886879429279828) (lf 9076861034940148318264) (lf 85837127663780156267462668)) (node (lf 12819292319) (lf 7084369473998944649260) (lf 12819292319) (lf 12819292319)) (node (lf 6510338079) (lf 1130504671069667342) (lf 6510338079) (lf 6510338079)) (node (lf 3178765) (lf 675616915825278988) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 7674584206371291693076) (lf 13221666949)) (node (lf 11745452171) (lf 1135012668878323776) (lf 11745452171) (lf 11745452171)) (node (lf 128107132035271) (lf 8265060178308352278580) (lf 128107132035271) (lf 128107132035271)) (node (lf 7986798631) (lf 882796796832153638) (lf 7986798631) (lf 7986798631))) (node (node (lf 112711552966797) (lf 89620802043934) (lf 1098960780235833366) (lf 112711552966797)) (node (lf 93091568025198314593337364) (lf 810733700068573212) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 954873077803106376) (lf 15101206733) (lf 15101206733)) (node (lf 17248936145) (lf 1130537660177088582) (lf 17248936145) (lf 17248936145))) (node (node (lf 117110136283269) (lf 11677319203) (lf 8560172046994641551398) (lf 117110136283269)) (node (lf 1548443) (lf 100066161770526) (lf 1548443) (lf 1548443)) (node (lf 53332287332425) (lf 1044920334828765192) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089211) (lf 1153011673687425032) (lf 2089211) (lf 2089211))) (node (node (lf 1286289) (lf 819740903752515612) (lf 1044942872669519940) (lf 1286289)) (node (lf 1630403) (lf 9371846803936382615596) (lf 1630403) (lf 1630403)) (node (lf 1585320401457348696) (lf 1130493676355878932) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 1153029266142167052) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10134610055) (lf 3375457) (lf 8560172037099036901396) (lf 10134610055)) (node (lf 846771849111306380) (lf 117657408553038) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 15772262603) (lf 900819986267308086) (lf 15772262603) (lf 15772262603)) (node (lf 128108541542600) (lf 1130538757541249062) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 96216999387275) (lf 1335440) (lf 1153012775078117412) (lf 96216999387275)) (node (lf 9002839869819446395028) (lf 7822284264148849655836) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1744981) (lf 138552156323916) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 140754334384208) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282224791) (lf 12885450816) (lf 9076861025044543668262) (lf 12282224791)) (node (lf 4362575901) (lf 8265060166213724373022) (lf 4362575901) (lf 4362575901)) (node (lf 1826971) (lf 1130484879725854732) (lf 1826971) (lf 1826971)) (node (lf 9445881521099734106334) (lf 7305793433487435923464) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 3557138469) (lf 1008893187614048286) (lf 1153035867104346182) (lf 3557138469)) (node (lf 117111747289221) (lf 9298167914032467279916) (lf 117111747289221) (lf 117111747289221)) (node (lf 843811) (lf 140754333892628) (lf 843811) (lf 843811)) (node (lf 3211559) (lf 6789077437138304417806) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1204357) (lf 3440961) (lf 1153022669206519822) (lf 1204357)) (node (lf 8486322024707295297670) (lf 95667175931950) (lf 1153056758496673872) (lf 8486322024707295297670)) (node (lf 963880284776317062) (lf 109962840309806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 7315726437) (lf 140754333909014) (lf 7315726437) (lf 7315726437))) (node (node (lf 5033271307) (lf 3342703) (lf 738672808166719510) (lf 5033271307)) (node (lf 1071961176664227982) (lf 711654508266242076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 130305886822541) (lf 918839882334961728) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906676941) (lf 140754334187576) (lf 15906676941) (lf 15906676941))) (node (node (lf 936828446616682632) (lf 1008893184392323102) (lf 9002902910864219226148) (lf 936828446616682632)) (node (lf 135802505322663) (lf 9371900838335818137628) (lf 135802505322663) (lf 135802505322663)) (node (lf 1098995421161226388) (lf 139652339056726) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041812513849524) (lf 1130534364192292972) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 101165137297544) (lf 13690830915) (lf 8707800052675719594040) (lf 101165137297544)) (node (lf 4362592303) (lf 783720898397323308) (lf 4362592303) (lf 4362592303)) (node (lf 16980386013) (lf 1130534357749841932) (lf 16980386013) (lf 16980386013)) (node (lf 3293443) (lf 1107960283043397640) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 9003056021156922195982) (lf 4630618117)) (node (lf 7046733833) (lf 918834389206007862) (lf 7046733833) (lf 7046733833)) (node (lf 57729796874309) (lf 7896026217641687826484) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 1130531060825522212) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3391869) (lf 8560172038198548529174) (lf 95117487743115)) (node (lf 16308953267) (lf 9371720694350722990108) (lf 16308953267) (lf 16308953267)) (node (lf 100949364644900102929465358) (lf 9371900858127027437632) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 140750642700356) (lf 16040943791) (lf 16040943791))) (node (node (lf 12147925139) (lf 954857684640227372) (lf 9076843009546522525732) (lf 12147925139)) (node (lf 12953526453) (lf 7379481342685233922078) (lf 12953526453) (lf 12953526453)) (node (lf 135804653068487) (lf 747682759421771784) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204310323383) (lf 6051171642093026263048) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 8117414155484147122316) (lf 1144030862041055299) (lf 891820484265033796) (lf 8117414155484147122316)) (node (lf 17114325151) (lf 864785691690139692) (lf 17114325151) (lf 17114325151)) (node (lf 6375989279) (lf 1130512367651176462) (lf 6375989279) (lf 6375989279)) (node (lf 3162383) (lf 738667310608580620) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2617319431) (lf 3359063) (lf 7231871355800711905300) (lf 2617319431)) (node (lf 3020251149) (lf 963880281084444744) (lf 3020251149) (lf 3020251149)) (node (lf 114912455598217) (lf 123157382692916) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257863) (lf 936839992360697894) (lf 15638257863) (lf 15638257863))) (node (node (lf 7527046286980976582794) (lf 107213927612460) (lf 9003056025554968707094) (lf 7527046286980976582794)) (node (lf 134702322573477) (lf 9297969746852769595420) (lf 134702322573477) (lf 134702322573477)) (node (lf 15101206673) (lf 1144024264971239496) (lf 15101206673) (lf 15101206673)) (node (lf 17248886993) (lf 114359611883600) (lf 17248886993) (lf 17248886993))) (node (node (lf 47830836371475) (lf 1135006070465912884) (lf 936839987864404006) (lf 47830836371475)) (node (lf 1564827) (lf 7527136360068471586846) (lf 1564827) (lf 1564827)) (node (lf 1549291054346977352) (lf 1071941932593037320) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 14020088513050675216444) (lf 747672310840082440) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1843345) (lf 10470162460) (lf 1107993268392230980) (lf 1843345)) (node (lf 46734412161093) (lf 112161729380396) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821471) (lf 1130511268542185492) (lf 17248821471) (lf 17248821471)) (node (lf 3490077) (lf 8707800028486463782924) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 936830092259754004) (lf 13355901063)) (node (lf 8707709974640019669132) (lf 14228258900) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 112162400469046) (lf 1679437) (lf 1679437)) (node (lf 15906726091) (lf 1130511270958104632) (lf 15906726091) (lf 15906726091))) (node (node (lf 96217938911367) (lf 139648916652158) (lf 828752497295687716) (lf 96217938911367)) (node (lf 31339772796951) (lf 9371810766343270563868) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327403610181) (lf 14362001486) (lf 64327403610181) (lf 64327403610181)) (node (lf 2007157) (lf 138004547862616) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 918844280247222307) (lf 882806687940509752) (lf 14429905047)) (node (lf 8389107765) (lf 1008893184392675358) (lf 8389107765) (lf 8389107765)) (node (lf 2056395) (lf 1130494775330652172) (lf 2056395) (lf 2056395)) (node (lf 9408965512754617893054) (lf 8707745983091911983112) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905692565637) (lf 783720902826508332) (lf 1098987168514900038) (lf 125905692565637)) (node (lf 8412670170696942895236) (lf 98967723868206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 106994141370981130044981282) (lf 1130494776001740822) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3326247) (lf 6789140487533087719438) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p37113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xba632f8453037b18cc33b40a580ba38dc71a83cd0076021c3d787ad117622e441487cd117e0f941f38169225a121c27b850102423ef482b804f05d200c40ac80a5037a0dba9cfc315273d4e8e45f93a1a63a021a9cfc24121f94e7641d86bb10ea22729ccd115048243f49cc939b845643aa419c061079e14b44198410a73301841e781ef0cc24b9410e909d05fa0c5489793650a6620ce41988391172226c3d687d1010e4e5e0028168a72b0a2435d5393862a08729c8c3cd00760f9a3b1c6f50ec61c6a898c6d922614e1e1e6803b07ce22fc2809387225a0ba482b538f8332415a9c6c7d90fc94e2e12c836ea63b4c744145389807622fa9c3c03b07ce22fc27b912d0c621d329c2c66125c94e0e1e786550a5610429c0c057033d4dfe9488834a6f320ec9bc8670a6fb15cc250537b8c261b2a9bcc87511194dde9878886a6eb184c38d48bf879a18ac27f83e68a9b0f5c22a88be8a97152c2b8854ca6e70204956537189da15229b7c6f50c7a186a9b6c19720ad4dae28083e6a6d34d9c0b4410987aa04229b3d35b10714d9632a853308211ece43a87b2865719a403a842286530ca41ad832aa68f011c0869346a6c718c433b536180c6026c00c47c391621f0a9afc6f50e9510761eb841ca6bb1fec9adc89b0fa10bee03d842085ef0bec1a982f6a51f0204947535982f2172c2a453578292169c28e4c4da6ae31341c18ba8a6af0de41b9837517694d562b6856707721dea392c1ed00a2080a38fc7250c0a1c7a9a9c50f0b054d4605180d8a69f1bd438e534d8dea18f438e534b876a0c8a30cc61900614d2637a933ca68f028c06e53458eae1d543c7474d8dea1c823a4c7490c1a1d3210fc66b043d4d0e1d892a8a683041412980a304fd4cfe1ea859b0b3a100240bc34f104a205a407c8b7101d4cf633187750e8d4cee13c828104a6036a99cc7470e8a0c842a34317862e151a99bc0a301b54cd60d681a701b54cce27786fca66320d4453c8bb114d4cbe0518102a65b07c41298030805300a430d532b8cb2103e1e7840ea6530f3c0368410a64f0adc1b7532583de199c30d532386ae160a990c66700e6086a98fc287143d4c7645d87ae900322c4400531ba61e212298cc83311721eb296fc02725bd4c5e1288296a62b3a641658df4917f01341ff47f383ca1fcc0fc47a5917e1e9443c85d6a6270ddc1e25311879a0f92205c3cf08154c3e45c8832a61b15bc2c084a2a6170f34311843f07c94c2638b8768a60f05e42e581cc81c717341df877c81bf037c00e80e2a60b168c1f584a2a6071d5c2e487410ef54c060d283a901de071a97fc7130e1a186a97ec3830d1a1d8297dc87b10fa208297cc3b30ef94bde0d185d70a0606ca3b5c5a90ed54bd63aa87690ed61bd431b861aa5e707b4025863f05ce0822978c05707f51e5e00c87970f294bbe341847c884b01fc21252ed8bb21dcc975c8cb10ed4b1e0078001258d10961eb85430cd21092974c3bd0efd4b9e31983f8a5cb07bc189821ca5c70ee43bc4511864e152415b84ed02b1143628685110b054b862e781e2a5bf00b408152dd857e0dba96dc5a3094d4b661eb84570cbe108a433c2b706491e763ce88670ab94af60d392bc8eff1d5c3bf52d787aa07b402c8030a5ab13b42c152d388a64b22968c63909361002941c00d00024a0a3e4c8bb0f9122ae1c381e28f431e844554dcd9b9e37342c152cf8c8201641fe52cd90ea20ba941c13b250615723f7c8bb0fdd4b2e22b92c98cbe4aea056c1ad01594b1e2ae928507cd4b1644592c39136219a960c0a902054afe1678c5ca57b160c1ac81be883f0f5c20f52bb87ae1082959c6650cda0a62956c3d725652f9e2db85bf17cd1f8e95687e2a5731acc14e52b78f4e1fa295ac757043e199c335877ea56719b421052b18cd60872957c1ef043d4ab64668876a55705040a68030a553094414e52a78b46146a952c3d708494a8e1eb866d08494a860f7866d043d4a7e2ce84d109454a762768520a53720ac3ddc8b10f75211646688448f97226c3e548939162224a94cc6f50e354a5e2ce84a2a5074a0c3e452958b3e0e44949c7550ed54a4645d8828a51f19b410e485f919a217a423c7d910f11e9e3d38846a51b494443c5281a5022db40ec8aa8a503074c94047f3905e21d43f9528b8b5212a2944c38924d94a1e2ae928590524a0e45d8864a503073c57f47798eae1de293fc8291176222293ec1a9035a040a461c80d116e230a93dc251053149e63008746a4ef1ea44635275815e1a1c93652738cc61d1a938c32d06c60a82937c1f103e60dba936c25104f91fd63fa88b9104d49ae23c8582a4d31d541ca86af0ed9208e3a78822a4cf01bc04b801d0205499603b8102a4c722041e25261903a1f6646087d890172304405525f87b20f6c2c1525d81aa07ec13f525b825a1bfc28e5259856e495e128838d06dd49560d1859903652206928881c904716643af41098c7a0ffa083c107004a04223d5c7ab10451e4e3c988810bfd494e276851ca4a3230445f524f80de040a926c81b249723343f1524991a21fae43e87ea919723344655247815e09f2922c38d04f1490e46588cd10351f7e2d985b717011ea63d487dea483284405c8a6ea47f068c2c68377036517760d285b7074207122edc4770941158e2ee85630bb548f634283690b05) (ReplayFast.packedGroup 6 0x1dc23afc74f0ebd10361e7840c8ec31d3c3b047738ea21dca412c44322491fb641287ec8fc320943f0485390fa214a40cc87d10f51e8e40c87a29007206440147c590321f123dac8190f69202643a880888eb21d423a479f90ea1e7a42cc87510d120ee43a883a8fa721d43e947bd90ea1ef2421c8a11085203645b880c90a32304428434f91820d3a420c8c110811bce46686f290ab233442a48079136201a3cdc89b0f35215e44d88b2909b22c4426483f917620fa15ac8bb05691ee645d87b8902722e44094805917220123c8c8b90f211bce45186f28bff22142ff456590e6159242ac86d0ac9214e438856490a321bc2b244eb90b213aa41fc85309d5204e42884ea9013215c275480790aa13aa23ac83f08e90d3e409834e856b201c15a4805900a0ad23cdc809056900663cd80188f331e6400c47918f2200623cfc79f00311e8e3d18018a79b196403684b3081d4e1e332841c8f9b019c3e6432b87ae0caa999c439270d0bee1eb82faa6571d64999530780da4caa977c1a9260d0f661ec92ee8ed71d543b553018b7e4c02978c3d525e14be63ab92f8a5a30f5496852e787aa4b9a095c1ab02551bf63ac86fc8eef1d5c3bb477b8eae1dea3bec7570ef9086e0f7821a843307bc10c447d87b211f20dfc1a7037d08260f68208840b07b4102420783da081a10bc1ef042d0fee1ea83fa88030f5420046858eb61a123b4c7550ed11d9e3aa87668ecb1d543b2442387ae108a160c1f30581080e0f68202839b06a40e6476d8eaa1db2411c38510450ff61ea83fc87f30f541fc528f80fa4a3a9c2c07d27094c0e1dc930281c71d5c07152a181024a82967c3d5259d49a62d49268a797019c0368ffca77b125c1fe539386c60d74192428189da15120b7c16f006109ee13d835505013d3622a92ba814b3d34052537f81ce058a149c565069e0a4c438536d8cd24aea87ec07525750296052824321f944960219124a643199495d52ad80ea4ab292cd37f081d44c631c9130902b0ed492c429390fa205210ec07303de4c843338291052608729b5c0730fa11ffe40c87fea6a715a49b652ed88f2129a10ec21d06230c441b74f4d833a3d327dec7350fab3ef43ea52b1911a19c2947c1ef06424ac2897c797106944ae23792ba90d721ac0b4512783de0c5433582188fa307bc3e8485d91822172892c3cd0c464daa88ac1c103c542761e7909ca21b144c9a943e7879a0f9a875c39106dd087e03e81ef0642087a3b1c6370ec53d367a6824501490c4e0f78312a13b14b4208505783de0c54947431386264a3a45ac0a70b051fe603d92a48fa319ac9c9442181024a8a052d1270fa2197c1eb80a5084e1fe42108f4c8ff308ac3fc48338a7e20ca3fcd1270fa2197c1eb80a5084e1fe487548998b461472008c01101e5108603a84208ff3020421047958b6a4bb2209c64f0f2903d6143865903ce0f3c25d88b51132227c4588819106e1fe43e28413041e058407a48b58976224633c86ba910722ec44847fb8c56141c38547d1a22a029489388b5224a10e421588831e9a443487593af03ce01b432c865b0cba06540cd912b225e427482b852b02460c2c0b487d111361fec144820e8f7f22e43df539b91622262894c2690c4e121c9d248b5a22a43f49de912511070294893843908563d349d8910c90232334408834e8f2b19e439a88af116a22ec40c88830faa17fc00a8168814b02943ca80751e9a02049cd4795814a44a40ce8794a793048c9e3c501008604ea9c7c5030ab91e563ca80a4a00b1bd43a247958f2a43ac1158f4c8f2b44a402d807d00f2445484e8f4d200a4494296938f006e048c3ca8086a25344a403990eb045243f29e2c2cf0a0e04ea3e6c6510976103a3cac7ad11721f343da8819107a1ebc45d8795079e10440b2840d0bee03a400c5129a1fa09047a640a5814a3d348939129276b0f5c32f845b0841148e0f7928e8a3f147c2b48522a6db159c2a25361824614040b4855d10d71f5440c886aa253449c0528f4d033a44a2078c65900da079c1e7809b050e4d843d1879f0f2a206443a88bb107a1ff43e08411041e058407843ff87aa0ffa894d36d0c3a4ed42309128a787103c9e0c0f30f8620da9dad0fd0cee19849de536da6da4ed29dfc5790ae615129b6d0fd26da4ef611490eaa7774d2c1da93b986c60a5a9b6d11500d60f3c0f786612762087488682fd26da44929dbc61b04b21afc14e536d8a5a4eb49b653b5832242729d9c355052d4ec633093af88c206f29d6c0430a02048c1f393ab82d2209c9d4c8b90f994e9e1838734a2630f540299130905320a428088bb10ca15829d2c6790d1d4e7e0918168a733183c3088030839307249975131893e0ff224ec49d0926160a419c5390b050f960dc804f01b5029689380a5273618740f78661043a19dc17e83e5225e090487e92e5213a20cc894d10d0c4e44a2419c453224a20cc88a43e58cc20f92894d13122514e1e0309382a25b0c6c18f836e814b029489348338caa20ca7dec8191169029689880a49c6b22ec44185fe905f07bc10e47a18f4220ba456c8b9115902969cd93991c6a44bc174910d224a197c1eb912903de087410d824105fa0ed487e92e50622427429780a49c6b0ba4886803b224a38d4875805f045e43f49d093869c6f1ebc0434e358cbe0f960f7939f0439)) (q (ReplayFast.packedGroup 6 0x12bc25a911d052244fc7dd81231c6638c47168e2f05fa4d842e88529225a0dc40dd813908fe120406f8275223504e6021850107c64f7c41685d30f96159409c87e1036944fe241883d0d9a446a53ac661043620bc1da81ef20aa442c28093e111e229d428f86750dea4eda190c19d064144ee01f84831f8144962eb885110f13f06266884b10924a4498793bc8643449403380a509661ffc0398165084e4f9c89993ef022e3f0404d93c12276199c10d882f050603cc3e18837081a4e0c296913f064242829e0c0670f9a0a2c9e053efa7ce44cc0529125096629dc296819121414f9e89293ef014a12cc0b2809514ee14b40c893e6a7df090c87f53ed856e0bc29f5c66b043544960ce9124911719c439a885711154dfe15f932aa24b4dfc89253e984b2186a88ed2a322394f8684d85d114ed4de69bc840ea6ff1ffc03992a2a6df0cdc51a531b8ba2426a97bd11708b644ca94dc82520a349fc33847ff8ffe3ff411492f69b5f13e487a483d8c4e026c01f826901764a6c98847ff82ca029404a819d03224dbc2598daf0ffe4c6c87647ff82ca109c0c8936f033a02946d783cf032e1e642308659279a4fa441a8839107a4d6c96187ff26fe14b49f0822920a14dbe0b2819d0f32116c9b753e9845243e29bfc06503ce06740c8819721fe427c82c83030246010c107937f0f2d4f86280855ca7bf158494283e2a7b714041f153d1a58620e29ddc59f0ec94ec630f9378a6cf188433853658c3e19c298dc52d14ed4bde0ce8ffea4b321543eb48299052209289bc59b0a3544862ce84a0a20f4c6c2664143828604aa87ac03f25ed429631583e69f6b0d441964301860203ca6d5c04d147b18cc1fe49898cba19da0b2d3af131205940238191147a3fcc80390030a5a01ac0cb8117033a3fb445d8fff1ffa0c0c32c939f26ce104251ed3af131205940238191022e067445d8a3d1b5e36ac9ef90fe9f63010c45f4a3da1f6426c8748303050e28f49dd8a1a9b5f425c11490949b5714b452f4cd18a6644da63cd09f0a5642924c5c83926b64e7a4c4c165008e045c9d788bb27c1260e6148161180122ee0398096916f197480248b183de199c4178031057a04aa3ccc8bb220208b4872432b8bd24c42180c7c30f3105960b28191014a0c041958fb120023fcc803848327d2400c2968cd1032e3fb4280898519c10cae05281650602064419593d1032e22dc03188b1222e443c7df9059079e12cc01f809b0906048c4c148b180c60294458910b1f7641541e6803f0136120c091850107c6209c3c8897f131226162d188cd8a3615e425148b7a7b6426a195c0a502ca0c040c8832b116e261488b84b31199261603181971162442c88c8fbb20aa0f3401f92f70c46026c091882725221e4444485f70ce122de7da90a12136426432584b300ce00fc92c92f6916312cc2968cd88ba314b4297912089f32134415432b814a0594180819100ea0cac4518197033a0ca427c85d1226643b411890fe8ba3018c2e8913f21de0c2c63c45d1916243e4828910721ca0f34311830b0ba122c611890e7209e43d41e68623060e174629793ac89f3428484b823121290c0645b807511424d94887843f226505960c889851f6222c4052900702ca40240ce8fff276208a47fe41659fe636ac6d793e920060f3c035852d0c96262c208883510724d6c961855f0ba2174c0cb819d1fda3ffc091803d273e05943cb83010aba027c0e384f90fda15929f4cff3065640342978ce4930b22c4052898527b712cc66d4985a7d218cc9e8804d07fe0ff40cb819d08fe22c40c880a521363eec88b90fb20aa018c04d8123007a261488e93b121d24f6c1818329224231e62978c78930b26144c1c9830f2e212c26653e9833a4ebc4588191014a23342599124919b067466c93eb27d214b446690fea7d7067489253e9a1424f9e1219096a7cb221c338511d896e12cc88e53e38a2e04229d7c075083d22c605288b1275e4f448018431200d4f4603a88a0a75f4f8c0398075011222c40c893d10cb64eba9e8c0a5033a4f449ebc65d275d4f469eb832927a24f9488e9117224212dc2978a76a7cb10c425990ed279e29029f1c8b1276222c445093e1814a06749eb936f08624f7e11490eca7bb17340e653db8b464f6c28e85790d9a129a9edc65b0dea1d2c3a286bd077221c40f98322a7b306fc0f153d7a1f610c487f53d1a13e10c484d48b1814a4f4403a88b0a7ab11e405653d39c5e38cc2c15271876a49c29e8c0a5083e22c29e7c303060a42929ded3110bd2103a9b7d0e9045243ea892d12521f54d96224843d22214ce623f84cca617192c207484f8ffe213a984c66508454bf612f82c5069d4bde241930aa56b18e41fe523d876a0c92892c243223123361219132918312cc258900a916322c488b8433226522ee121822921dd22e6333821a916f22dc88b8429221d22de21e8431221522ce3e58018916311242189118914719b421148a18cbe108a44dc58d25ed2216335933890fb01bc95d40f580ca03d243dc1ef256921d63ad923c90e70f549de487187aa4dba437c3cf26c921b63a792fc90d31d5498441b3834606ca0e3c1a5038d07e60f281f8836b068c0da41b7834606da1f0c3cd07c10f8e1e683e287d30f341f441c5834a07120e1c1a50385083e0f3820e88230f3c20847718ea2) (q (ReplayFast.packedGroup 6 0x11f42c148c58d1a21b405c88c5108612329f1c51d0a32015c95a53e182b61c9c19353df8c6a08129edc07f083d0c461da831105414f362808043250e0f9a9dec635276b012c10350eb8e421c6c15b90ea8ba301e42e853ad80f64c82852c507214914a603c8528a6cf014410352378c8248da8dbc055236d4d86320805922394ce610d8815105d4b9603e92e4a633015431f82ef041148ee02983faa46b190402c840087b3029c1ec4037806e4c6491a86d324754b6630986030e4148de02c83fe8393043c0e4522b8c661174439521b80ae4f8a439c05310e5481e3199338a3cf05a429292a4a36f18d48bbc2e50411451603f92c8a1c318b498850938cbe4d9a7f4c14f05e93eae23b86848f9b0adc19340dd8cbe114c9b14037a46e03747d5803721c2424c7f480510f99438606e8fab046e451402c91e7088a48aa849d319246a00cc00d80dd1f5608ac120823722ee46dc8a28661270a016402a882f21c2479c84982fd00ba048c04387af0f5a4a449d481690a4a4d8490d92d9240e14b4915536181ba3eac8209361240d4d9e22b82faa6c34b2c90d848318f248aa99cc45307f94c6606e82451f554ab6336821aa0831944030803509623c9e97b840e806f03747d580370f9b08dc8a2403781ba3eac3e691b7006e08ac8bb47cd81ba09047d54037a46e03747d58245006e48d4956921a806f03747d58f271e4a091491a8635225e082402d808100f20b949039041212610d401b87cd25ef4c6404347b78f6e02ea956c6df247544fe31f8208843b0adc1da832681bb087404a80dc9c63159c2a4421d843a01d489f9145009638c41048fb18c024aea718c21d1c623ec491a52398c02081a801c38d24d93ec6121822d236e45dc19d85229c63403410e4e2d819e1292668c14f24a512ae0b9812a843b087408b80dc843b3ec489f914500963fa410e8209071a12aa10ed22b240e087491a84370c9644fc8a286410c7e479c91c8e31007e22fc413930f096a400a255cfb124da09f410e9235227e45140258e2d06ba0d8c039821704360cec193860f02e24cb210ec21d240e44fc8a280dd245612ac215843123ce486c26c92ce8957037466880dd095644fc8a28635043a481c06e811725594abe0258073225d4ab62598fe901364f0491b865b0ced3ec610e9207227e451402580dd2456044408e81172082486c7f48067086212cc7d89235213718d41034fb18c96103c89d883723ce213499c92ce9c6348d412191b6843b03742559207043a0374045913f228a012c7938f2509821194897863522ee08247188229236d38c610e91e701ba109c89f914524564bcc1729239212618ac02180f1104e4c3c9e68cd18222410210ec0dd084e44fc8a2804b1e4e3c94320846108be0824103923524360e3466890410966045c7f48243045a026c8db91772782087491b4cd182220372255c11d243503c628083e681bb06440788fe9008e12ac903807501ba38c491a40dd8956481c03a80dd0a4a3344951917681bb0374716c22d22ed0376255920721c20374820806324563ec4213845523ce0f34311852305fa4eb47164fb189564ab490344ab81ba03c47f480472456100c2a58fb1095622ec8bb44ab845212aa7d8c42721c214b482080631f6248d43258411106a4a4484d921b08be479c4128e2ca1374384296828f20813ec6870852d2082118c90d828f896629da06ec0f11fd2011c870922b00de025c21380dd22ee01a414792070a5a1964208883510764a444468229236e066c84982212136451491a92f308c248e47d891e6851f116c116923481bb01bc0788fe9008e028c0f780dd240e0f5c33685230062086c1da82bd033a0c9a06ec06f0a5248dc0788fe9008e025c21380a321c248ac7938f2500d614b43288411106a20ec948888d213648d4230912f0cc2479c8a2821b0c5a0114988828f08fe037499b839304f129b62968431082103c6078904114da01bc04b804b228a44fe11a84aa94db03c4820806f14da481c22d8459246a1b94116852922ed29b691590e1084e100c035852d0a9629b491a864b21364ddc2084a6d815e118423191e7243612942418a6ca137090c11c91b7228a4bcc9b3923881e3426c87081972126048c01e84ab011a024c2138f271e4a08d48a28243246a116c897920701e245da897c6610c6a4476417821b04122054103510b8c82082284ec35d04f9426e0ce91b7046a4514025809700e608a48bb50978c82081a806c0752769402e25a852d0f3b1e7441c50078246026c01e83cf225e12d2801c19521c13ffe02582029fe701d49644fed80ea38c622d80969c5b065c8494cd1846212ae0ce91b6894b12942b584aa98f3010c9ed4a75950a2a1c3ffc55114fd174e35386e48ba30a5433392ae8a530a5445c416598f214b466841398ffe01cc09c81652546400a0b2c1390ffe059421390070a52402c32881911fe601ac29684b510724d6c0398197033a3fb47ff939f05fa0c1c417866b201914a680383cf00e6109c333882f05fa065c0c88fed1fe601ac296939f26b620e425a85e90c964eb48048461200112d6035909c895f1bbc45f873510ae20b2190c8770bad04e60b28095014a04e42598a78837714b484b41398322065c0b280950ffe0c840398661105e086c230845b0cde109c05292f72216415484d806314ea) (ReplayFast.packedGroup 6 0x34a41ee8b9d047208d46ab8d430cc218cc9c287d10c3634e46b386fd26c6037422e8d4b0a8e353c29984b117c934a6a5d8d2f04d234a41ab836904fa237c1af893b053a528401985810342069c2b781a90952351c3139129090e225444b8ab316661ef4966880307d253162c980e5050602ec1558bd9013e0e841bb85bf038e1f943ec885109f606caa5dc36906be24ec14e8111035a06a41b4835f1276040c14e54a19abe528411a819d1d2952866af804b1c892e765ce8059009a34ea5cecd47009638a249dc93b173a5284a5d54c38b6e51caa5dcd3b295e091410d86611c7952865ce893b295e08dc11c821b0cc2355a5cec93b173a35e411c82211b2a52e46be548f835a06a4a504b9d8ade160446f804d09520d5c1b4827d127652eca4f804d298638a42438b9d0512523c71054c3809a08e411094c1090e3ab4a5c8e56a983023c50454bb9c8a08e411094baa97b042c6e6493b91be012c49d94bd1abd52fe09b851b17b552f61158245297739bc78694b98cc2086a49dc56f0b0206b40d592d70952237c025835706d209f449d8d2f045635f410d8661048a365249dc1ad035209a449d8487173a523c08594b6a91f2e742bb835f043619ac3bf8be30d722f6249dcd470456395c10d86611223091475648df86ae0da413e8ebd12760d5c1b4827d03560d7c0d6948f293e24dc488829d053207bc01883d5297252d408a88dea973527c1ea8d991c823ac424188df1dce044c495c2371ab52446a4f81ab035a24ac4888f1d051239ac0f780310c1e086a488c92b035a06a408581ab035a52dc0f7803107aa2442a4fd4b9293e3662a47c93b06ae0da413e858103560d7c2b781ad09520f5401881ef05325294a5b892b2972523c6cc54b984ca09a472054b7a96e0a2c1438e6ea96f16042bb856f0afa36c41448dcca94b06b40d4810aa91f35f46b88d79050e099c4954ebd835606b475e493ba94a0d5c1b4827d035606b449d826704d235e475ec20703da181c018493b86ae0da413e8ebd294a523c2b78581095224ec93e8937022a52d249cc3a1078924de0d581ad126e24e401854b5a96a12142408d84a96b36342438ea4a967044493e493b86d206ac1af81ad03520a5c4958911006224ec48794b3126d24460d4893d12722444a59c0ef1b72121c6b8548f86ae0da413e8ebd035606b496b948f296352b423094afa95e088411b8d3ea95f38841158d3aa95b52b411c822d1c4152b671e82211ccd523e1ab836904fa06b40d583d50062182475e85810ade0ff4253948f0472088436a8e66a91f06b40d592d71c4252a40d681ab07aa00c496b835f291e36b4143892aa957044c93e54a9822a49f2a52c35706d209f475e81ab035a39aca52803103da52a2a52c35706d209f475e8e6b294a52a61108e40a94b181c10354a18226040275ec581035615bc0d681ef00620f5430384a91d7a3664a5082071c8152861ea8eb104ca24e42418ee704721b547844ebd8ade16041ea84a92942099c49c8ebd294a529e11c8d94a94b15bc2c083d50952099c49c8ebd1b0a120436a8d8c9d7b0f5424384851d7a3a92a51c6d51d593af61ea86d71d79528630383d5294209a449c8487040e38a2a50c2071af124ae0d581ad125624a4018549f84ce35e2434c5a5072221a23cec52b0f3a4e0a102c2e70409527605c81b4a937155c53154998d261a7c30d43db87b60f5c2a3448d898a162405c81b527e21232a4bc6390c6e1462a4ac58b103f498c3b0480f901e207aa49c75b29231a0c2c1548f83e207bc14b418589a60fbc237418183020614018548d89a61a8c2d484ed07d651ec28c85db25fd522e2da875103461634428548989da146aa43c257053912362c4848ca90b1a74348861aa9071c3c38a861aa90318343008720a8ff11bc233865f254951f642385d8a8f719cca3cc41508c951de06981bea8eb15e42b98548a8e7071ca38c7e30bad2db62da85b716d951be33f847ca8db0e5c3b4544d8b5a5132878cf53227208cc878429f80f6153a14dc29f06ba0a6aa35c78528d31b14a3154598e825162a33cc55066231eaa32c1490a354e4e9c98298a8c70ef43be54618cd60862a2fc4f5025551761c59292a8b715a42a4545982fe0c9aa2bc3ad0b821dcaa2ac63b040d504e0969412a573039495c545380fa085aa28c63b0409513e102863f0c761db2a26c397252521b62ca886ca8971c1416b448d88e21232a24c2112695511e38f9230a88b1ce439f94438d42510634a861aa87f0e8c3b8543d86fe1c143af5421872a508205fc0c9017d50ee12883bd053902fe05f8030a8730adc17a54378ae6129aa1ac4a3286718e41ff54318a3a50be2bc84a6891311c424442d786fe0b5c3af47e7901e1f9aa10c59f284150b631e83fca857199c10c54298d8a0ef414c942780f20a72a12c8cb0ee5508e278812aa8431e24a07541f84ee507631d8208a8370e142cc94198d0e1d82a0bc14705e950562768546a8271bfc17a541180f200c2a07c6a525255036353940b819e09f225fd2b7097d50261d68771280f49240e354058cd21072a01d2930d0e1232a00c0af0d0e09f2461c6b90ee50b5e46182d6a7ff0be49fec36304f14fee1ae8278a7f3214c46853f787620a729fac7310ee106de1bd858f017204dc0db53f38cc208629f8c8430fb94fbe33490fca7cf)))) (q (q (ReplayFast.packedGroup 6 0x51fc4504c7981ba308c36c82411d39308e41880dc941305fc0cf48318db235aa3dac7b51a7e042c6a78d2f141203742c0836903560d7c2b7857d035a08a4a578d4325ae46dc2518d471a6e146c6a984830a021b3414c8d5f0512308a3daca09021606ac0d6822b048252bc6be8e5f1ca64b5c01a91b71aea395c6ec8e63090631e441881930f6a37f402e8086a59b1b346ce4d759cbe110472b4d299cbe395c710848304ca2f32504c93b1a52355a085c10b12763b1c6ab85770afa08ac1208a091cce3a34336831310e9042e49d8ec71ace0da41af8ecb1aea042a951c2411d19042e49d8ec71aae359c7868d95035a06a477c8439140e042c6e24ec78db603726f3c035007636126bad4a90539359e36880dc807300e401a8d78941308ac1208e670fa23a3249dca091276359c6a784491aa5359e227844d1dbd28261228a0901b934ee05c89fe9277091449d4b9d8c261ac2504c6dd1ad524ee49d8d52940f026c25d93c0927706ac0d6893b048a351c96b898f847234ea49dc2450486188c6978d43007e08e41168d3b1a7e24ec41288bf1a6e4c646b1493b8fa2359c3249050925719f499248df8a5a263a43ac549254918660fd82768c2f06ac0d686170c31200e24a83fc8fe306ac0d693988ddb198433b462987ba109c43a87f32621037646f835706d209f42c0856f01ba366431484a91d621bb46ad804b293e39043f888030122225c773846304723c2244bc4831411200e76788031b9252ac773848308522f32401cecf1006225c488c42b1df9225e08e8a0690073b3c773842909662f3a3f8c0dd06ae0da413e88df0c523ac43768d5b0096527c2b78581095236643f893210122116450484831dcd1fc606e88df0dda356c0258e4106d20d7c11082391cd63c24330821b08b621f414e46ed81ba0d5c1b4827d11be008401186ed0f7b091478446ed846e390431a858106d20d7c11582411cd63a44330821b0dda186c3428529276d18a602c804d1256390206ec8df06ae0da413e85810ade03743de880304d218a402684a90fe2024444b8b9d122252d4504491188c608e4756489784d2121c50447f18afa15bc02680490a361604254804b100609a43f8848717b6225c6f38d752642378244bc1a715660d5c1b28137175a067417847f1809a09a45ce87f1296a53023f8c239294518a61ab836904fa237c06e87bd1006225c3148487173a1b5449d46298f7a037446f835706d209f4401889712224c846a58d5304d200cc6ba8b9d1a8e015c69b86290fe21eec73994a91a6539ce04d80ba9aeb16042b783dd085612a45e6491191be03743de835706d209f440188970b0215bc6ba83dd090e12a44884d75973a351c22e893b8472355a488c8df01ba1ef41ab836904fa200c1348bde912f09a41ab836904fa16042b784a71a9e12145ef46298c5207d413481f9295e08e416886671aae4d8c6b148038b0215bc697804d00960124254949f1af208e46ca86d5296a35d46c2856f0afa364428d850117b51ef640180dd052a09146ca865b1b2a237c010802306ae0da413e835f045608dc1208d7d1af21ef410d86350c264eda14ac1ad0352042c14a822b1af9200e06e88df06ae0da413e8803112e244449d82451b8a529414a8d298456399a49dc24512763ab402c8bdd846e38f249dc42f1079244648882451d9524462c0856f0cca4aec213845109522444a5482691b72121c26e8a08922320f44884897900624ec5ee85810ade129c4018269010a037446f835706d209f4504811f112e09a40428e73179a34a42374e73884e11349d68eca9a5301640d681a902160a54a564bdd8b0215bc253880304d202141ab836904fa100c49d8897086a11b45e6493b890a225e1228ee2900708dc4014895912a3b0c2258ec6912b10d421c8ede90eb069c559856f0afa52fa401c80301ba21d413488df06ae0da413e8581035615bc2be81ad25ae015431a84a90482225410285210456395c6ec8e73090e141c5ed48958456394a401c241100521d63698e4e9007037432d826911be0d5c1b4827d043621d435f8802907b121c41e48758a52021436a835706d209f42c0856f094e047c05284851411200e294865b004606ac0d692d70c6a4c943768db51cfa121c41e84270ced1bb61b2857d0fa2528206ec8df0042008c1ab836904fa16042bb835f0ade0d942be887512760a646948237048a09043de80dd1c8a3c343768e948f7b0d942be8d791b2a3604376c6350cc21f44a5d40dd8ade160446f85770afa21d41b4835f12760a646948237048a090406e84a9053a00cc010802306ae09f413486ed17ba1ef424394b521263a823dec6610aee15f43de8e7d1d420c4c3e8854925451ef613481a91666069c55981a10c4e44a444a88970f7a4b3440183e92622531421392bb1a552f7675684871412045437246ed8dda3ab43139129090e10bc49ac895259a4c42376c651079e09a433c866117ba389473e86350c4e44a4243861b111e24d4376879297bb19841b2857d270a1f445ee86352977186ca50c2050df92f762bb84030afa153c7148df91c96121c2998bdc81bb008401183650afa01646bc8e3d1c4a198431987d10c361bf49b180dd084e11747179041014934a61b4835f12760a642b785770b0215f443a88df0042008c1ab827d06ca5284a5d8d2f04d2) (ReplayFast.packedGroup 6 0x16042b781ef0a0a128c06e836906ae09dc085809d0cda17ac0d0889701224aea04ec5810ade128c04e8bd90342120c2f541a19d5a08e4714409d813a0684241889701222f34214843f1d95068675084b11d69042e0d581ad006224dc30386150d6224f437484c50f12250205ec25d021602f40d0410b80963af205ec1ef0a0a042c05e843f1b2a099471e40bd83de15dc2be8205017a19b42f582651c7a090c71283130fa221d2102c505021608142f5d4a71af1081613284831c7a39146d78204865700e402e836906be06b40d486610557086c14e82958222040a0d0cd8d04ca0292085c2951b09002e241800a80bb017493e805d022200e205ec5810aee15bc2be8d8904ca4f4a02ec0bd01ba0aac085835f06d20a5c02e8357017a09dc01c81a703421844494890504ca02e4717894b1e9a4c320d0c05d017a00e4282832b084e52b42c085770ade15f496481a08a0b06ac0d683d5009a00c2195c10b06d201741ab80bd04ee00e42c085770ade15f425194ad0656116c0d0c1a11cb50caea5685810aee15bc2be92c91a52068611093d2821702f4085405d817a0174085cd7d044235e202ec35f06d2042c14b858103420d5c05e827700ba00e406e856f065617ac2518505090617bc3d68265179a024444b47ad9c424f2c6d686590966026c14393c28bdf06ac0d68031126e17bc4cb45eb86be0da414b832b035606b40268031055617aa2f7c265096636b22f5d4b112910cae0d581ad08521414026803106561b34a5b8929129e099446045059c5236e472b826509660a1c5cf43e388523ab2195c43308623be20d0c10b03410a561328e2883430da405e80dd0b0215bc1ea84a300ba0d7c14b81a1052a0aaea5b86cd295902f602e803901ba16041b481ab06be15bc0d681ed25ae012c2518031017a042c14b81a1052a52dc36682ab1cce36c472b84330966019c89d42ab850e08b46e24295929a254424184b31b7106866be8d7102c712cc1438950821752cc01c40bd87ae00e46c48ea1090623b408883d71cb60da41af82971b7a0a1c4a6405f83da012c018405d9cbe00e40d5856f0afa06b402e805f045a08841148ee3014a3a140f692d7009646dc97980311d4a378c77785210a0e255414381111b81027e3678ef480bf0da41af8111052d017693e8e5f1b1a00e41b481ab06ae0d7c0d682971b820a1c47188e10062012c13b80a504ca27fa01cc10b1276027c05e803901ba1b6477a4039834200e402e893b0216027c05e80dd052a058c15584831b12017c04e42ab9d4212c43668eb482c7068401c8295021624ec04f80bd01ba16040d585770ade15f40d692d70d9a058c25882371c89027604e8d88807306ac0d6803925ae379a14ac1a1013e0a546c484350216037449d80bd0556194496642ab80c23c9a14ac93b0216027c05e805d09060a540d08ea1086a037436683e2852b042c49d809f017a03741b481ab06ae06b496b82770db206b40d592d717d20994727400b885200fc266913b1096002c3dc80ba80bb01740d0c09f1276042c61180bc80bb027c2c081ab0aee15bc2be81ad00ba10d42208ea125ae058e11b93d280bb042c06e893b013e02f40d581ad00ba362403082371af24b5c6f38d850d9a3f0404ec4b11b39017e25982951ae1017611b8035021624ec04f80bd0b0215dc2b7857d00ba4f4c030824125ee017a02ec05d021624ec04f80bd02c606b40d592d71d4234ac01a81a10456090472d8e810cc2086c4179385236e0a0c17e8e07013a37820b1c03500c24bdc0b141b19d6a06c46dc41638216017449d809f017a03741208162836314a472b416380c206b40d592d7006a06c415581630a0a4c1c207832b1cad141625884b30d9a16041b4857706be15bc2be81ad03520a64a5e44fb8aee0d7c36c86cd0efa3cac45b8f2e82c701840d681ab25ae00d40d08661043620bc9c2828305fa1b341f1913b0962058c70c8d2d01390f8e8208eb4855701849d041b180c206b40d592d7006a39f41158e53036238da102c4b1099906c694887b9262239cc2f48db5081e14a42588e9480bb00d408580dd1276027c05e862f04ba099402e87af0f5a1ec4948930f109a090402f86cd035a06ac96b8ebd00aa06c426684b11d023a846f08205214a3b520d8ceb502c63a5485282051e55017e2c085770ade15f49e98e2500c252bc9c287d11bf221bc725405d821624ec04f80bd0362018402f805d1cb6381c9c2829384823a020d8c035010d058e7228e95236e37ca05ec5810356069c2b781ad1b2a355c7718ecb006a10d41e78061017a058c1328e3d03da4b5c25184691d5a2c044bf8981016200c402a8deb1c6e4a443cb813107c5058e6ca8d571dc63b2c05e8061086a00d42c081ab034e15bc0d682371c7a07b496b84a308d23ab45808bcd130200c402a81fb1bd6314409b8087263a0f8a05ec1ab035a120c05e8eac813f24ec4508d57013e06b40d580bda5ae2f7204fc93b021622847718d57035a06ac1eb87b503de00c4019866d1d5a110411b8e3d00aa37ac05e8e11013e0bf429140bd86264a8a04fc05d0246021c3d693a923cd027602e8123010e1ebc3d687b125221ee49d4880126220f8c05d80bd02d2058c15585eb0bde141427d8137013e02740d885bb0742201414948a18f6a042c2bb857d25a631e418987d10a92)) (q (ReplayFast.packedGroup 6 0x200c44b8e6b06d20d7c0ad881f1b9212cc14b808b263d207e037881e91db225c735807111c1022e1b4835f01ca12cc1438083052e022c60c48a180ea207e6ad8897103d200e45088031ab5228645080751d9e10c477e48a18bde366402881ed035606b496b88ed0061225e0d581ad112e22846ad807300be4b5c476c3d71d6210a476748a1912e06ac0d6843508823b3c758808125ad225e2f78d9900a2225c03c8073010201f46e48d5b1d9e12cc4508635041223b41208e9091db385476785770ade15f48db82e71bde3c8428e8efd0a8e14b42818cfa91c700ec8db82e71bde3c849d090a491431ef46ad48978bde366402881ed035606b401883d71d9e225c6e484b3130e06b40d581ed0bde366402880310b020f5c2608ecf1b9212cc2b792d709424cd408b8d5b04823a443e8803711424e1423448a187ae3b3c2bb857d0a9e385429989aa912f17bc6cc81ad00a213042b7858103564b5c250810f266917be05785ef1b92228444b88e18456356a459c07b08d9228673580790071225e2f78dc9015e01bc06e405f835606b402f45ef815e17bc6ad889709663b3c03a80dc912f225c73580e5098216042b780af094e0da41ab81a706be09f414b82871592308405c8b9e912f17bc6ad80af00e603722f7c0e5098216042b780af094e0da41ab81a7010a207c01c827d023e02042f78ece903f08ac735480585ca1472401c44b1df917be25985ee900317040e347b58ce249fc87a41a1834200e403c806f0f6a01723f8c599070a1d823dac2050f5f1b643d6c22b1cf118a6980828fa49a0f120d0c1a10072006c1b4828f06be0a7436d81a70ade15f40d487ad03c6136c26b819d0c511eb60d0803900360da4147835f053a1b6c2b7857d023a136426e862980ba066495a851b048a37147868ead1bd63be41458501088a306a30ac081255918462cc87608c131f442a445ef93ba282c05c8a688bd749044ef41a1851e15dc343832f06d2069c1af81a900720a740d08073224e047c3bf85eb0bde28644e989e705520ddc1d089ff0d4e1a9450e8a270b2e207a2f7c5810aee15bc2be81a9054e27b452c80ef0d7237322f5ca1f06570a9c52841a186d20a3c1af829d033a017408f81a08557069c0d481e2834308aca5b8db11cde068472f428f851e1b3c36881a70aee15bc0d485e703c600e4044811e851f00e4366806f00f20174102c22b048a399a0d8c2411ca5017601c801b06d20d5c02e8d3300f206c41028831036300e402e8d3300f20a3c69f405d807201746a580811a7e06c4147c22d1aad06c601c805d1a96020403f835f01ca0da414b8d3f050e0cac0f38d391a5e026c02d801b06ae0a3c31781b104ee0aac104432b9a7e08a46a142ab858615bc2be91b705ce354c69b851d1ac6140c091803d12a60a56459813a851f00e402e8d4b01020da400d8357040b09f40d8d09b295d068625b8a1e8123125413e405d9aa6100c07280390aee15f402e8d3f00fa34e42a3852d0122353c08f828e812300e402e8d3f00fa34e429685770afa100c2a38d2f06d20d5c0d480910516357c368827d1ab609a459b80ef17c9024601c805d1a7e01f469c85770afa100c2a380e506d20d7c048829d034214b4697836906ae09f46ad8269141e1b5426e8d57086e2f420d0c36901ca0d7c368829c812300e403e8d390a5a15dc2be84030a8e02446af84bb1851024601c807d1a7214b42bb857d0806151c51186d51aae10dc26e8c1c80bb100c07280390416020c11481931a8500e606e803900ba0274048409f8c0e1824018409d8c72013422f88028123024404f80390342012c04e82430472067471241a1813a00e40d581ad0062090c1eb85770ade15f40cb8191033a146c6ed85471c0239f47408e890a0202f629689b8813b00e405e8505013902f6048809f83da07bca56409d813a359c02e409d8122017401c80dd013a52ac0488f0d06d20d7c14e8dc5051602447868d9500ba00e41b48357291e4ab410d8dc51d961fc425d804b04ee38f41328b9e813b3c34756836903560d7c2b7857d035a399c14c8289295a08a431d804b04123a3401892f305ca3c442908deb0a0e2552048cec700bb017404e809f01b9017601c805d03de141404881a1017a042e219843f1d4102f60d0809100ba0274333821b050602f4359803903de1414105810b1d4206c43258067013612cc9e1410b835a06ac02e81ef021600c405e85810ade00e428284a3090623b404a89808217068404880dd00ba00e40f78505013a1b3429480bd0096042c24190f51056213426682391b5a12cc71741a180ba00e40f7809d0cce06ac0d683d70062024c95d410b80960682048c0dd00ba16042b7803903de1414251809d0d9a14a405e836903560d5c0d68ead090600fc04883d70062012c02482771c7a37ac132862d0c522f3421e8ef8812337142828ead035606b47658429096626646678a69012200c205ec09d01ba02f43668d94817b017404e85291ae200e40f785051b0a06ac0d6843f017a012c01883d71b1212cc4c3809511e102f611c8d78813b0cac01c805d03de06ac0d6809d1dc602f41eb8031009608e405240bd865602747718eeb007201740f785051d4a36340d681a91d8610b450382951b81027601c805d06d20d7c0d681a9013a012c3f882aa813b00e402e832b017a) (q (ReplayFast.packedGroup 6 0x504244ac38d27fa0bca418c5990369207e353827c90071abc3b547c3877a1b143bc47c1877e4f7224dc4910936160a3dcc45902c509c631d8271040d1ec6335882e8f5f01cc3359360836306ac0d681b08f5b006c95d47a183221522085c10b1d8610b475245058d4e036a014c02b00510816087932e836307b40288030817b1144045c495259d00d602f81b1017a08143d08499007202040d880bd0f42126401c8293040a01e403e83690aee0d7c2be82451d9638446e287ad006a141414e8f0d0a9e3c54145808a8f5b3b2c25d84b31e1a1b4477147a1848a2f7205ec1b1017a01746ab8499131d00d633e81b106ca15f4102866705264b9412282371d9637147088e3d079e018431d849900723654015801b006a026c9928209040e0b94173825d1bd61bf40919127050603cc3e087c30f721e5c41b87b11ce617dc44b808708fe3ab421392ce8527091495141b18d9a1e8424c80bd00ba1eb40d882411d2906c605e87a1093201743d6803903620204149881f00f2200c25d87ae903f1b6c44a4803848236d23d7c651017a1e8424c805d0f5a1ebc01a803900b63c9a3d7c2411b011eb63d687af0c5e1e8424c8039003608242bb835f0afa1b344c486d903421df419c87490ff7105c2a347ad8f5a1ebe05e87a10932017401c807d032606c23d6c6d90f4202f424c805d0f5e19843d641b1845606c23d7c7a1093200e400d909b0c5e082401580bd00ba0d7c1b287fb064e1ebc1b4835f00f20864366829c8ff707b431783650afa0b9c37e94408933014424c47a1817a20c411b86d91c9d14161b4835f224e509c3e84011802205a227dc7a10ff5037606e8ee2893318ec1398206817b06440cb84990a0a067440184fb08c2116c40f807311c601cc0d381ad007202f499a481f8aee15f42a388df045215f42b7851b035606b46ec8e631cb6207c72b44fb833a1414401857706be0d942be88e11176025c191806f00ea151c46f82291cc6396c2968db10c5e0da41ab835f06ca0a5c11a8e2104120bd437f8a4514460c1c14584fa91bf08a46fe480391be200c45d807311c7045c01c48039ca6200c470c117011200e246fce891bb638040d585770ade15f40d6846108b6146c73e85471d02207e280852d137226dc04680309007380403481e71d12376c2bb857d012e01bc03a8db50a8e3a042968659100602748988e851b0210c480348039d12376c2b7857d0a3639f4280842b19c1126624c85058036011c01c44998a0a067474684990452399a282c19d0932090c1168e52893306ac0d681ef00e61414018803907ae045c24c87bd88ca025a24cc49926690f8e14684bb13062d0a1edc507184d03761f18eca813f06ac0d6809e817b1a9c06c408b8a6630a202fc08b1dce017c21387bd1d6202f472080450c5a03746ad846308b23bf47848ecf0c9608f474881951c2a12d441a929101e2066c6f740dd903e02f605e801b00a2037205ec3db2632017c21380bd1e12022c7738efd08ae3b3c2318d5b00c20f6c6f787bd1d6214042be856f0a3618d41ab879d1e4a1bd438d86df25250f6e0458ee700be02f478484631ab6115c76780610f7a3ac401d8efd084e4e8c79040bd83da1ef4758805f01163b9c0d585770ade15f40d682451ab6116477e8ecf10063c8428c84ff11be02340c680311c2a0f6c05e48df81163b9c02f82451ab63bf440187bd1d621164767864b0c4607b421381ab06ae0d940d68def008603c4413930f096a385403880310c0e08240ca82f49007017c0458ee7048a356c22c8ecf1dfa1ef47588623084e4bcc74893191bde4f34118852b0a5a39ac792928f1c291ef60458ee700be117c6ad845d0f79017e401805f11c23854038807f11bd23860458ee711c2356c08e805f00ea238c767815b1cd615dc1af83650afa067477e85471d220c8c29683031489238e401805f010201cc46fcecf1ab610e477e480390063ac402f805b01163b9c4708d5b00de01cc03a8071023a37247358ecf1c2a237c77e819703ce19646cc90071bdd23861228f0910063ac402f801b01163b9c915836906ae09f411b909b1c81200e02f805b0036200c47080731ab6091411b82411e123904748863511c60822470ce6b11c239ac401805f06d215dc1af857d00de01d40388dc9052e3b3c70a8efd0a8e0a1c2968c1c9007200c6ad84451df9200e02f807512223b3a2f7ca01017228ba02fc0dd01163b9c08d85ef1e12017c02380511ab608fc720405f8bde3c2402f8ecf07ae06ac0d68803006239ac0f682271c81237e02984972669017e2f78f0901163b9c45084971d6210b420185ef1e120da41ab81a70aee15f40d682451ab6011c06c8efd032209e470a854711be017a450c36906ae069c0d680db01be014413c45ef81ba022c77385ef25963b3c08d927d1b9212ec36a8f1c912f10bc20745ef81163b9c2f78d5b25963b3c01c922b1d6210bc08d8a5a8bdf03740b1c119008e025a045c4c1112e17bc6cc808b06d20d5c13c811702c5225e6ad808b103f08dc7204803835606b40f780810061058e2c081a70ade06b406f80d900a61282045c5ef1b3213042c081ab0ade06b402888971cd6022c96b84a1266a058c08688e082c717bc6cc81ad00a206ac04581ed00620f5c76788971cd60da41af8dc9052e058a045c08b11da3852045c8a11d9e) (ReplayFast.packedGroup 6 0xbdaa3bc66b0e9551b67528772a8cb07c40f78298a8b3095c08147e7871e35d40aa9366861b1f9c1865407a8ae0eb42e09406a8830a7414c8079265d50f61789401040d50c6037932ea7171d6c9c5542789da168c1f58518a8334f7414d5417a82601f414b4309874e17044a68309038936b63ac8daca8270a7414b8667105d4b562d192d482a316ac1c78150a8231bd493c871aa81313d42c15367a8024d9c1784e918b820eb492588cb1d215006178863f05e934be15b8d2ea7f70bcc31d8ddaa7eb16a4351876ca7d3232c4a64187830e4ab29a8c05326a122064408822a7cb172c0c381cca7c319a43a353dd8cd61d1a9e5c7a911a13c561d98f148d271af434953c38ace146a9e0c57b0ada146a611c6a5184549fe32d927ea76f49841e253a380de01cc14b539982f651229c4c36305be09e29b0c75511c2038c2e686631d694d5e9fd83caa647100491a805304ed4c7e1d8878b0795425e1c681fb212d4c763c183caa61b0e3438a86ab0ecd1ec62a580730f614be612082450456453a7adc2291eb54bde3599456a01f0e1492a4ff5a01e0c1c7fa52d383c6397e1c68e5e9a873e9c11c8f5685270a4c6ab82431a854b362be85770a8d3c461d68f10a5733d9c1168fa69cdf0e1473752ad856e0c8a6c8c0711b21429605790a49cf30e142cc8e788a0b141413b52a39a8a090c6ac527f8cba1dfa775ceeb1ecd493632e8746a3cf01bc04b801d02013a562dd83ad1292058474a513b85ba0dba893c12d033d43868a98f67047643da852c7a91061398e1c28e62a12f011c13b4f1184a20a5c93d80e50d663c44400504187623c52803cdbd1e5f198414c4f2b83fa2252793d42b28c21de2792c07327d53c8614e82970cce3c76039882e9e2b1e1c1e54f11a492515a761c3bd1d853c36281875e9e130eec92b4c278d42309a6bac5a71ae93bf62ca84850ec13bd6395872f0f264f92777d4612542085c03e854a9dd73d5c1138fa69dcf168ca18421f8b9a0efc10f4ed586f21d7a767c7410efd1a4e3498faa9d97053c17b4c51871a31441784ec78d924ba2761c6c90d8e372275ec6a704f53ad692f92f48ba30ef436482990cd635e210fc21f0ba235e2758c71718f11dae351876a918716f44614ea59abe234a750d3730a953a760be84170a953a5692481c49d2325349f081c49d1b07cc6ec4e578746395a742d45725722002740d251283139f6243917c9cf31d8493b88309cdf49443ec859910621d840578687200539ae2b394369ccf0d6c1784e63a4a21f641c68599129620c43b083632801397e0a38dc09cb71d6c12a836e9caf22f446481759276357a0b7c17502dd394e03780969b83035c6e04e4f89da4d5a722c1ab0572495a6f5c599070a39140d940ff81fe37aa725c1fb02960bda0a8c15128ed391693b88229c830cd46454e3d89a6174a71bc1fb266d13ee37784fa9c5f252c3f24e2980fa086a712c71b05e938662d18d849c2b0fac2524e1185ee26dc28f4e07a49a071a700c4e511bd37f61cf83a1168937e61c6836305ba09da10fc21f10f601e43e045d18ba221ec03e81cc9be70d8c1aa83691b7137be1b1835505e537ae07e80309bcf04fc0184de385761bf227dc4fb1401378615d8ddb85e60bd402a8206961716542cc8b0a9bb30ae40184dc9871a495c93782bb0c3537162d183eb1a5214626e0c5ab037d35ae39f8d6a9b7b0a646d7829c9b7349bc9f4836e9b6b0e841ce8b549b6301ec2354daf80f220ba6d6c2bb06dd36ae62882f89b3b0dbc93782550c3535f61c68d7c9b3307f413d48b3a68222cc03793409b27014c20046f98df2186a6c8c06f0f813636237846500ea4a926c2c3eb094136060fd827a9afb09e416cc2d906dd35e62e683bf0efd35d60aa81be9ae31b2430d427f85b209fa6b5c7390c35359e12a8faa9ac70e749314d5f8f560f126adc5bb038d352e1d081c69a6f16ac69b4d3f8726035c13e4d398d8e3eaa69bc39301ae06640df4d338726035c9364d2f876e0dba696c2550d0934ae0b085bb038934a62bc84a099f7053c28f4c7987d6147a628c36304fd30a616e827e984f0e340fe8c2384a209e25f2c6bf0d86186a3cac7510f29263e2d4898e97bb0de4a4a448d87021232414c4431051042e323936481bb042c06e4bd18772516259bc4ed28c929b62e0940894d30e3ca0b4a45886a41023a9c06b14d903c602180f08de71d4c379480987a62022409c3d31025201e1e98806907f0f4c41f44eb87a613aa3cdc1eb0f350ad60f582b488eb0f4423a4981870226024a6c5c1129925261d3894890630e1441847b980ea1ee2517c04521c1288e2c8943c941f11149c44a01808642924dcc635041121be035886e912312ec328828b112126de02c9096935716b4a36499788c236aa451c0811145263e3aa8495091e4c8c9494983875a492c46585c1129a0714393815b0a9126062cb949c92ff165c1e2926129392556967913104ed054e0a981be92a3170445e924b1196071c4a7c28b28ad25361d6877092970e142cc87d924a206cca098822929316e49fa49418b8a0ee43bd493d8b3a135c2f3493b8b82492c46581c5060e1dc249bc5b50bad24463c392f8920b16c42c685d691e3364c6c88582852b026c01e829491db175c471d2eb0ee123862e683bf0ef5237e238858f0ac9225e14c829d0146))))) (q (q (q (ReplayFast.packedGroup 6 0x576e31e8400abb316d42db89fcabaf49dc4365247929620c41b19246a6270e8498955d590f21762ae9c025003603626c9c66d0c35127e24f8d92aba34a3c2a2425b84b61a126d5cdab07f5573ead595ad9ef656b47cc44238c02108aae6c5790ad61472ae5c381036557261c8876caaa7554c46848e391c61762a12d42510ed571e2da943eab8b0d6c1a882f2ab5f07b4ad74e37871a09e471b827cab8716b43b655c187461e52adfd2cf0a3d56f61b182b71b792f261c28bc89aeb0e3c6ba53fd81b607ec9fe94bc828713c40a155bb89e20622995c2bb265556e622391caab6f36b43a34d2f835234ba4bfc38112fd56d635294aea5474a8c12082451d1d56ce1c681fb1c964e2417855b186ee06d2ad5d5ab23ae10bc8fc55af83e209e2ad6c42d1f0d56ae21d8447237d56a631d86b0ab4f48dc25255a582b6152a255c4f50955568e2c4858714d556860bf92ac9fbf099c1328fdeab3f567c12082431f31567e7b6824523495676ab986e4a6eb18dc9ba86b0ab3718c431a82f2ab1b563453155998c660ffa65ec58b0b0e32f2acbc7311985565685991ad0616453250aca1514520a9452c4b098b1a16242c38b089b5701646d55593970e15445c55389871a4e2268fcd1f0aa2345297cc39129061db2476c5b511d93dbe97c8f6f045a090c7ac4f6fa5f23d841148f6e973b18145ce5591ab223d7c1108f4eab2308dc11590ecab1f55ac49c49e593ca273c4c089f0ab1b1324537558b96be2cc44c08a98ab13032c0185587856e0ee419141438572050aaabc63b276912ae15c84aa85cb0b94aab55858b1616342c48b0eab07279415489eca6571c44995558186b64caaabfc58b0b1229c26cec38d1b3955f627987370a912c762c5858d0b0e2c7273ece7d233d55ee6538bc713022beaabccc731a56330a6f3c04f1bcd55de3ec8980aaeb47b4907843b1f1d4ffe1c693feaae718e41fc4d938c72364aab8c35b06a20be2ab7c0491bcd5516aa28b68967b54fc59e556d914200e2ab5c37706ea0de455e556980ea559e0258096a8e316dca3881c49c0f0e8470342e38096394a16cc2e305b15596ab29567044e08fc7af55679e9e08cc8765565a2663e641129166aac718f438d4dab871a014c02b8daaaac3552c4f6555f86c60d5417c4895871a07f43188279112a0d8c0cc82f8aa835504661555b8572556aaaec63b05ed556e09f812aaab305e42a3553b80ee01e49565539aa7654e2aabd2cf05ce147aaaac58b0b1232a26ecd26f1bb20dbaaa9c8190bb1526ea4d8a7eaa7354e450c516b85160a1c8b555518c1a180438d554f80ee01bc0cf554d93ce0a9c4f64b3d967a0a8c598554b93ca0a944f355498b6e0e843f1c5d90fc6071aaa3ccbb0aae326aaa2c33516ad550e14781c6aa83154465d553f854e0aa459654738b6e0e84a39553d85ea1bd4712d4011c4954ee15382a913fd14d62d88534aa730a8c5024e859196492c12883b51d0954de2c9938d1a550566013801b02b154d61d183a1172554ce03e85468e4b26dca288725094954c62d292ff0ed1543e09b82d30b2518461c287d924a220c430880af2a1d54be99781beaa5b05240df54ff8c7e1c7259bc5a7166d3186a7f8c60a9db0074a76552b803a006c081525f8412009c30282c08df3497c37c85828e9b1d343bd5529866e3312a93c33d0795549637d82c09547068c0d28aa29b830e4c6e0535da6ba083a0a9c5a7072603440a955238b964dc2a6fc3b529bd54861bc8760aa3f13cc2c1551d874a0eb46474d3f8d4e34fa407c60d26f5200e1ca8802861f0abc1ce94d3101e0c3aa8dc39506dd5466a6787e4aa2f18f439055158c7a43aaa89c0a908f94d861df8757035249bc949869926c154469a6851caa1f1a1c13d46f78dee1c72a86c74126e1542e06a8276aa1349d440e5507872a1abca639268a9bb0ec41c494dcaa0b0afc1925503876a49eaa36c3a328d905ae92588cb1d09059e0b5800d02cd5406393854aa9ff0cc464654fd8b2649dc51148d3870a233c46994fba99e357aa7cc04701b553de15e8326a4ab22f43eb837d24aa0b2441154f584c62042a79c355288153c637a87469d9f0ee476754ef8cbe186a16ac6ff05a953b600d8104a7cb0edc9f254cf870a533aa75c211052d53a615e836ea9cf09e4a72c0511371538e0cb846ea9c3510493654dfa496232c74883631d0953761289275119e1f9474242d583ea0b52a6dc63504f538562698e14a9b3523c2bc9304a9af19846d7459386fa164c09b81b2a897166409b944aa9ab2074a69c39d078949d61c285990fb2494493a4e85875a3a12695c3a51a555346300871ca4eb20c493a8760901b08fc8da47db80b2442a169c7db101a0b4aa67c7d924a249541678822a99b18c438e54cba996310419b8c70a9970ccc19a8c48a9930ec41e554c784fa09e4a62c051227d52fe3cc94bf298308e411b8f6ea97f08d43cc54bd80a2013c17854bb991652de69187311a314fa69f4881a9ae31b1c6b854b585ea015417954b383724d9a49dc3a712761f5aa58c5c1075a0712a57c3910e2e16943b654ad875a24eaa55c197294920061d68800a9530fdc0ab92a6a94f168c25485790a415296a1e804b05e128be2138a2ea947105423654a1896e1dcaa4fc6350c620bdaa4ec6b301ca0a6aa4ac4ed291f0fac95342018402) (ReplayFast.packedGroup 6 0x367c6b9828b0976306240fc6d506c20dac14e83e3017a15fc1ac85750ada15ec36d827d2136006ca5c881f1b9a3adc41e8f1e903f281c1158db287c71b6cb23863508061d6c1b587590aea0d842bd804b08c64ef436a811905c6025c0389567054200a432e83e282330dac1ac8118900b13fc2958d0a817b109c4028c03103e4b3c05e96370dbe58fab1bd637086a10bc75356379aa210a46a440bd900a109c40f92cf017a300c6a6964b1d45207e6018805017a109c40f92372c6e58ee2bf856d09461264250481f903e300c02a814f1371207e601856d0af6207ca72963d2456147460184270c6a19dc32d865d0cc2201405e836106ce0b9c19296411db258ec7415641ac8235442188d54ac8310d421c8ee0ac7b300c40f8499100a02f42bf856d094258de36f9640903f15fc2b6881f136e128c36d84a8903f0dac1ac881e9807300c40280bd1ab23b3421c96429807201405e8c030876597a601d6571a99201605e804b100a26e43ed8c032c6e3b3208cc11904f9300e40287db009626e405e8c032c6e3aba601c42d2ca122a62598a1e900b0d84454806f00e201cc01580bd0eb60dac3ac836703da02246018dbf1cba38244028ecd0c6a186c14b865d050e0cb476c830b142d201645480bd00e639741188804980722a40398c03086e20141188e64900b02f4213856d0af658dcb1e923725e62012601c8a906c201bc2ba807100e602f41b5857b052e59a4b35865d0cb60f8e2a7819d06c20d9c1968575039a0f8c6ff82291c050f8e1f18db3045236da1f1c3e31caa39dc7388533060e0a2c60143e387c608a474b566b833a39a41148e8eacd322a4015875b0eb207b4b17861b0c6a3abcb28c42b1df522a60258427012e0474213804b012e02f41b583592ca2048609088a91d9210a477048a9887a10ac76241219d463a9c2188eaa817b109c45480bd009601d4ab483d706d615fc0f681210f72044c05680312c7212ac9d7563986d60d6410182090c7609f2090c427024222a405e96652c72109c45480bd2ad20dac1ac9650accb55a4b30836b06b23abcb28c9b7281a4b3a454c1212cc2091475788a5acc207b43208d93017708ac7344013914a22a43c987bb002602ea05ec1211a92109cb308d592ca235444db864106d60d6405e964d90e609f2090c1212c9a110cb325667845a3502b32c1ed1b26598e1168e64ac9b04842218447084e3ec403a8d54aadf0f5c1b5857f06b207b43dc80ad04fa00c4255820282435984213964d1ab201d47d896612c9a35642138075009655a41eb81ed1b26082473480651dca10f477d406583ce0b0c1e6836b0afe044c08c8dc71b2e02b403280312ade04846f682950a023beab30c1ed0c6a53bab2fc44f1d91597636b8edcacb74c94372512b898219b4040912a9b271d6c3ac83d71b25596636b8d6e800f1a240038e34acaf10dc6aa56558eb21d5c3358744a7c31d643ab93e0aca710b45005651889235529c8c623088e4e42b27c07b020959362228efaa8cf519c64d564b88823b14b24c6df1db9591e36f8d6ea9df1d6c3ac83d729dd59162439310ac873bec21d8d54ac770dac1b082991cba3b4c182963aac833b74b1fcec1085e35bab1cd6391d5610fc770563d9d1610dc741563b8512301ab1cc44308923a9ab1bd637085a10dc75556379d92110c75156358322384ab19ce8300da3952b18ce6100da3b12b17c75b0eb207b41ea86410c3558b631284ff09020f82b15c6230c423ae2b14d23709a248d2b13c4d709be1b5c36a80df1fce589c26f84d701be58a436b8f3cac5358a436b84df09ae037c1168fc8ac53136c26f84d701be1b5cab382391f893efe1338fbeaacf01ccab35627848a135c26f86d70daa037c7f356258c7a494ab11c52b0caa1cd2000c4290902189c20780012621588649b92fb29a5587e26c86a70dcd3b0e3ab8ec2ac3b2074410961b8fb2494440c96199136208ab0bc03b0c4e0f9a1f4c62d07d1531617394c4ac1f1c2c4538864ac17582cb078f8cac2b0d941af8322ac2714fca0250e1a1c208bc1118f56ac1358248fb91c9087a4802b08c22b22d9583e8e48445240158361148f66ac17582c7d0842f23c1582e21584391f055826b0491e108524862b04c40308625822994c659265124d6243803f126a44a2b04d1d5085647da3fac7f5041d3a96752943eaaa716d4aa9943eac0f04b428f52eb8b6e1764975894cac0b15e42b58518ac07170ca0a56018ae2179aaffc1170949238e2da88e28fe7168c28c43e98fe60fa29abc38926ad57f62ce937d0bcd494e2cd925284ff0e341b1827eabf7403c9c681c4abf30adc19d8fe8abef16344ef55f58d461e043b255f387161e2c3b555f1877a1de2af7c1f701493eae32f841c8d2f1a5c7d555ed81de12faaf5c37d03653ac60a78eb097930ddc5e44d3984b234e2585c58b1615230e1d588c2abd30da401a868706ae09f244bd465112d3f062148fc082870fcc0a180309ed30ddc7b455e7847208848b04f2b8c623caa4a8c39f12a150962da94250bad30261d1839f073a3022af2d5ab2aea578e7bd843f1f315786179921b05e145ae8b59011051240ea1c1c3830ebd577e1c081b4abbb0d441934bc987022f229dbc025003603827b4d3b7036912ae09f84aa9eb73d6c8a3822b1ed13d6e1208f5a971f16d42db85b1171d)) (q (ReplayFast.packedGroup 6 0x1ed46b940038e0e002c02d816d080602f44c38f0b1b2e00046e385291cd208ac6ac810d08ca0b8a000c62700ce12cc2668fc110962124001888325224c3c3df800101e617c4151868e930f002c38380bd0f6a1ef4259910725051ef632580bd1b9610343338245048634d46db936b25ca374c6d493b110dd1ed60b684030a521ed4028822d048a3504037810d0f791ed61168d7e881f100c20747078e0e016c0b6963b017a02bc1b5835904fa100c3da8f0b04d211945e6470780b6002c05e86cf0f6a3c6a206cdc7045a36ca005c05b017a002c2068f1f0932367c3838f0f0f6b192c31187b48e0f1b64798440d8016016c05e8627090210346b0806100764e84988440d80b61204343800b02da58ec20686e4881f12cc207440d817a1d6c1b5875906b207b431a93bd106e12cc6e7827d081701bc025810d266e073c997400b82da58ec02d8403081612c405e875b0eb215b43aa857b03da103424c863b0d62097400587072886261c4cc84690906090c6c1888525e614843158da10a0e269a383c05b096212640b6963b0eb61d5431d86b104ba002c05e87070906090c122822d1b0634c46bf888525e6012c335862b1b4208246d184fb858613ea383c4b102da58ec20180bd081f1194667400b8016365a206c16d2c76016c372840b89621d6c3ac81ed0c6a102c4d7861a881712c43308635017a1d6c1b5875906c207b433988370902120c3838e6d05320a2460c405b88163abc02d8eb30db23b0202dc16d1d4e36ec75b84b11b763adc328816d081a102c75786351d4e58ec05e875b0eb207b441b89b3090a22746c3883b01464c1c2078e5900b6018403586611b5e3524702810d02ee040a6ddc40d0a5239641158229253526ce2058eaf0c6a05b4b1d80bd0eb61d640f688371366191432d86611d6e396433c939493671d6c3ac87550c3600a44d986891d821b4c75b86510d760a0c14494b91cb120de66789991c3510362058eaf02da3a9c05e8dbb096610349858836881b019c3ac8757081e103432286550a4a1d1475d530ba736224475b86d31d81102e0b68ea7017a192c2058dbb250620ec44680bd0486091473f8d4925e658ac338440ba616192c05e8243048a08b473f8d491cb201bc97987d12c563aec3388887261e102c2958eaaa61705b475384b109663adc6dd852925d739641188233253739fc0ce8d48a507019c259930aa2ef3bfc24c88f0916f1d5c78588b7006d3a6679184991b41386e339861a9aef00fcb2248578db23bda383c4990db2369a315c48109060f8e6f884991aed05b638383e3017a1d643aa816d10ae3abc6ac80610c5618fc98c93c11bda1c8c28082e7033e1e747478f17045e4a3c734462b87c6215c757816d0e0e100c23580bd0ada15ec28c862b1e25215e0b688571beb09146a4485787c605b43ac87552546215c686c63f263222fe17393c10e45215e383857b0ada14641f1816d080611ac05e862b048a3592315c4ff19c515661228d5c82db1c1c1f180bd02da4c64979855910ae18ac1218ddc90af02f41f1870702da4c649798dcd0ab118ae05e83e30e0e05b498c85590c96188c94d45599d5e37b428081911c2614b480585e9279912d629592830f3905b638383e3017a05b47578f132c6a18ac29693cd032e37b20b6c707017a192cb15816d1d72215c25a8e1b032a05b42ac4857817a20d494880f11bea066c2acc2431d3105b60b685590e0e02f4325822d1cb213fc805455982da15640c888059bfe08c47014559832a08b46ff416d8e0e192c2bd856d0a3202f40b68559096a20e442b880509fe140c75d8ddf0dde588c17e83071e3a39fc3008884900b02f480545598e0e15ec2b685192c5605b405e8559032a387470284ff0a564b1c3ce45598e0e15ec2b6851902da090c2ba84030af6151474d88051cfd05b63258707017a4dac947816d096a15620b6c66b1e3a0bf42bd84030aea1c1c947854726d61c9c26080bd0eaa1d5c41a883925224d6c9618d0d00d6373427f88bf000a05b26e6c2431cfd3436947936b0ab3090c701416d8a5a343c2ac8d0d02da162c97547078e0e3732781c7590eae23ce33583150e8d1c1e47983e31e063bec3839176a0a341445004707a6d6598a003c6230dde19c44449291114e4e441f383e10e0e001c6ae48f387c63bec6e688f322ef09146aa4dcd87c63bec601c2431d1523ce75586230caa02f49798f010ce222244439291261e594c4378de9031a383a474cdcb1d66019c3119378910b01548bb481f9d26091c6ae43e3903e13741f18635017a22144748c031d563c044798de9236e090474548f39402209c987886f11e6383a601c88507c602f42959333106a20e494892c30482300c507938f1cfe46dc6ef4c0387c62214393863511d209049998835252202f475c8e99180646dc685c5011be9300eb0b86db180523ce11582411cca4e14745488587c623cc20187590aea1d5c2bd8ebb110a08ac72c48f38af615b431a88e90a320f8c201875b0eb215d43ab81ed1a161974442861b1b9a23cc1158e749b9b08ac73248f389fe23ca685c6df1e69300e2bd856d0a3215d420185451e463acc77f8805006d23a63ac875526324f0438d481f87c6207c36f88e90cc2281e1158e7a91d318d405e875b0eb207b4474861a903f045408d86d506c20dac14e80bd103e) (q (ReplayFast.packedGroup 6 0x16e2a3874880771a1c26080012c5e00ecb3086650dc900ee00089b706d60d6413e962f017a00ec32d86610ce64b3c0678a5b00b612c405dc22b1cb9016e1158e70807700044db836b06b209f404284c12c5e02f423686e5259e198c06782450aea15ec2a28085098211b477d8ecd1e2e14ac52f400786d60d6413e4003910a1472000c0010076598400180852256001a01dc0030002598412280ba8003000401d8ecd048a000a01dc00300023a8c01d8007017a016c768862709024c44415889302da09749d283131da505b60008ea3000e016c7688481000600ec05e86272622209c31a83cd0eb61d640f693df2136008c30d86610ab2397476b822f05ce3a0a001c007098258ec00080bd0eb60dac3ac835903da000c31a96611d4635349de805b1da209f424083131da620dc205816c86271b4c76e405b8002598436c8edc8007000402d8d4d00023b34001806482db12dc6df400380023b3400182431d05000e00380011d46000c76880bd02da4dac76b8ed90c920f6c764400380023a8c3118007098258ec05e84990006362c12e803f090643d441592910f7622247398dbf00ca14a476986470ce101961168e5c80b707b402d80650626357431d8d932ccd0c4e00384c100ea0c4c1f08f1f0cca08b473682431d2617c46c6930887c30f5c3ad875903da18ec6c9861b0cca08b4738431383da0c4c759863b1b264baa189c647000e02f4311867111124a4487a83e1104a0c4c74c931907c50f862bf85750ada15ec8bb4313817a191c00386230ce222249488a0109fe0f840cb862a80cb016c1eb8007098258ec05e875b06d61d641b081ed1e163abc6ac84990c76365c6c9861b090639a43328f0f05320a2460b80951439016e1eb8007017a1d6c3ac81ed00b601941898eaf1e1e199430d863f1e263becb16882d0f9606440cb819d1c2637b474782cf27910c4e27d8eb7062639640ce82311cfd0c4e0f687590eb60f5c332861b0c7e3aac75c861f00ea02f429182fd1b9a0c4c3e88e051d761924377852f111513ee0f684fb1b2618fc0038481098258ec05e856d0af614643048f011e5a14a46e8883d1b42045c0cb8d0b14d518260f684fb1b2618fc2bd856d0a32001c24084c12c7633bc28384ff032e37a22f8c5750af60c4c30444fb800e120434383d7098258ec3ad87590ada15ec0f686e50cca186c31f822d1cea399428c84ff19dd0f6eb16929111124d92032c05b07ae001c05e875b0eb207b46ac8d611a92199430d863f1aca01949b28889252258b46aa40659ab219343248d411ad202043e892a280b71a1c35980070017130437240078002002c0328687000e0f6c27d8ecd00b6356227dd6611a9a118c9de86d50232044e0898ed287b7001c005800107b613ec76645598c8a196c32e86611da63b6472e86790dde079c3c944fb80025922211ce830cc208bc72e440f845e39a21edc0072cc20214951822b07b639a2003c00700160914000840f00b659646b0440facba3b4a0b6c7590eaa3432089c04b0d6602f41b583612ace394c72e8dbf05420a3450d400780160194343816d000e012c03a84592ad2044c08c956f0846081a003c0071be90f6e2ba857b0cda148c0408313062a21d2003c00b02da019430f8687017a24d41ed82451a6253146b283cd0c8e02f46aa84ff000e35a411690571a810f6e33792a282db000403280bd0c3e3a8c1e686790aea15b43ab857b048608b41228e831cba35349b592f3032a3b6476b8e090a9e3b2428c86ef0a5e13fc68792c7136a3bd420940658002019476886dd1db901960f683d72cc205b47578f0b0c76364c734822b1ab2012c03a84592ad20194104416d83da05b46c9863b26e611642ac416d845a09146a0805b88b20474ab4400b80023b14b308ee509f6000476296611dca002c7788ea70c4602f402d8e610a460c4c17e83151c163bcc37786490ce2221c45687350a5e3b8202dc0011d8a002c7788ea700b6598477282330336354202dd6611dca193431180bd20a23792005c0011d8a598477287590eaa07b431f93191b2622fc73082311d0d000e3ad87552b5100060b6805b0002000c772800b1de2103c1ed44fb84863a1a207c0bd093218ec1228243045a35447438e6100964dac44296391de613ec6f243db800205b477480031dca0f6c776805b00163bc405e824504863544743810b11124a44500819b1bc90f6e000816d00b6000c77286230c9602f41228243045a35447438e6126d6199c77992e51c1619c49bb886e801709141218d5125e63a1a001c16d0002215c31a800100b605b4b1d8403017a1d6c1b5875906c215b42bd81ed1dd2000c776800b0c3619743308ef31cc258c42078d8f05320a2411582291aa23a1c20592f3236e370c7788de50a4212ec1ed440f8c4e35dc413930f27063b82005c023213600040b6800300b658ec1b583590ada15ec13e800b1d0e46dca628de50a423bc428389bc801700ac1b58361048208a46a88e6108160a74a5c4003800205b43698ef68003016c05e800b00061b34369840f090200046ea8529140e39ec6b78229033a3a7a207c6d31e51000e02d80030902120c2078f0b0932365a207c00b00b6000c241840f09321b3c6d3440f8016016c00184830f6a192c24080bd0f7a12cc4744003801605b4b1d80bd0e0e000c24c8d97081e) (ReplayFast.packedGroup 6 0x183c30383d70856110c21e840b0c130194213802b0046108a2f8c065084e00ac011842307ae0f54b04455987ae0f542ac91c1089246f22acc437086247322a7c59f09f7170c2f3449984524552206c4270c0e183c1eb8499081a0f5c24c83d5237e008c0158065084e025c21f811d23d91266011802b00ca109c04b83d509f6047424c44fb884e183c3038676896b09947f044998932472c216920e893310cc21491d68847047404b406587aa0f5c211845d00ca1b7cb05445dab5610e422784452381108e03284990dbe108c22e449987aa0f5cb05442387ae0f542118495885610dc7be43db870e3c52032c06507b50fa602283e888bb0f5c1ea95ac88473ddc1f1c4431f110f6e1eb83d507b63dec7c384291f1d0f6e1eb83d507b60f5c1ea91cb085e47b2032c06507ae0f541f1440f890a2662206c67723f1102e33b91ee87c70f847bb84311ef10f8621e842b1f090f6e2208435237d01962228064813b02748074313abae2602171c33b2b4105be0f481eb069d05b610382f6817b137405e411989a61292085c3a3078902f61ea83d7012a119a05dc5cb2ab1027693b87f081231bfc0968dea811702bc73c406587ae0f5422584392379018627693c3282900ee38b95f88017146ca16851c800f4b3c06789b6800719a443840018006001c0058e870002090c7724001800e000c000800b1d0e58bc33082291cc1002e00180071dc200043ed82c32c5e19044db80bd0ada15ec17388851de214746f292350a06002c77286210ba6199433386631d8a58c405d8ef2801700043ed82e70c8222142b6857b0a3a48dc339962e800f00ec003866f00021f6c00582e7254500ee00380010fb6002c17389b700b202f42ba836106ce117c04e811905c6559cab48097246e01c4a0a8323100a07346728c7b02c22dca003c0010c8226dc1b58359000e117c04e964c800f018400087db00160b9cb17864103da001c01d96611b26103c6ac403b9a9a108c7664007800226dc1b583590076018400380010fb6002c98c962f058602f427b806508ba37b46ac84b51e2e19ac2074065800219044db836b06b2022cb264061800e00043ed800b05ce58bc05e80651a8a018474796610cba198422e84231d3658cc91b84f70f39019600380010fb6002c173962f0c8a26dc02c80bd08be027408c9569012e48dc741807109ee402c701406180021f6c00582e70c8207b46a280611d06364c1198e5480c3002c00087db05ce3514003864107aa02f43ad875900c2019474d93330f3a20ec27b888d246a08cc24a8e55103e4c940858e9680cb002c00087db05ce58bc335822d1ca9001e00089b7000e002c00087db05ce3a2c967845f08ba35541238efa801700044db800b0c8222142b6857b0a3a48d4003c497092a001a005c001136e0dac1ac800b007748d424b8090801700043ed835906ce3fa2001c065000258bc001800b0cd605b2005c00b00020194001803b2c5e02f42ba857b02da19b42a28ce5012a2a12089c38524c61fc2005c00b0a4a05bc089400b80ca300c001c00b00760004320856d0af64bcc001416f8076000422a93ae822700ec089852d0a56064470e41139db214bc0c88e08801701943378001136e19041ea875b0eb248dc91a800b264a38f2005c001246a48dc032866f136e38f40009235001626dc08986a71dfd044e000864100761534b178663246a01940058645136e02f408992f302db08b41218e548227044c3538f228227188433886a7110e3b447368037261e01b49c140bb8dde4e0c998870a80cb00ec00580010c8226dc2b6857b01761184785806525e6221428e86a72469019601d80010176118477d80651d9a58bc32083d50eb61d642ba857b1d1e08a473493250cd63c3c78b8545096214ac67f40bb8076019400580012c5e1f6c4db80bd259e48dc05d81130d4e3b42089c14f09ee0b0c1ac857506ce15ec17a81130cba151435388b71be212d477f41139d1e37b477d82291cd219ac25a8f168177000491b92cf007619042bd92f3110a2262032c00107ba1154b32403b800200ec0328113114a0004b178ecd0cc202ea089c24500cb000401d864103da3534b308d932cce356201dc40309820004b17864107aa1d6c3ac803b0cc24c942368001136e13042e992ce807702f4000962f00760194201800b098226dc089865b1e161a9c23692ce8227002c1158e6d1ce212645228d7e80cb0dac1b08d411ab2196c14c8d6109620a243398c1880770914b33400b80021a1c1ea86410076044c0058d5909821d6c3ac822d2cb63502005c113000226dc343836b06b209f4b17816f0016199c0b680651d9905b60058001136e1a1c1b5835904fa05b4b17866702260c4c259840c86270004b17800b0cc6199c4db868706d60d6413e816f02da045c0c8836106d60a5c2ba83670af607342a7832d14820c4c454828713e629dc0b08dfe862736cc6d4830b1ba5002e3438113001505b600087db00b20f541b3857b03da05b20b7c001136e1154ab480cf259d05b6037810d01464cbc96b816f1bce04aa089c001136e1a1c1b5835904fa00ecb17864500b202f42ba83610eae0d9cb30865b0cba19840b68461132e48dc067809705c601c49b881cd065a0c4c08984b30962373a189ccd919be31dc74a8b7082db35346b08d410cf212c4144939d260d)))) (q (q (ReplayFast.packedGroup 6 0xd6417882a30242141c71d42a38002141c713412186c20d9c19180010242141c6fd4121800204842838e4c82430c1c2978c3e81e300041b3804506b20bc4078836b0afe15b42bd82770db20a8c2908655132e146c09086310f262eac5d783df1d563ae42818dde8f2700043c941218af615b428d875500020d9c1ac82f10eb21c8c36f81210f271e4c7138e49059e375a090cbab125a53bc0904793a62a0b341688ddc8cab15b42bd85750afe4af41b58359000209dc1b3804505e203c43aa82a30a42265c5f08bad1566146ca7e8bda8a431b7c2534507846a088472a419b808a000471f82351d1d06562cc8f68808b067402281950002066c71f42a38002141c1518e428a0f099c1328d9a895f00041b5835904ee44c4441419b846e35620cac245000208e469e4045804603c4000875b06d615fc3ac83590ada06540f78661270a3c0c30d86d926c618cc36986df04f212840cd8daf05fa12bc28385211e3e390c79180371c2e193c77f852f008914860008521014a1204669452184ce2f3411b8481090e35449a38d8e8a0f00047158eb304ce2f4a257c56d0afe12842838ea71d6614849a384af090a361a290d63726e63a8a283c0230ada15fc25087590eb607bc30d861d1e06141c7748ef11de61bbc7768001014a07941e686790c9e1e4c44791291b1e08dc9a38d508a0f10a4220843d0a0e357443e8ed08a0f12046aa84af80024d1c5ef8267054709a46bd419b8046065433080f106d61b4c1b0829d04320bf4a5c80730dbe4dcc3ac875b03de186c31993631e060484283819b054608dc6a68d651ad219442958d49008b011425742a3824215ec2b68519000215fc2ba93d3014a22dc4608cd68337000471d82371aa9065607881950da61b7c32f936305d23fcc1b5836105320a8c283819b0a423b842208d548a43111421e8d508337066c2bd856d0a32000471188b70512306a283c0011332391a151ce59045635220cdc221046e35020cac0f1032a066c2bd85750a8a00041b5835906c21b4c36c86df053209e41518e611cca39dc7388431096214ac66c42a38a0e000411082a31c760294726852b08623072283c001044238ec7238e4d0a560a245d0419b800238cc1108e5c832b15d42bd8d3081e3000472885071dba148478d819b1bee0654760862d1e0e10ac0788827261e195473d806d26524e0c2928d0f1e69195660185071dba148478d8f07033637dc0008e51032a3b04316842b01e2209c98786551ade14042bd856d0a364e14685936b1c3e26cc67046558002394411293331cf63c0c79a41958046141c76e85211e36300c31989891e6a19540cd8df7000239443ad87590aea15ec78385450a5631dc4ad898d1072186c9ad86611cf608940368d6f032a387c185939e98ef3c1c2838edd0002394463b82211cf534c666f83171a1f1d643ab8d0d8cba1d12685c5750af64e142a3495ba652104473d806b270a387a290c00104723942283c0011ca2141c78d82271a15141e0cd8df7000239441ac856d06ce15ec32f93631e660be4168895b1d8214842838c5c92b7008c6fb80011ca23ccc168836706b20be43ad87590ada15ec319861b1e0e1474281895a9a174dcc73d4cdf8eb21d5c9264c77804607bc3ad8759086e10ac78d8ec10cc218cc30d4c038002300c7284c198c021d120cdc0011ca2066c601c2351d3d066e0008e51046e066c6b74a7789da1462535c023076a094415b88151c8a06b4af494bd006254eca754a5f86c60d541784a5b80b226dc801910a948b008c06095889437008c31d892a8073008c0d880389327264c50d8fdd09023f5250dc485090e472a4c9d2111fc2120c8ec40bd85522a62011c0bd0046264a503c37306625882500c8c324924c0210ec33b043923ee19794de817b02f447d49bd876e05dc19d87cc936b163449b92fb134d103e92588cb0bba103ca1f49b38a663cd24d7d473051650924d3c3770215266611b8d60930f0ee43be48e9875e23a242bc3b310ad24d61d8927a819b033413b48e986721f3246fceeb044a08fc8ba48bf848e08f47ab47998f3208d411c8221229d22de0008e3b1c5613fc72448ad8f4a1d82441c36b1105229611b822104723d8244fc00104ed224e872822b1e9522462e784e0910f3e0c4438f8c91170394a034889a6be1dea443c42d1f4d2216057811e9107000413c4875870209a40da486f80020dac1ac827890af0e2c98e4645877a1912425c0e50982552241ed2fb078920de26285d8905b11c4892481f870e0cfc78a480586720f6a3e2ce6707951ef6000911c8f770e5435287668f6b0e54a0742d785ae23241a48d5e8f3b05246e047358b4a1c1e3c586a528b91916362829c8c571e2c434460f872e06fa246c38709191826879822b1ea9181e29990d68be3169428d4559a4c206ca246c2b706720bd2211c3a311d9103e0ad9500881b1a34246440b90f2494451143d782b617721eac7e111bd03ce11c822122cd019e2e1854680cb0ec498b40238be210341eb8431081618242ac83d500ca1b4c36c91d1239e008c088811720463f4c033889109760a2c04d802b913e1f140794023884e01940158023012d0f5e03284270056008c211840b084e01942f8840d0ab200ac011809707aa0f5c36c91c30da647148de8111022e40847e884a5096e103a205c40d084e) (ReplayFast.packedGroup 6 0x9da445c37714c107ce0f781f103da07cc6dc8d7f11fa23fc1bc83a31116235c1dd829911de1acc2de8773119e18440e788d483e707c40f680cd03e60ddc48441f383da07c406680fb120624046dc8d7f124a23dc51f89270c222484467881d0b6a50fc6d183c50e4e244c19781f2920707b40f880cd1afe222c0f68903121a24e46dc881d0c22272a066c3930199240e0f781ed066a08a411a833712d2388c710881512c1222e0f781ed1116365c1a8832f045208d4ad787990db243da46ec1ef151224c415388dd125203ec6bf890f128e240c4458d97076a0cd44974d979b2e24e2481c1d71205222e0f781f105320a5c359888a929f253c400490386ea0ddc4814dbb8b2e3da2449c893044208dc7ac4d7f83de07c46bf4db9872a308a6dbc7810d4a51326d9c1990a3536be368829a9b530ddc2cb81b29b4f1544a384d7f877a35fa6d1c385066a0f126d0c3370789367e2aa8904830f0edc0c34d6f8dfe35ba6ced45b0bcd23de0ef88f69b2717146c94d9b8b8a51aa6cbc81b2496232c6c34d6386620de46b1875e9b271e1449e4d8f8b163b52440c8810789362e1bb8d829b0f2004a4e94569b0b16a4afa4d838b6e16341e28f6910362084057924b1032071c2ec80e50982047a6bfc6c5053135ce2c585d69adf04b492940fb83de07c41dd80fa8c1f16b43074d55a7d2269a144c28b0512405a668c4d31b092a260ee88f68c1309a41338fc2805f00bc30440fb81f60a5a282d0ed045a44ca017c23704423d92010c389004207c40f6802f0a0a56ba0f9c1ef03e648f2530c3310c225352523c81d134d28fe1d083a3124d27de157944a926b13442f3492b8b3e24f426b86a3286d05960b2931b222d1dfe2db85c10b7e3412348c35106450f8634883e10efa159c2b9929306aa1a121f0c35106ba4a4c2b5868486cb26cc97142dd8e7a34d2149c6c50efd06c638b8cd0809f0b74af48d6f07623914128838706ca52f444b83cb009e0bc436981b127460a4a16ecd6f07623914128838724de36b41f082dd248a07f4028895b112d0b761d883870796013c1f0827305ee09446d6863709121b3c16e81d30409122614e892b052d0f866b78815076209441c38dad24de400c13b863b1ae612241f081fb0c760ec489789350cfa196c5d7448999ae148c49a43e187620e1c128827703f635bc92b8d7318362054a0980f707c207840ec8191012e49bc72280ff01ca400c31d86871b5a0f2c78a878b12b638f436e898d126a119433583dd0a9612244fb8a3f148e27c64f984c513e1291e5238a8c947f29042628a3e948f3a5454249f793ee2a2452394b714d912265439585171e176443b8879108229845c0848916f129869258d55038e0e9464943e19ade0ec41c3825104ee07ec40a8d732826495c60d80f705be400c31d804f079635fc29186dd08da567c3c686a707fa0f8428f949b14c135fe1d8838720060f2c36789349ae70e1c1d8900307961b3c16ed34300f224d2027c2511ade0e1c1d8804f1bf257a41b7404f9ade0ec47228251070e0f2c02788970da60ec41288d73248a0e1c6b782dd06de06c46c1804f1c8a225c1e586d71afd360e03d8081052d35fe1288d73248a0e1c1d88d6f05ba0dbc0d8856f1afe160425093a303fa013c236814f07fd35fe1d882511ae649141c38d6f05ba0dbc0d681b903ba4ff21f0c45d2bca0f846bdc4951eed35de6bb8d7b048609047a84d7b9aee44041228f4a9aef08d4a604d73876235bc1288387009e391444b86cf079535c614e946501fd35be1c3836700020bc417987590eaa065c0a7871b2b364a8a6b5c0250036036a147c28f038935a615b94489acb053c9294d61856e0cec17a4d598e9e16444284d5586b60d8c0b5469784b21a5a6a8c631253135362d88c769a931cf439b861a9a8b490c4d34d418b1a24da699c6af1a651e962da85870f4a288a50dc25125520a5c9368a1b04ed00ae01586ba8ab30ddc2ac89a69a7b492c2ee4d358b921dda698c7d924a2403c92d875e9a1f57b49804d0b812602340184ce1936e555c2524cdf8cc64a4c33e870a99b301ec20f4cd78cfa199430d42b5824e0bfc15a87cf02d131de2c385d6852b403c14a88308e470d9c3aa835900020bc439141438b860a02011c023028530fe0118d9c983b008c97c4c1b80463a32601c0231bb12f96011953097c3008c6b840ff804603fa5edc0231d852ebe0118dc8975b008c6dc4ba1804637ca4d9c0231ad526660119444912f008c44b41b1804606c2495c02312552636011944292b7008c5f2418180460602496c023255523060119484916f008ca4648b180465262456c023290502fe01180be9107008c458487d80464cb23e2c02326491e4e01192fe8e17008c97a461b8046186a018c023006119561c387c48aff4aec305847c896715fc81d84b323f915fe25884b72059004e009870a8aeb01d47a645218096082211cc58b0b6a22b2078c04d07f5011607880450002090c11c8e268a0f4fac193821685470cc4a69405b8aea1d5c2bd93e100b5066e3ac856d0eaa15ec38e871f0c7a146a09cc71f269a146a090ce53027103c60788045000204846a282351a79048600082370482389a078c19b008a00043ac835906c21d541b38191032e0bc40788047022e22ec1918cdf024253343c941218af615d42a4800106ce)) (q (ReplayFast.packedGroup 6 0x14dc29a8733115e1f2445385090b2626ea284c34b10c216342fd83cd002e00241e985ed02761c2428447d58f063c12183c30710c216d41a5858d07a60f44a4588790bb21f9446781d31246515c40084b71359004e167887500250c1e7398919060e245446c430790c20f4c1e8834b2916233cae3858d0ea2068c2da912506ee37fc18387d510a1245648d83d307a221841a5948b074620741bb83c5066a245248cc8610b6a0d2c2c683d307a2522c43c85d90fca233c48c9457100212dc4b7491b90c20d2c1e983d129161f9448d815b0bba248a48dc3d307a221841a5948b119e16d41d187731cce1f8491f812d103a0ddc1e2832f2b8e1c9c194819f012a246c9b9854b1239246e43085b5069616341e983d1291621e42ec87e5098e12dc400891a923b0d2c430858d07a60f443a881a30b6a449448e8dff135139ce0e888f89ce31bfcafc4e6d8b4a1e4c3b24e69898a26b2733c34b10c216340d183d307a21d442da85649c670d2c0d183d307a238ca732c38b0f061da2730c37702c216ec1474e5d8eae1df42bb8351121a160c72cc67f25250f8635e83e0839b172c0c081cc8f67095412993e6810f1ecc0434e558c6e1c82069c0c501a600c2728c58911a2206441b40ff8f8215d403d80a901fe041216bc3790b160b5c6c74307802e003c1e983d1034a0e8442a8e05103605a418383c49c4327042a889ba9bff0f4c1e881a527f237fa3d9c7b3256137fe1d68e2090a30f4c1e881a510a237fa4e2c6c105b9218643089c49c9b1d041494e4987a60f440d285b72249242e1df92ee8697242c0eb88f8868b0f4c1e885d7069621dc1a3834510a90d2e1e983d104ea0d2c1a691249c8f11848fc4e43878a25da71fd457096e200271dc4770c3538ce807859924b135be92887d9201e35bc4114e2baba6107a713c5c326e1388e496803107ee146a710ce051c3f14bc4a64e1d883a107c300801b07f9386e1fe89209c2f19a417d4e138c0611f2466c2b706762f42045c3eb119a1bfc6e296050d0e022c9824e0b8dfe1d843438dc49c13176c3c94e05834a0f4c1e885650fda0712701c379127124d62ce89349bff0e842fd85f5119e1f9440e894d038a4e9c49c4dfb8e82152a6fcc095033d21860ef88f88a6f0f4c1e781610a6e21843f68d2a8aeb172ca0a45058cd215d2079c0f30a090b6613682d89bef1c4430d4df581fe07320aacd7502aa0e3c3f3826d05e137ce53884c514f537c61288353057a09e49368051006137b66f691e5085e48126f6c447087647224a7d24b1196253a6f4c251298d379e1e883d310a13796339846e919b168c6f58823025a231c85288cc9bbf57149564ddd98be34443828d209bb317646ebc5b50b6e2e5a6eac6a72511374e297852b2161374611193ce9b9f373c7b6822521fd373e111822f1e9d3736876823b2299372e02a89b89b930ef493d4dc7a16242e429590b292b318dc33f861a804300844ac497d804225f2477c02111dd0d9601083649a1700846854cd78042335a6a4c0211a91337e0108cde94d700845354a4580422912001c0210005370e01094ee804700840114c1d8042307237cc0210df12f960108be497c300845f040ff804203fa4d9c021136526660108998921b0084486498d804226324adc02112b506060108180925b008449648c18042230245bc021116d22c601088b0915b008445640bf804202fa438c02110e11e4e01087928e170084385461b8042186a018c021006136fe02c8a1a928f251c2bc948e9b5708dc7b34a8984563d5a010ca89004125d611482351e91008601082a912e9365e8788d9722de08947d14d97847e089c7b1480987221c82092c125101115de1af85770ef935fe8709153221208947ba48df91be3bac87b82332281359e2cd84db0bcd357e29195d09a7f50aca3087768cfb1ba433e86ea983707ec60d431d80e6012c31f87bc86330c7418c836e99a3048c03187908603018c04d830098470af4a2f4ba18b2a11c42b24a77834e1724276849d166d29861cb95c2947f18c4317876494370b9c89f49cb82460c1c0b4497d835602fcaf4497984f625a63ed84a492c30ed43ac92a90eb6094414b87c50d4221ba4acc3b504a20a5c1088755072a256405f81ab29d125661ca8755076a0944af492dd143524a62e48928861f0dcc18749478b463342391c7590e4524ae3c4892a926306a4784449588721252497c43d2c5924a60bf950c8f5f00043d74927800244ba27dc59b09f50f863c083e0924b0e24a644293877a0a4a490c59b14ed00ee1c8803a922f18c49a748f786ba23da489c001255d148631a8520921f1a6c6b3490d8eaa3ad2187c331061d24261c794b2920f052cad94903aae636aa480c35b2b792256317889491ff18bc79542d980020b6247ec39526c123de1b58ba091df17246a4877a91cf0afc37e48dda63209ea41ec7810ed50a1e1288d3e84eb20f42eb41f3857a05c49a541f1872a1abca0540cd819e3af2010c8dd004203320f6c28920860a1c8bc40cd819a07b44ba41ef8eaa546a0f6c2a712b103ee1978d5e819b23740f988ef11ce03ec48b81ef03e207b406688f704ed03360f681f1019a241c47e8687015e09d473c8c2312f123f607d891703de56bc47bc3511e2235fc4be48ef91ba00860ee81d9004107ce0f988dc91af0ef41b748d5821e) (q (ReplayFast.packedGroup 6 0x28d44fc8a2512a2288a654c58b0b0e2a025bec1cf050e041a014c7430e7600a2530c9b9140f1f6c23549cda496232c0e3877113f9272615b8743187d271e03d854a9167100491a86330c7222ca4e1c001227527061dd8df4937f1f6c89f851893771d542e584ed2a4615d438685830cd21d1c3c993e508f6593a4d8c57f0b05221e6f68886935b524c48749a987ea1fca4d2c87d27a91bf627986fc9347069c3aa88151343232c92585b51b0e148c207499f82fe0872151c3730545266e5a88a0716ad259e0be8966932b06fc48ec0c3123926461c981a704a20ed43c886a51b72298431f87208ddf1a9493644139196253492585dd1b1e548470186ef0c4a52b4209497b995232845118c4492ef11f4309860b0e8d25c63528a6092df094413b496b80ea152a42ec2510b920ef436282930e6e1cf442e496782e600c24b2c41708cd246648c874692bf36ac87b495d875e549a4a9c95b04260a6a49fc9b30f8524ee10892709267249c14d4923a4d236e41ca86a324da01442fe913e923b0344018491b8246245248cc65d08d524560b488f9a6b6006234cc6ab0d32186a475c379299e24e2270c4e10dc9236689686fb28ed22bea6789a6914f0df40da48619ad64cba245c3df0915217e0578e6a90bb2634a7043ef87de1292429c78728d11e7e2db879e8e271c4c2ff48518d8a0ef4128944120051f562c585d9251a21b23d1c7d9248d1e7e2d98b7c89a313446e247978b7a51b23c8c75925b900260048cd086030024180429580120a5200cc00900311e0e00487a28e9700243c844138012104a2ffc0090bfd1cce0048e348e2700243cf470980121e5a2fec3bb03521a9c1c68251184e400c6d6886f01aa256c7228d708bf711943348d8c8bf317948f045f58d4e38522e8c251077606a43ab85cd05261b142e8836f24f61bec896874a8bdb035c75e45378982022a29ace0b0ebd142693a8878897f26346f8448d8b6a1314238930101de1ae425f43d381220bca1e8c4c50d7257021e7d28d106d0c261d68751034a492c465830910210d2e12883b5102a3c446d6886f042626321a2c38b060d0d0e2cc87d7117a21d43f843078f160cfca64404f867e013a043c597075a36ec49d95b0802f1e043da40099ce60022009c39d1b45003e3eb8877117a20c477e85d88013248c1a588610b1a00240438e488013005c43085b7069616340d183d307a2004c007874f070a15944298de70fda1f844638879036a208c3b085d9015e3bf444d8687001213044cd89711cd61e1c4d294692602254a009c013010f1d3c007c00f138d004e007834b03460f441e988610b1a16dc42988c7010e004c37f8823138d021e1a581a310c216dc2c683d107a615943f0800f025a38ccaf5814f12bd004e1a588610b1a16dc1e883d3034615943f68017001e147c009834306ee0df41c28e0512f6257c0ad848d12ce34ac4e1833f09da17249b8819f0a0a151a009c51f0696068c1e883d310c216342db8853118e003c00986870fe2021c4d083eb1132265427685551385021e1a581a307a20f4c430858d0b6e214c46386870fe2379c43c800f010d004e1a588610b1a16dc1e883d3034615943f081b5015e57346f388790bb2130442988c709ee003c96d80130fe22684043c8371361004e1a588610b1a16dc1e883d3034615943f081b51bce21e42ec800f090a2684004896b03ba23aa004c34b03460f441e988610b1a16dc42988c71046379c43c85d90aca1f840da848503661eac2fe85fb001217d42f685f90742004c1e24017801e21842db8307069616340d183d307a227343a783851c6615944298de7025a1f844638879036a208c3b085d9015e3bf437f889b0d0e13044d18ee7137d003e00b800f09da169404383450b920d1ca4b83cd0ed21c341e78d3505ba39721e7ccdf19ae15121e6c5c906a20d5c3be949311dd0d1e2e484ed0b4a1d543b292930e260d441ab88ef29221df2007c00f010f1e041a2400f90c20d2c2c6800f1e0a3922007c8610b6e0d2c2c681a3010e0f441e985650fc21eac3f680170a4a23e41e7897706ee0e841e285dd2b6248fc197815b015e04b40cf8095001e205c12f8509068d003e2fd800f079914261ca82490d4a09f21e7c1dd11f10f3616282b4869b18f41fc434790c224fc2ab8932810f0f3c76d83cd1d7e218400780090bea17b447c89bb0aae021c4c84345860e2722043c09508a635b40438f18802f005c4308e2110c216dc183834b0b1a068c1e983d113920d1c1a2812d029e06cc4ae87d70fb2215440e834d0a1236844bb45098b4a0f343c18e650a2e3afa1a3c307139216941a5837706fa25dc4ae87171cc90d164308017138215544c885b7069616340d183d307a20d1405781b50fae1f649258855103a34ac1a6834712c90d164308017138215544c885b70a1221fc1a2450990c2005c4e08555132216dc1a5858d03460f4c1e887ed0f5634ac4b2834510ee21541a68347838a056c1a38df911f10d1e197833d1c850d161a588610b1a176426094d91cd2267a00bc9c10a1213dc1a588610b1a39241a385b70bae21e43ec81b310ee217c18385fb002e00241e985f5079e14dc29a8733115e1f2409d89c90faa25dc19b83448a130d2c430858d1c920d1c2db85d710f21f640d9885d10ee217c3ae83070bf60f4c2fa83cf1382) (ReplayFast.packedGroup 6 0x13b49ac81790aea19a4255838d1216052439b94ed00f64d0443e80ff03fa035c30d40038352172c4d684ed029e05e49ac92a71132000c2ba4a7187460e745ad49f3983609da4edc5cb077e1e043bd80e3261a1af46a449bb8b52307247ecb050aae2c6a05dc90f1a91024652a80d10b9e078c4f980d1012223f42d28395035226ea048cc4f146a29e44f984ed01a257dc4ed8dab10ee21e443f88450fb21eac91f82a31b4604b407294950176100c6e0809114e137062d98471098a12f26d5c5b309da20dc0488a710d4e168ca4a8e150282031c05d84171c4502460488a6e989f03444ef48fd91fa27ce0688a3513be36ac62780d114f216cc51a89df13e657dc41b85d914de27e440183a114fe164c3eb924b11961e040e394a11519313e0688a79146a277c4f98dab0b6657dc41b8a6f100629fc2c987d71196248c3c08a2511862a324f9c9df139a29fa4ddc1790d4a248c4dd876c921b396448648fd8b4a1e0447e4091a84e0244a4a49db94aa276c53c84c714c527be4f784c713e5276e06885cf222a27e451a80d113be276c627949b0ac636ae43c87d90b2629fa4edd5f714f216cc2ec887910fe276c3d584ed054633446d1d3e514912d8e2e48e4c96972d8c5a58593153136862c5858d15f936362c6858715ed35c62c98c46989f06a435285a5072a1ed43b6878102f2248c4dd4b7d997e313c2c98afe92470e541dd89231b721bbc5be92ee98d331a468b8593165535b691b827a9a6f1acc3714cdfa99e21e2668c1790b964d6470b854698a30ffc2ed4c298b1a16245864b7d80a24cda59bca7f1503164c4ef4a6590f221fc3d588ea945728ac52989d929fa295a51cc7e52496206c47549a393462a0a4bcc0d512f128b61f9846a9433013495a49f796fa29fa4edc7d924a230a44f08a810b2628da4e6d4fd151526964ec85931455268e4f18a3929fa2a3a4d0c9db14ba28b4a7e8a6493370d4484e4995835650224b8c33113ed0f961f2819e90bb2694063803081a303440e7839310ba25c24c8c2a7144125c652a891d854e2892479c5b70b6627ca46bca19260229423f1c98d0c3607f462847c1a2be0c0c8cd4705a8c2020a2f6c6bd0c3607f444a956488271d5c12888d6828b0e4c018891d028a06fa1e7cf6b0456452a16cc6df1edd0a7e2db87e2845f152c6bc93ad0f8107363419512830309f413d825303fa07ec30d818110fa0734279829e82a7312c6648705197505261df86950d42352447786cf1af1035e35e868481a32a3406b80d114aa08bc4b8870d02a60e8c2da814905b2183c061896714de0f3cae387730e4e1acca3a854b082a1e4c34c8d2c879f16d47288a78845f034406b95a314aa25c41e7949b045e073c4fc8a6f082626441cdc39b14f1104e52485b514f228d42098836845f16b43878147045e006c0be8e9d082e02340cf85ed06761d1a1e7c0d72b46295406881cf079e23cc5248991144a568c49b88771196230c53c48f3926e0bf44cd8a3508270dcc0ba43cf839e295406b95a3084624dc43b80d10b5a08bc0be81470e4e29541e7841306760ca4039819e8827295406889eb1482268c5008a16879f0bf453c89f913420e6e5008a2482eb0e8c43b817510fd06e65138a0114f5034606b80d1073606e216cc2d9166d06e606880d72afe1494a4d81cf2bb206e42eb887710f221fc92592510f5627e454694b100c6232ca2b8a5508262a2a068c0d107260f3c2d38153166e0524727863d037e030c4b388f3269a1bdc74e945f123923ce0a983930b4e05240df80c312ce393c255822f0e22342c20b8e9d010623cc0cf43cf81ae55fc0e795d9151a26545458a6f14f20f3c614499581ae073c4fc957f139a105c11785690ace260c43b8994939b035c0e789cd0e4e3a749a9822e939b27e4abf894d11a220644cacdd9123329bc2628a78845f0e4c0a384ab1329070e2b48e3081a30e4c068807b0386169c0e781492a5d070e07280d72afe070c07280d72afe27340e789f9123208bc4004c29946a288c53f4b7d95161c1451a49cd81a2105403d80e501ae55fc1c98147095624740e781bf020e15a42b389f9123229b440089830e4e1fac45e854911a2064ca2b86b3139a1bfc5458d8f14a9273648082f492a31a1430d491994b229cc53e86ad898a5522068c0e501ae55fc06881c307372cdc0a982d9a85a393a0e1d49b039e06e6aec85d710ee492c4fc947310022962068c0e5072603440dc8b370b4e05240a98e4f037e4d3406189670a9506e60e795d913f206e4393854b02b6070c117ca7f0fca49445458a23146906e65368a8c81a303942e7878f01ae0e4c11780c301a206e425589671a1600c42a581cf033e01e419d82d9166e393c6df94f10cba237a16cd5d90e4e03441c981a72b4650442f687470c0a0aec20082f908ce0b64260839b0bb2273443b45ed8c021974200846a845f35d40a381bf0ad2159c2a3854502fe06440c994112a7a0bdc15d9235123104f61b18c2881af035c9348dc1263217b206bcb7d1b82035c69b879d028a065c09e89a512a2020420b85cf0f1e526c7d091af045e45b234dc6ad0d36186a4a8cdc1039e062c2a587270f3a32a4aec89512936175c43b88cb151a25344fc49a5934a00c24a8cdc1032e051472f80d7072625441288a6104ed25460e78e5f14aa1e7453f8a8b151a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7fc46e4d7d90de0e246be83ca9af30ecc4774d45a4e6198c9bd4d37a5261d9c2d294808583094499e82c10a9215f41b74d298422063c01c836e98a3259c0cf4c4f8426248a3fdcdc116f112fe34388a0831f0afc10984be829b13b4a4a814d0282063c3fd885c984705fc6fd48e9aa7a23a260dc3a5053d17c627685f0981318bca6d4b5b882a19742a54a738ace4df246ec363025621f2357c6af11ba49a2533c5c91d9d276e32e93be939313cc24d49338c0a49e2493c6d91fe6152c32e86770c0a18d43a3827904f6011c1b188bb06451ee63dc956904f5248e3a18328923313cc3a3490f8cd253c2485c07100ea5052473c58b0b1a2c9a193c36304aa0c9c45ac73b0c351a6e279869a9167105c0414891a6e64fbc194487b8ad2159c0e193ef0a8d060e0c18c228d371cec47341398272147206dc5af01b64cd445a46938b9221ec95095328caf180c10443cfa9ce09f2114c3cf048208a22f6c7590d3621ba170c2e11b9e37322e5c04d2bb5115e0528457047a088c8b04457a33a089c8a54451a28a15121efc2510712507c94443bf8fca492c3ec925110ee5862144c3ab05110ede374867d0d950a26144879485cb58447d0422984523d72170cdcf1ebd0b6e13e863b04ed09fe8b2822b1f2d08be1f08d490c361b0469a421f86fe0df457e41cd889e110c7bc4181870a06020e5c0ef053d06c636e947b1319000e0018a548303233cb0d88d082f316940d841678b9251a20a4c251071a400c13c8e370dc635ac0fd893281ff0a6c49386e481a315a469440bb854e28a2048c14f2929008e4fc839b1519000e06885cf03c6000c0488251071a05e425585cb138207eca8580228007008c35380bb0b9e0344048800303c605e42e582ab01fe060426981cb0a8e15a42bc857b09e612840a483ed02cd072e255838d0cd2185420b81cd039653b4171887d2b6d060639395f72936299a0b3c3b71391041619a946c81ff008c05d85cf01a2024400181e302f207042929359038651d42a584f301fe526c9b9810522da48cc86d80690cae0c2c0b387d30ffa0a9c1074105820a1e3a07fc179038651d435384d31d3a129c07f81cc820b49a438a86a70302106c0e694ed020a0ffc063928a839b12ac1c692ef10ba0d7492e41818d4e186c95d890f00361b5c62841498e4e0efc09ec335149102ee2e780d10122008c00181e31216233410f8187029204f405d81811a91061e12a86928303134c1c681fd07da19d49a08d9108dd02ee09e873d0e6e05241c6949b0176038c35e8d4903fa4d046c885ec817733442bc8569027a526c0a4838d017607f49a08d9103fa060436f9564830312843199564827b05240bc822f038651d474e84d3094e03fe06381048047173c06881e302f2024425585cb027a13b40a793710a8e19a407f83bb13824bbc00e801b05f6342c011819f0a3e4f0416d893081ff173c06881e302f2172c09e84ed0a8e4dc4048814f071a03fcada878f0c2a0604228833b030d06060bc85cb26e213b42a3866919a24fbc9f292ef033e53c41ad82e505f103fe06885cf03c603fc048413d8b9e03440f18179012212ac2e582ab071a04f41288c270776270449192ef1b5a052c71b895b0e36052493d8d610a464f742a5413d81a2173c0f195f7012204f42608181039a0b843939553151a078c3ab814904fd0b86260817911c24d642a584f308ae10544c695f7151a34dcae041cd81a2173c0488181027a13040f181792bee4d1436e86d7039a1c9c13f82e0877f277c5468d452b8d09fe15581e3071a242c1df87370e7a53b471b933b06c607f461f41cd9af2070ca3a854b0f1e572420a8d2d11590606448813d8b9e03440f181792bee024409e8181039a09fc393891905c3554c546427f8a961854170832904fd0b8619d827f9232433c8b2921f061629220e6c5cf055603440f18091071a1d5c48589db01c62384a7688b30b5e1af40e68d49106619d42324181827a526cac69218827b173c06881e302f2172c1558091268a0f7c09e878f0d4a060413f82e116b51f8e53984c514f90b860bc870f0e2a0b84049808d08024faca3d81870e8d0b86387838d033e1f8c1708747115a0edc72d4b5b8e4e05e425585cb2bee0e3472595c90ad215ac2a384170c2a105443e8031030e1d1c6d681cb015a02bc4ef8a8d2b624f2cae3427f89560cbc0cc819d06761f8ca78827e94cf108c54647e38cd21974236427f98121a94afb838d2b9215a42a38417082a1d1c15d82f903f621f413e80af1ed2277a0c0c6a52bee070ca3a854b2b92105445682550d0a1acc48c95c1151904f60f184ab05560e3448583bf029253b499b88b328f6060439b827f027a180c33a94e30fc504f639b8775071a352461f8255027a09dc342954f0152306a13fc19d04fe11bc44a8c3e830305241df85cb071a35e435e818087bf173c06881e32bee0244a4d8b5b0f1e313c393842314ce2a0c53984c907be472c481c3f90c7a240a627c6a50b9e03440f1949b02f202440e1854b2b92313c6d1819f00ea4c8496486e49b470e340a582ef2675313e2a59373033a0b9cac84b5ba9360344485814929da0fec99b89ad932629ba05dc775017526a638c89a88c2713b42a2807f26e1000e2d184ed0006078a228c669071a1d1ca78861305760be428f86cb03f6481c22886e881ff) (ReplayFast.packedGroup 6 0x1694a4b834694bf138c42a4a298d9e3072503c0bf0bd927d61bb817493e30ed4993486189ba1b0c43049ef81ee03e401849e99d0a003a4e1c78102cd26a654f8b8306262cd205bc0b715fd0086010810f0bd9003e1c28589001d214e2e48852934313242628b0292f313242628cdc8d731ae4263879492d716cc42386ee924f16cc2da8b8492234dccad249078d423662479c27b02361baa100c71902ae0802440c11522d5218633986e8900f201c00c485d9a76274a144cc3b05122e5a41bc8770fc716cc37743d18b120f423e5c3a51cc11cd63a78ba08e271d5c53b46ef8b1220da349c04327890f261e48d76845f1e0411742eb85d6270a345c4551c8d1a262a88d4c82ab0d8c0aa421f86e6087a32ac3a114e117b61ca86ee8ba7000c54241c980ee072225fc37711010a3e1d0828e881f16d42074497870a5872234c38d14d5106eada8ad487bf0e54352876c87970e7c1d08b46878f0e7c1d183a116910e9e2c583a687371e041f0839a874f0de413a439b87220b0445685690ece1a744608d491bc50dbe2c6837704e90b961728c9f098e325a172c4c9098a326216dc981177d0b061c888ad0ed10a269808d08816f26045e540b390621fc405b80b30d121a2c38942878f96006212dc5b30b6e2d820e5c3a90395053619787a281bb2b0c1518ac081b70e4438a876681ab293c2628a5080cb11ec12d4027aad6087c6264023979206d2001c0030712008c03281d3009e07644ae80d50bda009a06ac3b104a22184a09801b1ad60f7a032c00300460ec4128838903a605346ea86a7018e21bc13c94410da6035419e80db00ca4cbc9d18f6e81b7094469440d583a6375412883b128821b5c06a80c712ce0e24353827910de013c06d92df04121f6c3028a730581036e36986d70d86375406a80c712ce0e2412886a704f221bc143804f0f160ec40328f1d04121f6c06d85230c0a29cc1b78469267a4dc406e89a0829b000c3c5957f00461e1c0e995d9076209440ec8a8d029a176443b816b13f105366f989f129ba277a06dd25f282501864f489f4809300d425f95e88047000c1c480230e6a074c0ec810711e6053419f814f1e2a01244ae83cb0caa0d6c52f8eef1bea0644030809101b637cc4f8822912960b9206dd5f70bb20a2443c8a270f46274a030c4972ad24b3c03040498006008c39a8389029a0cfc78a814f03a6076416d80490122036c6f989f10fc608a43d182e58fca37ea114c9d31402277206dc003004605340a782db00923bbc0e98389067e3c5447981d92bee13b42ec822910ee492c06d83a711c61c9c0c881c30a96115428d42db867e0ebc0bf82e3056e281c0cf40498006074c01181d92bee0e240a6833f1e2a2a340a784ab020e13b41d38eef00921a9c44c89a9120e4e2442e82f1078e05f420d9569124e152c3938d4511c613042e94049ab1a000c0a68eef03b257dc1c4833f1e2a2a341d3822911c601240c880970e4e25aa0a6c00305ca074c083802303b257dc4f782db151a29f4260839b0d4e509c1f5897914e6053489f935685b7000c1c4895d03a6041c01184ed0b920ecc4888f151b461a4c6bc8199032622cc350867507e20b6c28f94c511bd27be172800300460764afb81d309da0e244f785c912223c543608d7903261a84a0a92bb145213043758c090c6218cc3f98d6a945323ccafb8a2885cb000c0e988f300460764afb83890f0e27bc6f883af067a05fc17285d9098229843539495284e0fac0cb94c728f611bc33a832694c3000c0e988f303b257dc3c38a8d05ca17646f8817f067a27bc1c489f11bfe18542a5873b0e864fac4c6801b011a298499d4dff86521c9c0ff8a6c9be3000c01181d303b21e1c54695f713de29f4260839b0d4e509c1f58e1912f229cca3d847912ce53c49b8439b873627c26e6ca0114f129f64798a2985ca17624f7ca8d14f2289435c8a01075627bc3ca89fd053e28a44fe80ef14f936ae43c87a3a4a21e8a114c2d90451297e54789e31c5e036a1d3c3a71b55281e039850685cb21dc9258dfb13f1036e6e68a288047000c0e980db00450126025804914be425a06dc0030b921e1c4888d791b4637c406d87bb0c7e18c446f41ff944a03bc53c40db80061e1c1c48f151be20ecc0e981070326066419f81d91b4617244888d790ef61d5c35080030712173c172949b0cea22cc37588df140e134c0ff853901b60b6a6fdca25260229e26facdf522a608ac7ba4df5848258326f8c5c9260634fa6f6d5e70149379e02684009b9f420c1189060940f281c46f4dcd94fa4c044fe47a3a8361e8a6d5c3ab142d27a64f48593139d2556967895504f10916122822b22e924961228237228117b62f6807b2a5608141ef45ed924a064c1c4895d009e0ec4128854b00b64b7c6d54027924a0ec412883892686019433392e50bda013c4ae94130a46152c0138dabaa4a4b341b74861aa56218402783de9af31af46bc47b98d7a186a24bcda30d4e0e244ae849703221bac3738ff30f71368e1c4819d1e29200e2d183f50a351ee66a2854a892f1a9c3dc838912ba200c0ce8191032e0f2c78a93570a960d6c1ae8d4504fa1b8c24b852100c254f210cc21928561984371441b9ede020c20d8676987b0b3c2818c3c923306440cb945f10b9121e48c854a87d3121c1f44d91917e3e9a16dc2db04f6)) (q (ReplayFast.packedGroup 6 0x67c096923f0fae1f6492588cb10f2071ca2b8c2d096e376273ac1d7159a0ddc61785871876255c1e381751bb21edc40d833526251ede2db924b119652b42ee81c728ae3da42ac815d096e1eda565c91d15962d1c73a8c38850f00f41434e75982630c473a85890b0e30947178c2e9ceb0e842db81a528e651c40318161180e036c01d8c3b185e1d44476942509ca1cb489280a10cf612e40154acb923a2d1c61c85b70a4a05e41608957182630bc61d83a10b0e23b42eb947328e221e403187d9144a075c566836f247e56c409189cb026a026c47c49158b1a161c56540b18702577c05881b3007a2452739c0650c3539b619d817f0e860ca4336854a8f6f00f4180426f8e961eda136c26f04da1292734c60d29a1399e20291ec9ccb55041f98e5c9cc321e43444e5f8f0221a20abc15727d924760e8891c9cbb330c2aa8c9a95e72bd42638af2923b24740e98a549cb7022c66447c18f82432a72cc551163539463988a489c9b134c045491d83a2247256ccad90aaa2b4a725c0cf0d4e569c0664e2f872238ba45bc8b71871392626395d49c8f0a9455a4e43854a2af271ec6eb04aa196c3654b198b6a16cc58c4e3589aa022a1f7ca4507dd38ce12993d49c630e341e185cf0d4e1364a0682551c621b2c32d878f0dd538c63c7961e9c5f1c5c9fa4e2397de155c5e94e15854a28424b4c4d9019e1a9c4b480cc9b7716643a78343022653d47b44d818b46388a392c4d90e4934eea2893df0dc508ce1198ffc861b05c4a7b420d855e083469581610619315e62b8f55227a08cc8794adb839a2b6a63ec3531f69007e00f801b0311315e62b8227047e3d9262bd173044a3e92123c24718ae08ec11e8fa298af3dc411f91b0848f440c89c82471ea5073662b81cd192d315e21e844908963df2575cf912aea10dc7c24adbabc63e3a523c05707f925967cd9221046645a2477c1992a2236ca405cddd237515be0648d8087ab141c19142d59c2a0e5435282d524d20334a0684d904aa38b41ea95b5115a48dc3398e3d0cca025423643d59c2a0b5406686a509b238b402c913f24d10b560ee8cc503a22e4470a82d5101617b40578db92b6a48d41ea84ab140e1ed42b78cf31a223404673848b27e234ea3dac08909ba25921eac7b50b82385416a880b03ae074455185ed015e56d43a8856f19e634446808d1909ca0f5469d432786ba0cec0bf84ab05c60c9c10a887c85ab385440585ed015e0084a6581d115b6169466281d715462e443da83a303ae2bac47787b507463854352875106e60abc16a8a470add2bae5758dbb18f92b6e70a880b03a20084a6585ed015e36e40fa8cc51722075c3da8e2f11df2b6c4778c569c5f0dcc2b78d1119160abca87480b9016331264cc5a519311d3613d827d0c7e0d743a647b58f6a077466247b59a4638543c087b50ace51a44054e218e1a19ac14d4e159c2a2fd270cc095011e4ad23bcc6a30f020f8441e8e6d06a21b043bc865d0dc123862d288e097972f2c95d4e1781ee521a348c3530d210af615e8141284538560ee82a91989375673584a510e21dea470c6a309b22f6a1cdc78107c223841cd4bdb948a2f6a6e2c4d51b89310626a83eb28fd2f6e25284a707ee11e40184915826224524e2c3c3137754a462f46a98d5226ea405c2a718650b56405834f04920b52244c35b06c60aec24448ef810e3102386c3e10f8651a42b3870a8d3b0aa455c456f83ae2c8a1a3c1d1172108be1f08781068e08bc4778d490e1a56021cdc3e10f0239b43c9869d1baa2302160c781138a0e6a06dc3e10f020b049aa873f01b507f61ca825104f249b41de87571c8a07f444b86c90d8e2f6c2b78c1c9c1703dc0184e05866a2d526ffc08900610b561ca82d4827f04fc0a580309be3056c893434789da0d1a6f1c089033d0f4e0fe83d3280137564d9937e850f0a1c09d479b83d207ac40840198f360062245c58f08e2130c2454da38b3614726ccd5091c050d2e1c6834a9a630e146984941936625026bec1f71f893136626841c9af755cc97386ea91f726043eb83a311f625fa6bcc8c12525139e42984e69aef09441d883890f161c1c35287bb0ade35f4a634d4d866e24e249fc781127d038e3c080e29a8b0cc43e54d3b8b2e56c2694c5e5233933762a3854b09e64cf4a0c4c99872a1db4a5794c6992f473490784451f21313666c8bca9807573c22e8d7a979719945d0d37305350a560918294970b0cbc7014413834e0e4c2094b8382b6389a479c58b2a410b063c083e10582238630088e081b71ce44d988c101b523863608364913f2b1c1528ab28e43095c01840e381c61b0435e88e10d4a1eec44f8e6d0dea23cc39042db85b62bd25a4c3891e2924fe1f086c528d224fc2b3869d147e1b8a57fd38d2af50b5613c82d50ed92b56028889691e718fc31888f290a315dc42849318ace0a4a46ccd2b176d227e3c087bb07c223840718663115915de3ab83bd1c8a09441c68645285203dc4be80bf0c32300a0e5c4c50395139e128838907661d5c36287871b9215dc3bc88d90825102612b89f0880f0e34128889f126102ce204840709ce02ca561c6ff1b1d2b061b1835505e929f6502898113b121b643689e094ef565c6394a73898a2b22538c9b904f5230e6098ccb118632ca535c94916ad29861a183791cae0c2413087f0868f) (q (ReplayFast.packedGroup 6 0x50f473b82f49cf7566c33b4409835a102273bd551003620ba0b6cdbd053a1804aa8952b02d928a6a2086c30d7e28a25d6c039175922ae1c788aa92631b141de838f1cee39ec48494010fce06fc94c89309cf70d8c48094411aea554273bc6c5077a358417b8ac10c8a36f4a9592389ceb074473a4ce38aaa154467144e18d62138252ec55514b9345e2b3851c94bb154452e4c87990e252468b4e7583a6390e50882a914a938f62aa8a629c63024c0cf4dff9956252463540b7816e32aa6fcc949149137de2e78a7494fb29f452747698ed21b743b64df1855228426edc6c50b46172497487370e7a22c469c8d490e320fd494e4caf95da2ca45b18b2086e30dc4ab58375107a2afa5a9c5b30f3e2d8c5a94bb795c62d945db40c184ae03dc23c80c101591e7e2d8879e8f63148c3d84c038cd6152a354c3bd0eea1cdc65744958c02180c35442f3856e27c400082f288bb168c3f99605094213bc45843e3ab9e300c22e849507c51fe695987f89ae710d48fc4d439f3e3d142998f86996b15a4a174caf91ee36f2492c9251a85091612292b899530d8c1aa8b11ab36376a065c11d022e50d4065811d16211c86390941297ab432c29991ec977f0e1c36993f705360d8c12c86612b36186a5b2c3810b1a06ca100d4b5040237da599c21320092c7e41895df1425121e24385468e2b13641c886a327ea1c54387895b0d2e0a6c372866111591866128838d0c312c4602684a295e713b4a544aa99a2e3a546434a158d8219da2fac0cf0be921b64c0886c929f21e43ec89811675024604881dd07ae253c048881f1b9a2a324a7c091123a09b2459c557170d226e0478dfe84db07744fc4091923a0f5c048826d054e2d946518589039632ba423caa907a22a7a2d5c5ab19691e8e5838a0116211c4e2db85d710ee253c50a426d84da0a9c1eb4705854a2f62160ccf9140233b2136c091058205e4aaa826d194e0f5c0e58cb28b572bd41898bbe85df0e142db94c328e2175c4238294858302441eb826d0b6e0bbc1608cbb15f6061c1dfd30119650b066648ca70582332c2468cb285df075c52a426d923a0f5c048826d077e0e7c17785ab11e62a9407d86af8fc62e0207dc38d06f221e443f80fb0f4516ae048891d16f10c061b7832f060115be1528b32877f2e54160832796f22e5c1e88b8085df075c001956084db24745b44187870a0efa048c3d7054e024466140c59a2a155c675409195e60bbc1eb85cf04da03143c781870122075c58f8a78830f0e342e984d90d4e503471e961e818b24741eb82ef15e609b42e484ab018a02441c685d30d4e503406781870ade241c43e84d91a9205f474e93711ae50246173832709da168c0a780910a3a1bfc6df80ef260255243f284c724a23b541528bd4864f0c9c9808dbe864f55ac2db87e524961f649288877054a2fec6c78abb11362fba173c58b0b1a390a069cb1d28e60a940778be8818b2334255826d071e16ac0a8871303ae051c08381bf018a034c4b382e7293612ac38242e7995207fca39426d87221a8c71793f50e2a12ac6f885d3281a033c13d856f10fa1364129826d064e1abc777923705ce259c044954f116537c61608de3963e36fe1528be8963f28041528bfc962716342c38b1f14022c4a5f5c2a528e603bc1d489af17d52bce17783d715e636ae6598a01199532b66568a01197d2bce17783d7058236ac3898da10b4613b40488cc919660ea40779301053e1f946988af292db36841d485b72986175ca3880ef10f22bd465a896d0fb22f2414a47138e2635d26d5c2c11b560e342e986a7281a033c0c3856f09b2241c6b98d4909563a7443e4dab8b6e32cc98087e524961f64928887714aa075c57d8bc91992208c44d834317811c1668584170e0a3a72177c91d05de0f5a6b9ce4b0ba50bbe17782a716c90bbe1778b6911e636fc2e94bff8b16163455342ef89560bbc5b48bff09b223cc1c686a7281a033406789071c9638b4129825525ae3a746a48e3098a31b2c32d86ea85df2da41c893f50d4652bc5ff84d911e650340668e4b04a60bbc0fd82e7012a31425ffc0032a952b2e2c6858715410ad615a881092af22f4463924b0f5207146f8900e91e70a9459d43d780262ffa180c38d1b5635ca098c58d074216dc43b887924961f642ee81c7247e56c409a81310601004e73a8acb123a2d1c60983a106f223cc73b8acd144a0aa45d2838d002630bc0a789571862155460f80951b060cbc3d18df90fca0f5a4abcacb05522e940098c2f1cee2b34512837912ae16dc2c58e7b183e36fc612800f0992492caa485d910fe1f8414a85dc9b7f13b4255814f071a1364a0680cd0d4e168c953889904a607ec5ed8dbf12ce378a73dc14f144a0de41d085b7012202546128d83001e0cbc92583d71bf1004e73b8acd071a23cc1d085b70b1615440c084971862380c19787a300261f9443c8c07038e17644668c3b185a12dca2b4e7783ae2892479c3a10b6e162c2eb83a710f21f649288d8f11e61bfc73b8acd029a21d45d24e77865e0e3c0a39439066a301a0a6c38d074216dc2c585d706de053443c429580c60a540d94acb959639d60ee8a24959724745658b47187239d46188551185e397c01d8c3b1d2a301a73acc1305820f1c0bc85b7185e30ec2c38557183e28940eb8095159a39d4603833b02fe) (ReplayFast.packedGroup 6 0x2ccc19141878d8a1e0471095f082cf059c00483451cea173c0c395472a82078c25583450b6e07a4653957b0fb221e43778cb283d313743518715018203e41f78030830f0eb42c683450b6e175ca61887901ca1f6452a87152af5059e0048167068a332a0c0c743133d059e2c685b7072220f44e182612a82175c43c87d91302329a05ec5b70b1a05d42ec83a10f6e07a418440b19c6250f2004ce7501622cec0588abb01622fbc1618283163a02c405e8167055a00241d085b70302061c09881c710f217645fe9457096e2fa2156ca11047707745e34167817a02c458e8abb058609841418bc7001228441308bc707420e1436283bd0b6e388c04a84dd1b060cbc4ab87610d0e051c37288cd0b9249fc0b3416f91b22f0a098c3850fb2494478681b280130e841c2874f0b6e06942eb947328e221e43ec925102de06cc0da82950ebe1d8409881350136189427e80091ab2223c23984710d1d02f65fd80b19cea08ec05889cf03ba02f2058c2ad01622c7473a83810fbe0bd2156c23b1cea27ec0ee82a916d508ee156823b13be0ab60588b1d0b6e175c43c92510fb20e0415c82ac803316dc2eb887910ee0694a3894c302de2044031801885eb175c179c8790fb2494415cc8750ec10ad63628ca709b234e473586e5094a0a4c31989b31a9255e2156ca8b05520a460ee8cc8816302c473a89f903ba0aa45b440b18162277c11dc1dd040f0aa457d42019cb22c820b3c5c90526059c362829083d74dcc20740c5929a52c46c38727122102c605880c5151607746648d1307420e042a885571a4e347467480951b0607ac67b80b911f6021c64841eb865e025406081eb033e05fc19a8c9083d704b409f923f082e103c3eb40c5816216dc2e781eb040e1e3c1008cbb07420d0c92588cb038e039411d80c514c2321419d94de8477137404a811f015e39e434386e725ee3452103c1dd14fd07ae18980b10b6e06040c381eb04020aa466595472a82329c4a6880109ba0254255872701ca3a74522811e83d7077411d40b1870202c41308a8b1992344c1d085510aae347467488cd012a324419a8d8281632c740588313055209843628ca114a6551c156954081630c4c1618551056a16dc24b81870e9e0e040d283a1068617741e281c700c6081c07288c70c8a1ea4124881103d60bfc05842b584c21b1452a95472a82329c156c4d9119a17240b382930e6e1cf445882918dca19d43544261870e0cfc82042078e9e0e0441187f10e02098415a414785722fca03ec07d04761d541c882911cea0ab40a3860f033a4d9c1ad8363040d0b860378204855b08ec1c88e75060e4b82148c2b706760a4211dc23b1be20ab211dca8b0476053c6f88a55067e384437f8e75142227e42db95f70706231c40c85d90982277c53c8313098e29bc131c08b14c508ee1318df100fa39d44fc949b14aa024c046823b13be37dc2558a8b14920e941d885b714fe061c0e380e50e410b7e2c5858d15790ae62a88bee84770cfc1c3823b00f9098e6f88263055b076452a4263abee37c403e8a55070e0cfc1d882d90b6e277c2eb887910fe1f641318a1316ca04b4a528363056e0ae4525426393be57dc3ec8b1f24a206943a7838512961fc415682b71422098c40b83a514910b6673a89f885730e94a6180e51e410aae73a8b3a85231b24a52423b856e52aa103cf2127460812100ce7525c106fe37f8e10831355ac147407d80fa0cfc721416d82c20a3a0aac29b10961ba20a8c523105e1984236407d80fa173c73a88ab263e078c0a385cf1cea22ac03e931f03c6183c48482bb02a226aca2682df118208ec6bf41518b9e39d4455807d263e078c307890906c60d6c2d68a2880fb05540ec83b102a2173c73a88ab0d8e532403e812d029e052c0c5818905563dbc16c86d305220a6ca0889c702d906263638e750e922a141008523037e567c0c4909b02c9080673a8f6f05b21b4c84d829105c21bfcac98e590aa237ac554416d876204fc93e825705d60f24369900680fb22aca6483b1033e01f40be84ab02da384438c871112b60804a0b872105362efc12c8af30a4628b42704201876254ac081943d040e095c4808f2f079105b61008f6f0da605b4a2c829a8557148c2a5941127ba18146f0429185320d8c65493fb0dc907262918c03105d06fe68f95931d2a29220aac5cf1cea078c0a3819f02a206fc6ba87e702aa07241ad94168477198411d8d911ee908ee11d880d221108ee11d88bf228106fe0a886c70b9e1e3c73a81e3028e067c0df817d115637d417a835b04030bd441783630d8605b20dfc5cf1cea078c0a3819f02a222ac03ec01f287a0d6c15c807c82a305442e78e75115653240df814f03161b2410e836d06d60bcc6a892a2837f0adc9cc83b51cea35849f6819f280250f44db803902fe54ac9c581bf0e22254c10041bf950a554495281bf08d62974acf41bf8dbe119c33b4151856e0ed42e78e7511561b1c15581e3028e29a448487e7280250f4391871b037e54f40a889f12a0a2e7414885850b9e1e3c37384c11bb221dc4fc94df15191b2615b9399081204fa363ce750b9e1b2442b83bd03c6051c30785ad12120d8c15d86c6831308dc6a1407d803e0624a1e954f00fa4ee2364c5cf1cea22ac82085cf1cea078c0a389308d8f510436486c717c222b4aae8c1c85eb)))) (q (q (ReplayFast.packedGroup 6 0x6fe0aa814700122474ab04155801224740a380190311051e00c82c30012004c0a3815503ae06fc2c38d8d054a2ada0dfc2c300120244292801902aa075c100814700260ea4a6180ef037e0a9457a41bf858600240488525003205540eb820100260ea4a6180ef156905561618009012214946fb81470586002400981bf0b0e05541528a5282ab05540dfc2c30012004c0a383a9298603bc50582a514a1051e0ee81d9028e57cc58441478586034e0048013012200640ec852504020ea4a6180ef13b901f61d4947102c2275a00cc2c30012247400c801302220a9411d8b68803301f4161800901221494009801901a60a940ee954081a70064161800900260ea403e858d298603bc15281dd1965006600c82c30012004c1d4858d035e02442928147298603bc11d80d31965006616180090026024429281bf003208ec15295408477077403e401984760bf40df838105860024009824b075201f42c6809129862414a3880ef01ce21e40af87d92bbe0a9405a81dd01b632dc3a888ed0e52006211dc1bf00fa0b0c0048091002608ec2a881dd054a32ea11dc1bf0586002400983a900fa163404894c328e203bc0b082a503ba31b20dfc2c30012004c03e858d012214940a3816701b607745f58bc682cf0b0c004809100260ea42c6947102c2530c0778bb880fb002448e807d13f10446004891d167501f603e858d05860024048852500260ea408882b7067628446fb890528e221e40ad87d92b960a940968a55070e23a203ec009123a27e40b380db0b1a0b0c00480910a4a004c03e8df70e2501f616180090122059c06d833b056e0ebc03e4167872206bc16180090122149448e81672b26241443b887911961f6453589fd107a27920b3c2c30012004c04881118b1a14942e78a75015b0ea4a61947101de0584520407d8a4a173c53a890510ee3a445464009815a39d403e81d7154a04440df816706ee163400480ad1cea08ec5ca8b8b06262de40bc82f3120908ee08881bf0b1a02b4004814f1cea13b45ca831316f2168c6ed94951a62249c5b98e49170106fe0b383c3015a002473a803b16762d5c1ce8e2f2a8a25fc5bc418983b22a920bcc555172a39345b94167815a39d40b34111855602b6056811100fa075c55d4111822202b615480ac822302b41bb858d07420b0c004807d03ae16dc27b8179037e2fec197958f0312206c08881f282f302b41bb83a100fa00240a78717295e38bc708851f065e38646c140ad80fa075c0ee8afb001201f40eb81dd02f200ec6d080ad0b6e08ec15c831304da002401d807d03ba2f240eb8da105e50ae60ee803b199108ee11d807c852310146e0417980fa075c0ee8afb00fa07742db80090b1a05e45e3829119920c4c1368bc70702163417942918b1a07740a785a507221c5c43494af1c5e397c3b486cf0db21d2499588c1052217642eb82e5012a11b4237851d0a46106473284f11c160a6a148c87710f2232c3ec89811bfe328a0bcc58d00fa0b0c0ee85b70012053c27b84ed02f22f245e3829106260ae4130875f0dfe22646534261917a231c92587a904c10a460bc829085eb1f640f9426d8bb2175c260826d1cb90ae61d683a518ea376c63542ada4960d0a0dfc2df2ad60e842db82c3029e13dc70886ff17f61d7c08881bf11790a564a1829484db022c653413b838e0714031812302761f1c3a5896302c225ca0dfc1f31a7904460a787d90fc22074464958f1b1e0cbc0df40ad8956053c15b833b076a4e640bf899f189e38440cf873b0e32045c047811111ee186c018829d0d0602b2130c1c503e7492c3a781a5038e1e6c14a41e98aaa2c120c0cb59173225245c640098012075c03e416f874a3a540b08da7197d05562c38a0c8163076465e400981620aac0aa80b10012051c4e180b102aa2aec0a384ab0b6e00241a2826d178e2ef4508818103e62f7c3778be882ab02c40048abb068a16dc1c8858d0bae21dc92581e90d8a1e044e180db0e1a1f0c32e866b02aa05ba0f4c5b70b1a175c43f87ab10f21f6443b924b068a0e440f48bc70bba48fc989818102b604b41978261177907a62db858d0bae21e43ec887724960d142928bc728e6177491f95b10302018c091803d013605a43e789430e1106061bb817517f902c605881811cea2a920c0ce7501622b2c00481e9030239d4ac984ab138627e40f98b79172e26042da87d910f21bbc5c041f387221a8c24a85a927ea136438a870f01f2256c52286970dca129c456865f13b5060673a82ad030207ca136c39106761d543648d610e1e0adca0093ed27320ed40bf8c4f175907ce5cb826d1a81060673a82ad07221d54351849527ea1c3c4ad8697115a06045c785d7057221e415b833b076a4e64364840927da084c3ec832503e6577c39392d7015e108c25284d913f906061c893f5092a1c3c4ad8697115a0ab4493818105730d1432a954506dd0ab61c8883d13861e7c2eb826d90f21f644c08b7883d30d145b4416784da2da2058c167055a0dd415c820111fa00241c8875503d22bb415b833b0d9205fc05841e9801208044e18b29055a16dc0ba89df040212ac47e81e9161a1bbc58a42b982ce2c6c0b382ad07420dd42db80090722161c63b947304ea21dc072832f030e2ca40ba94df15d90ab6004834515f5059e154816684c30adc1da8d61043a) (ReplayFast.packedGroup 6 0x39d406086c5053604ac2db81e902f2163404787d9103a21e449c85d70bb2093412782a30572131c672892928cd0ae667f89291905093e62d84c718a909362aa82a917a507a604a83eb0282108423341798d8a0a6c105876f00124dcc0bc8add164232bc2e482810e4e0c3a0bcc1e902f2239c126417980122b5c24a8ad282571364060877917fe2a9404787d9103a21e40bc824f0bb204ac71a81411719093e2d98b5305462d3a0bcc179120900461588011057211cc29a8de31c6a093c61d840d116e30c2206c3d70b6e0cdc20645358b0e14d45008dbe8a6b163429a860f871e34222c3c2a91749093e1eb824f174914d61528bd688e70ae40088acd08e62afc1528ad089c32ac41528ac488e7280472343ef9cea54fa15cc0111cea2cf2008c4d90562030423982b9002202541f58e3507de119c6f2842108ba0a6c35f879300570aa45fd40118b1a16dc26c80c1011e1f6443c85d90bae0ddc3eb924b0bba232c1d0828308fe1384015801119d500ae2db924b038e00242638c5b1a1200ac5f444e19b3e14bcae38cea85730ac406084d90b460ae404a83eb07de11bc233867508420a6c4ad86d309de36cc6fa42b9960a136400484d515762c5426382b889ab002456e44cd82ea176224bc2a9156912562638e6688e7030426c8e75124e0a1c2c68377011e1f643f088791192175c2ec812b0a6a02541f583ef08ce3794210845d05361afc3c98179171904ae5c084c716e5023e2c6923f2b6204b4057811f0112023c0c88031057a13c4095835b06c6504a20cc96b1301050604a84d507d6119c3ab84ed0b9252541f784170282081e0d68206881b0ddc147852f1aa910265da8e3517550fbe04a83eb09aa5254233841712590aae3ec82aa879302947ff811e870716342c48a9c85630ac41c18cba871f0ea407784c7053d0e0e158837b1b1a0e3c1c143bfa6021f8c60543af988a1f8c623438f80120e3c62585930fae492c1df8c12871f16dc625859329fa1f5c3ec924b119621e42ec8cc9030e332c71f8cb287070ac457d437b9cea2da2184d24b1196387ca5842b1864a0d1415482b1055d051e2c68146856728e498042b197de0ddc2c987d9103a3532157c0091765097e1bb82a3017a206a0aac377055e0552127c3770b1a0e842db81a500120dbca3885d7065e056c43b88790fb206cc0da812d058a0b2c12f819f10223ffc71c401186ee0e842db924b119602f40e38773096e0042126c3a10b6e0cdc13a416d866205b2015c8cb00c606943a887730ee212dc327802b10220ac418482b31f7900ae126824f00550dd615283d6868b0aa455d4011874216dc2ee8011038d0ac60d287510612204415881688023018c26688490f7e4ea400843259cea0aa459d43238fc62a7a183c095110a577a09bc1371782164c5d4413793022d9465081371889061e3228355030d0bce35187810d8a1b9a173c3b906590b6e19b89b4850f39d414342b98e4a57ba155c8852b610a1e1548a9084db0b6c64f424b854a2f4a11dc3f71381081e2d1858308f23602100c7d92af507ce0888aec837f295c0888a4a83130dec3a883a325fa042a0b3d0cd242e14b48fa415f98fe2bb45de8c83081a32420aac3311b75051e09b83370ab104ee1518a4c8223252492182a281cf0cc457640d394e62b1a058d3b505ed01f647b868480771cc4576401990f21f64152958a801300641618009123a004c01d89f903ba0a945b4403b8222006601d807d11ce006203ec2c3001201f400981d701a5006616180090122039c2aa807d0076004c00c814f0a4a04ec0aa80b1054a051c57d4155854a33220a3ce5d062638d4653413b8586002404880e70aaa00ec00983a90032053c27b85b1028e2f4c37f8c7917be03ae0e58be881cf01f401d82c30012004c073858b01d6075c50982a514ad03ae073807d00760b0c004801305ce3682073c07d00760b0c00480130752006404885b10bae51c443c816124a2039c1c781d701d60a9452b8a3b1ce20e0a075ca03140a284c56195f881cf0b0c00480910b62175c43c87d900260ea4a38815f10ee530c07580e701de01f401d801909ee04ec1d482c3156a2f240f981b3036a2514143413b854a25b203ec1dd007600641618009012201f4009814f0275051e5fd8abb070a0984411413b83b2239c2aa8a110163277c1d484f70b620e045458a6304c21d841898687128e29ba03ec1d900fa0774afb407d83ba0b0c00480910b62175c43c925100260ea4a6180ef070e00640ec803b09ee01f4afc86ff01620e0c53d40b19426274446d82ee80fb0ea4a388161149601f447282ee80770b0c004801300320244058814703ae055409d8167054a00ec2928e5d18e63ac457f8d2a82cf0b0c0048091003200ec5de8e951cbe2ff20aac2c3028e075c05880090026163457d82a5157504ee1618019028e075c058803b0012004c1d484f7012216c429294c30bae51c4073887710f2058492587d902aa0a945718bb72bbe02d409d41558032051c0eb803b02ce2aba0a3c0b1058600240698012816318ac00cc009123a00640588aa5028e2da40eb954a828f002448e8019031202c60a380b10032075c1038aba828f0b0c00480130162034e70a8a548163077416181470786034c0588b1c828f00641618009123a004c0a38155037e075c54c82a51521)) (q (ReplayFast.packedGroup 6 0x175c72e85c909da0a4c401934f1131008e2c6887710f2492c3ec925100461d840578687056903ae00480110216092c73a825b057a06240158cc880ef00440858e7504b60af40728077055e071c3f588d1118501de00480110216092c73a825b057a062401580270b4613642c680e501ee03e4496807710021f943ec8023015e26141fb803109e234c466440778b461634666808b01d60a1c2ec817110f23a045ed402b89b2163407286a300561de417988e101f201dc03d82df0646540453642f38b1a05c4625837d050e200453687e50e4e29dc3ec8173036a217c9b8428781d6306c63a4189857a042c73a825b049600440c4810b04960a1c15cccc929fa32ea143c10b05710626072800905e6062415781c70fca1f645be8287140235c465642f389b20c1c1798cca860f16a4351858d075a200453694c30fca1fac39395472a822f1c3ec88d12bbe515c05786b3094e12943728453277d0af6085837a855f0eb41d48c14850f0f5c2c98c0e81bb525406e418989b21de40c4424b95f6042e0858011064a16dc07283a1038e492c40d931305520cdc157418989b21a8c3c083e1107a36141a89481021e37520b8c1710579042e0858011050e03942db83a1038e492c43b824b0311042e00880e500120a1c2db83a1038e492c40d810b0ede0dc4155893885630a9c56642ab866e2b72085c5b701ca0e840e3924b103600241548aad157e0dcc19b810a852b2bbc5118ae681bb025462040119cea173c00881e281a729943f140b5875a1d442c681a30f2a176414f887710f212e452f8d3080331f5c3ec82952ba9004600c801101a6037405a81cb978e32cc155887710f2492c3ec93011302302a0c3cc4503960f5a05ac0dd016a00440c3820187560aac100887885571f8c65340dd81a6006405a8011056213643bc80dd03d332cc72d8c9b0b1a0e3c60940dd80222f1c15880b509b21b1414d81e901a600642db80110556037215cc009189502d60698375057239d40088b6d056213dc05b8307016a2f1a183c011196502d61c083ad0ea216340d283070bb20a7c471879510ee21e407680e90972492c3cd87d9291652c4aef86f10a6204a405a8806875716ac64f43078b1a130414a82e50fae0c1a05bc0b7195625ac65b4375857239d40088a99068b2cc45af89810fb221e43f18b60864739742eb88771196230a16fcc15193a0e3c65b42d787561ae215cc0110562034c5e384d91cea2db406e82b91cb60aaa15cc02b055732cc2638c9a852b492c4658e3e81d732742638cb681bb163400485d910f21f64aef80af04ca0f22069c01115f500ae26c809507d637942d186a31c12371200cce7516d20046158801100560a5400c80d301ba0aac152858d01d50aae1eb82ab05721f8c5cf42b990fe29943d58ba705460e6c5cd42ab93021f6443c87e318590376612858d01ba2f641c79301179a1f9404a84dd055503761528c2481a7006414a802b00220ac444f85890b6e034c0e58e4681a7162400480d3155617643ea887f159e1eac1cd80dc803300ac0088e7500320ae473a88f3165a10645a142b99cea004401582de80332a4454e8a9300320c8a14ac02b002239d416b8345052a0ae43f18dbf18590a5614a8c25054a28045f1434582be0b9c7238ac885cf16240e58acc85af0b5c16f8141057202e43f18b3485bf15bc5a042d7953a211c54942b990f21f644c08be917fa0f445d242958e0a3082126cc1719aa28046674179898e33b20afc7a3158d03861eb8a0115ad023e2c481ca8057004415880090056061c01386c505360ef4a43808f012a137408f93b701c2014ca3f892902a1023e0c3958509ee39d41a281790b6e0a54047815f0bb21f8c264897906262f3a0afc87914ca1f644c08bfa811f13dc0c395850c8a0d1473a8179052a16dc1b186c5077a521c15c85d90bae130404787d9103a24e4151824d065e057c5e88cf08573299467b42958b6e002462c82950bb21f8c2648c52852b0e842db800910ee21e492587d90bba071c4c08295176905e65bc89a9129e1f8a015c02b002205e2125c7e3092d06261548ab282f3137404a811f015e39d40a083a102f20dcc1a2858d1b0656c419783310fae1f6443c81890fc62fa468488fb1905062667c94df18fd05e600484d50b1a56c43ec887902ab31643f18c5a82830e0c55295b10fb221e4073c6af16f100ae008802b068a163407382a902822f4c2aa8bf317be2ff45f484c90fc6570443b86b31742103a0a0c3a10b6e0cdc1b740e780122ecc62c8c67017223ec0438c42805739d41c1802b050d030626480e68057249c004802b0bb22e0426284c716dd00ae43c887f0fb21eac01580c11675039e2638b7481831f64ad8923f034626040c48b7a80572cbc4c08b4c80230ac400484d900221de40608155012a0fac0a081e928fe11bc2338de508ba01fc33a86ff122e1c7437b84ef291e04b417380e71c6a00aa073c179164e039c16b417980120dd4556415587de13643bc817905be1024206824b0b1a0e840d28555071e341c5f48155057110361d081a5183e15546188ba5187224a40aa8c06881316342db85d710ee29949258c392602341a16fc58d09b21de400483d705be0c3e1c78c5a85bf0a94204417989c204ac2c582df054a2b3a095cacd071e2c52060c009056213640088779004e) (q (ReplayFast.packedGroup 6 0x33246488377017904be5ca8e6f16a100f643f87ab10f221dc0e88dd7007200f45cb8ccb14ca349a01ec0390b1a1f64af5812f114e00f42c9837d1196492c05a81d104a2068c3a8817502d60eb44009457296225341a8879b24ea341c25c80ed01d221543c185310de213aa0bacb69115e2e520afc58d0d4a17b405788a72b62312c65994af194e122c65d412b82f21762070c4d90d4e038201dc1dd00760f5c0e880390b1a04ac3078b96825700e42c682d7054e32ca070cc512c3d00ee05a82c312d200e40e8803b03ba03846eb837d0b1a13242ec887710f221fc46587ab11860f1c1e294cf172a349c61c848d1a0d00ee0e880b500721a940ee803b01c32de41608c24807702d41ca8dd706fa16340d184c90bb221dc43c887f2496232c3ec87ab036a06cc057827d0492230c1e383c5058a20443a882888073075c0ee8afb007207740e880b50076137407f82b104a215dc32280e5154a0e842db81c72496206c13680e105b103fe1ca86a507c21e0400b87670dce1bac2b386310d8222b430d94c70dea0d743bd403b83a200e405a803b0aee0944322810f0bda2a941d085b701ca071c925881b164e03861558e02807700e405a803b0b0a005c473403b869e00ec58a838f160903261ca86a50f021d9c37586e70c62285201dc12b158900e60ee8afb03a202d4070803905e600ec1288c2903e217d458e403b8b12057c2fa8b13122900e659480b501fe09b40f580b501fe09441a783a301c2137458a8b0d15ba05d426287e3071a309c06483792a9257044718877164e03943598e850d4a52bc6dc803900762c8499187b483d702d4161896906e603fc1a780b502eb2c5458687e310ee05d419140ff869e0b941a780b5058603fc1a782e71629038659480e1069e162c2c480b503d60d1406782e504a217b415e41eb81c202d41618969185103fe4b4815e81c32ca405a81eb01fe03841368b0d03a20b1c58240e183ee038207fc1eb069e2c6405a852501fe1a9c06782e505be400c56c42e587ae280458a40ff869e074407f80b483d702d4161896906120dcc1a78b19016a0b940af8b01160e131c0f542e586120dcc1a78b19016a0b944d081eb8bb25524ae0887702ea03943598e85053607ac57442e583a20b92184c2c3069e074405a896901ff2c6407f815f1602155416f40ff81fe0b7c2aa8309106e2c0a16fce950ea20e840d28423298651c42eb94250a6221dc8928e8509722b9207fc7510742069416f8555084651c407f8531105a2b221a7c1d115490d162c4958508362c22179c2f307050c963da8a0685e717d456542e5959a0b9458a42c785e62ca458a84c90b1202d41288b19058e17b418380af11fa175443c884109162c6a163c4c90b122c6405a8b27154a0b1c3f18aed1d0a21da191ce8515d90c8619d8468860f1a9464c42f38562077457d42e5891a2a9216fcac516062a6c0478b0085b3561457e8b0f154e1ab458b42c786f21332136c6a7019a09b40679002857b2b7c587838d281903860e88a9501c22b82142c58b0e9e0e842db81a506e655242ec828510f221fc1a792510f563b54163893883fb1d5c1de80c91c8a07f44f786870d56122401a9256840f081c6c040b7816e33c20bcc4c902f104c62cc8130856b0ed49c942af8b7e343a0c4c5730311063e108818e850f136472542758f021c32136c9690e4908061d082ae8193032430c40918a4a0242009c2c30025004612e801083ef0b0c04841b7818e38ca07fc39f135d00e601c80fe831315ac48640b583122844008c26d0312004413a8a8b062629ba008c26d036e02d400895f30312134c0458a8a816b0624531820104da16340c481b700220a1c05a8787001228d453c81f7071e289442986c5189a2a1469d8405224502d618985b714de2a342d180b514f10a1e0c48a8b04eb09b40c48011036e0764004838b0f1657cc2d2944f01be28d49208d7c84db062400881d913bd096e7ef80a4816b131c05a420183120b620dbc1b7031228420dbc18914fe00440ec81b7001206241008a351446231c3d48a808403080451b424b805608064e689e0836f00440ec818904020044af98a6f13be06dc3ec887901b908060048a3483d34a043d28aa68397072c1348fbe839712d489a418983ba004209bc07902a103ae0b58320802303ac0088a54821718dc38e40eb802237c206ec7e314f1009e2da8026816f154467740778cf61aec23a889c8057102c3444027874609d2011c35129e500460eb824b0b1a042c73a825b0046004406a85d910f21f6453e40118046042c100802b1cea042c1258023068a009c12d801101ca16941f08781045e0e6c0e58bc701ee03e4a34892d0ae201dc72e851d10c21e4a03bc58d2986175c1d288792aee31aa015ce750216092c0118345004e13dc12d858d034600440728009016e1d441d6880114da0a7ca6187e524961fac3f682e50fb221dc468842704da0ebca2b95eb095a04bc2b285270de2204c431855c804f008c0858e7504b6092c2c6801101ca00241bd81370fae1f643f0924b10f2232440081c70bb202dc1d283a90056009c1d584c512f500ae1df8c0c804f24fc63940239cea173c0f182bd021639d412d824b0022002426c8189005607a403b80090022042c1258e7504b60af40c4802b004e11fc2c680f701f224b406e80eb0046) (ReplayFast.packedGroup 6 0x38c0e380e5023e02bc19a80cc81c71f94925927510ee341c3f18cf6807700ec0aa40d3804200642db80390026329c6648cb31996003c3f1817510f102fe6c58331190631fc0698c90817b008400c85b7007202d40098007012a03ac04380bd18b2319c4f48c64817b0ae41d080bc80430774010403b9896310c4fa8c66804302d4009825103e2006401c8007012a163426e85ed1b72008401d80e3015e48d406d80e7017e033407b816f198503de19a8d8a819b16dc2c68c731906033464940e7a9ca11ba048c0b5002600e400c80eb0b6e001c2c684dd16c6021c0a995410bae21e492888231991021e1da8251012a05c40438090817f12ac192401983ba02d400980e70aee02d400981d100322e540738b8100722da4128800702be53f45c38e3516f21f8c0608645073a02fc5ab40e7807202d400981d116d20ddc5cb83a30032039c0af812f01d62074aa283c481cf074400c8b9516d22e5c1d18039000e0304a7e8b871c6a039a00cc1d100322da2075c38d04a20cec234800111aa2582071c251060d038612881370c8902fe26e8087170d024608f8297042202fa043c0f901ee0254496817113de0fcca3f851f08de05fca4489170385006605a801304a207c401c81d1035e17b4057814080270774043801900260ea416180910072001c2c680b501c232cc077808f2986329c2fa954081c30a9c00940198072021c003858d016a006407083d71896316c0779301011e51cc3f28c5909ba03fc2fa8c6502623172070c01901c200e40438007016a137407f80e31966332404794fd194e17d465d40e38072001c04a8087075202f2070cc2d182600e40438007016a137407f8c3914ca53f43f18c2f0bea309200cc08700320f5c62d8a0118cd006600c8087016a03844b480e281c300640438a0101c232ca071cd09011e33e2070c039000e02540438201017b0cdc6c54019810e16dc01c8007012a163405a8c3b185a304c00c81472b6230bc26e80af0bea047c61280e50d59021e0ee8087002607441538b68810f02f4071815f010e0e7c01c8007016a137407f81d117022e5406094fd0fc62e1c2fa8b7881830df443c94fb10fd02f604380e3016a07444b483268077137407f4011a46a1842003c039002202f46748385016a001c0e8803b0fbe2dcc12881dd0aee191464d8c5501ca0e84aa19519038d02f605a8007007607f405e4007818216dc01c80110076163405a81dd183e326c1d4837701c233a40758c5503ee053407d855119c61764130814f0982548441186870dfe4ffc28f95cd259e001c96d40eb802202d401d803901c233a40ee8c9b19b60ddc1d485b7260203bc3f294cf2a8503861ca87810ed6336c0478cd281930bd440e40c1802207445b9401183ba00e406080b50022074401d87df04a216342bb8645017a039406480db038e0a7c3f2924b098e206c6598d0711d6093a06dc3a5074231ca064c0b504a21914072803903a21f7c2c68b6304da04ac43b924b108a071c1d08cb319860a4465340c183ba00ec0088039016a07445b4858d0fbe2e0426385d910f21f64ad880af10fe1eac43b884504a215dc32285ed16a203945ca94fd05462d5c075826d080a1fea05ec3950d4a1e0469b827480230774008408783a22da2008c03b0072163405a801103ee004c0e885b10aaa367c43b88792496021c05e838f1a56341c0a68e63067631ca05ecb6901822e52043c0db0179004601c858d0022304c0e88b69071e32ca008c0390b1a0324008830f07ad004601d80c9010e0e842db803906ee02d42c6801102f2155c0c380e103660e3c64182a306622074410828f1ed2550c3ec881900c6057404d95eb0bb225a409984c9133a09ba0d9c3a10b6e00e42c680b5180e30e41988a651116362c2ec8521087a11241a087db2301038649480e0830f05e42aa80390b1a30c41c78cfe82f3102401c4087838200e42c680b5072a1a941f08781010e34dc5f2855701c330bc1c78cfc819300ec06480e102bf07445a840e1816a00ec01c858d01c215542ab80eb02be07445ca8b57170e358c44582a309da1bfc40e87d91a6257ac2d1812d2b7d057e0e88b8a81d707445c58929170d038601d803901c2038c1cf81d116ae0cc43ef836e81c707445a340e1807207441e58b9529fa2e1c4948b8b0b62367c66f83a6819302d41ca86a507c2038c3c08d3717ca22cc04340c1873e0c0205ec6a507c21e043dd88ad019208643608880810f02d401c858d072a1a943c080170f761dac2b385a50e9a02bc04385b70bae21e43ec95b1114e061c62340878b1a06bc060856310f21f64ad88b4a807b16d42c680ea8077077401d803d010e33ac05a81d104a20a0c01c85b516e6326c674837701c231ec12f80bd18aa003c1c6940d19a5038605a81d116e616d401c8e8504da003c6694087807602d401e81d104a200e42f6802103e202bc6758b73193631ec0438cd2819b0064ad8403d83ba00ec67581d10b9e03343c7803b016a00f435380cf09b20a1c070847725b5033601d8ceb0076074405a86a5007a033426c82871c5a38bc3ed403d807a093460f848d19b500f65ae8b71167e0f445b7403b83ba02d401d826d016a00ec0e88dd700721634095887710f21f64420815f007a04bc0ba8c671996349c1d080fa82eb02d41288283007205ac742835124ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5c3ff85a50199004601589de801f001c0248011002e003c05a80bd0006094401e890510ee232c03080ad0762009c0b58086815b02f401e890510ee232c030894910f202b4a6789b5147502b605e81bf00c300f405e890510ee232c92580b50006003c0308027192a34ac0434061807a02f4482887f0f56003c09d8a58807b02f42d88017016a0944015803d015a0ec4030858b0bae21dc465816b1292074c54b40ad807a02f42d8802b015a162c2eb8877119625244eb40ad95fa0444577403d817a16c4015800f15e22cac2c585d710ee21fc92587ab1a560a8c9404027802e174c1c48509120900460088017076a012405a80bd04a20e240e98027120a21e493a80ad007a27ea056c00f151d009e00b81d3017a16c419e802b004e01842c585d710ee537c552406180562782013c02b001e2ca2008c0270092004405680bd120a21e405a806105b6295a059ca550746030454540ad804e0124015821f2bee02dc4ec40278022012401340618b1a1f64af59251299e208c30886ff059200e2013c027017a241443c9251016a16340078a59151e030476a94cf06921bfc01c8610809302d400885a5072a033400b40278056003c4f140118056005c0078011163a012401385b50bae21dc43c887f11961f643d5806106fa02f44538593129202bc64380b50472533c34389a7251231ba030c02b00222c7401385b50bae21e492888771196012414a8949017901260158011163a009c2da85d710f21f64024859306fa02b405b8060815b005c05a825100562c742da85d710f20ed41c4803d24ea074c5c44061805602b2024c027002200ac58e806100562c742da85d710ee005c0248af7067a537c0e98aa0809300ac00b800f0f4a2bf419e94df03a607a2013c0110056003c4d14011802202d400b82512a0d006601592e0802300ac00c8b09004e2a142d885d710f21f64024801100c30dcc05b4011802e009c0158b0900322a142d885d710f21f6402480b504a221dc465894924a2003c00883b100c20e2414a816b24ea021e0e98180802300ac00840618fb201240158017067a537c0e98060809300ac00780b318d1009e0158b09002e021c2da85d710f21f6405e80d306e60e8c2118027284a1c9c3598049016a17b405788a703e501261978017056a084c1da80b5061a0e5412880490f221a6413e8ad504f1034e05a80171aee2952043c02b010e02f2061ce95147502de19b80268057001c01580bd002e02d40e781a7002627e451a8e9506962922015c0d3002e02d40e780bd13f20e4c0098e9514920ed401585a7016e05c4061814504223c42015ca7f00562a2a069c00701a61d540d38017016a02f4699801301b621dc07095b5146903863ff95a3126d036e00b88cb1bf2205451a40d385860e5c2d68017016a03363528de907bd02f605a80070ba502ce00780070eba268a00bc91d002d023e0038012810f003c54189e3010e164a00bc00713f228946e68013951a003e00b8009071a001c001800f0ba22472007c0170012004c003838d0eae173c00783bd0d8a2144613825124f61a9c34a944100922ebc4b7866b05d60a4c2b393d8801f005c00480130b9e001c969800713f2003c1eb8007011e29ba00bc007146a003e003800f002e00645428a7f010e2cda056cafb197602d42c985d3010f1f647304017839e021a007c0b5001e169400b4087816a003c6db801325c1006600180b480232694529400f816a021c1bf800700062a1401580ad001e00441c981cf08260ef42d88a7f13f202dc0b680c314921b1400c40118726073c12883bd0026001c0018a85005632ec05b86c52881003e0568007002202d4128808700062a142d8858b0e9e29bc4ef88f5001e068c422864501ca29e43f184711b8221e442a87d924a213a40594011817a02b40438007016a000c542802b06fe162c4ef8a7f002227e42e680bf10f203043ec9251073a57ac0da87610ebe292409680af0d0e1bfc0bb81710476529a05fc5b10b160332008c02b14fe23d42d8858b14ca004405f85d8815b02b40e780bd000e034c0438a6f13be28941cf80c101b9034e05e8087000e02d40018a85005616c42c589df144a29fc1cf80c1019b175c2ec85371c7902b60438007016a000c542802b019a29fc3ce80070159033605e8087000e02d40018a85019a02b2047c08f14f1033601589f913be23d45128a7f050a004405fc4c104c502f6009800714a9021e0038a8a8033063c93d401383b2021c00c80070f0e004c05a408780120cfc5a4401983a6006427380b48033001c51a80070f0e02d45a4808703320064056c9f914f228940478a6e8033000c54286a72bee27e41258019144a251c71e80ac8027021c00940b78b4e54b2048d035206214ac815401994420064521403986fa0b0c0fa87db2c0e00e2009c0030025021e1c4895c80771d443a78d2680730b4caf5402186a6577200cc33307520832009c3b30f160e2c38386a50f76159c69b888880230e842c685551b3e2994177400783ba001c26e80b50026025401d86c51b92038413680b50026094401d864501ca15dc1de800709ba008400c85b7007202542c6809116c6021c1d0954928e61fe405b81c7098a119c3f280111a0d00ee00980b504da001c26e8021003216dc01c80b50026025405e80db01a6362c05f803b071a) (ReplayFast.packedGroup 6 0xbce1fe962507f50bc6084863d10e2143423b83fc85df077400b42eb8f12153a173ca3503be098a0c0c5c1051d03ae0bf873b057e4dc407540bd817a0602172c30b1fed00ae155802a84230a9c10842b984a2045408d8daf13360a5a155c275002d0a8e283958680ff0a8c155807f05723e1a16fc60518310b6e2cf827485b309149ef895f04422a2216bce6926c50b56973959c85a7386c164c92100ae494a163c78f04c6511a097c7510e9e04ba142c501050902ce3c780b2858b53e41f242c1809a4e0215ed2f107f601340cf423396d236ac609422584663d0c8098225201108ce1198f41044e3cfa119c23f04650ae615584331f310ac64c38d3e85570a8c03f844908623e2203fc44d089635ca014c07f065a00a4a0242a395d655d4227843923dd0a7e6e9919683f7454411380fe80c348d417c863900c1055e1c681fb02ad0a568c1919f09063f3a09dc24b02760ea40c7429386762822148c3690f6509e618c9452841b0e8c752420180a628f20e9d15523b60a3481241798a7a25dc2c1416faae635b20afc15f03be274203cc079020505761b3800105e1053613c801703a2061c19782b72732043c2bb897d069604aa087c2a9007902f60bc81630626057204ec6330c721baa030c0570801012614880490142075c0ee8275013a08041068da90fae1f64925881d00c20844980814c80c309d41009313065e02f405f806129be2d8c09740bda6260cbc13a82a902de15dc097833529be074a04ec0a103ae0f740aa900f1bd602743eb87d90dfe2074989810f017a07f413a831304c61a1c11d803d10de0c8205ed31319f6075c0ee80bd017d043e05082a7009d033e044821a817b13b428f85190316159c0e18983049a1d0409540a183ba0022024c29103ba00241ee829303ae033c05080cf09b209d48078deb013a1f8437f86871192034415480490fe602f2024c3a10552033c26c809d0d0e1294087900f17ce57ec0ad80d10fb2207498980492ab62912024c32f054e0cd410c804902e10a4e1ee80cf04ea07740c082a902dd051609d930102890a460e8818684270a9c1094289855205b2067c0cf0d4e1364252428788c201341ff426b84d60fa2142c443250e2092001c0031bf909e600189c484eb000c16a426f80063812131c0031bb90986001953484bf000c551424f80065472126c0032995092e0018db48477000c7204239800620a210fc003191108660018ba28427000c5a24211800630d2106c00319e908060018b2483fb000c67941f78006156a0fac0030abd07ce00184ce83e3000c2b041eb800630120f4c00318e107660018c8a83a7000c64641cf8006323a0e6c003197107060018d10837f000c5f841bb800633020d9c0031a3506a6001891e834f000c5bb419580062d520c7c00316cd061e0018b908303000c6634179800632920bbc003189105d60018c6282e3000c5dd416f80062fda0b6c0031671058e0018bc482bf000c55c415d80062be20aac0031645054e00184ca829b000c6814147800632020a2c003196105060018c2a8277000c608413780062dfa099c0031a0104c60018b92825f000c692412b8006348a088c003186d03f60018bf881f70eb42e08d6f119e1f944a681c50e4e2e0a07cc0f901f603f411390b50a5a4642086c23d046243ca07fd173227a088c8d940fda29214b485340fba34a089c8a640f9a1fe06ec87d406f80de36c207bc5e508dd03ae38f86fc81cf028c08694f881c70e8c0ca40e19ad6058a06ec54726da152206dc73d1d8d035600181df198d034e3ac875b0c35033600180bf19890286001869c80ef16e43a881a30b320d0c189924b119652c4400894d28ae1cb42988855014212e403b40bf855202fa060c4b910a902fe00180d30006033406080bf03be2c8c5fa8d2300060d1c0018d210742035461986c52876039451c8d5a81ab000c69082b31a01033600180cc81930e842cc837726260a3c064881a81a7077c68c40cd83be317a060c0030ede02fc0ef878f004e2c8c6908bf5068e000c68c83a31a8a322c46994570d66030408a8d01140230cc1da92a881831b9c343808f022502fe00181df05a902f60018bb117ee288c5f640b78efe352a05acadb039a02d464b844123ad02d622695b88167000c38f880a815b0bec5d0408f800626ea043c00319cd01860018c60809f000c6194049876a08449dc9398807b000c5fa402b80063482013c00318bd00660ed801780062a1a009ce511519003e00194ba8013000c66240079a0a000e00b802b001e00241c68251000e02f42d8801303520eec6d68c270bfa256c93d829d00f238dc07e86870d4a56140138003003202bc73c95b11be651f200cc251071a27cc2034003811e009c1d180130352005c1dd800f001209442fe802b000e0e346d68c2712b60a7471b86a50d0e000c00c89e113ae0cd45ee4027811e00ac0078013002e00242fe8251000e0eec0d4838d1b5a309c4ad829d1c6e1a94ac28003003202f42d8804f01aa176443b88cb129228ea00cc38d1a5e05dc19d89bd2caa4ab2009c00f000e002400b804f003100461a5836d0641003e0038a35000e003c0138017016a00440098a8b29ba074c4fc400f8022003c0138013009200f405e404994de02cc06e403d951602cc05f400f801e1ffc05e4027800e003c05e80b5072a)) (q (ReplayFast.packedGroup 6 0x398c3f2881d028a08ec70141d985de06ba0e3c6d5023a0c820e0c71f23fd009e013802a835f075c00141a38c5204ca013c017004e075c0aa40278382009c2208187001206bc001824b095606bc00b800303b204cc0d1803d0aee013c1f09300834716fc2cc838503461d3c1569301038e071402780e50d8a0ef43228e170492226c1898343102207f417f84d91ed202bc20841c1903e009e177802706ce000a013c36702aa009c00481c112e207620fdc1fb220911b696795e088d34b141ef40bb81762962230c59d25d905b6230816d06f60e7c8e14461a42247641ca91fa87a70f4c8e9444388864752228c43108a1117618190da886310c41d48087239111467d085f9073b0e74900444fa65e4b04254444d889a472c7bc83a9237911362268087073a47b2226cf85072e3e3a225c83328090f4e7ca808724290ee61bd83bb1f350e26523910d070f1804129802525750db676f838f1df10cfe2f280b486733e6c1d291fa86470c8c1ca83a51f050c8e7c683bb23910c5e2e185231abe019a186c30d23b20e4c8f1430d8792021c91042a387760ec48ec4295a3463dcc1d2919684f30a5419f832284a7180c1fa847c842b08542b4859b0b4e04b40f14215a5ce07460e891e124320eec7d041d183a247541d88f8283a30dec0438f96825b33449f240498ad205fc2b3854726e601242cd817f0bc2167419d82bd025a02d473682b705c60d4473d412d809205fc1f34049802e23340bf833b03ba074416d82b70f1e09e49b9889105c60d44129819f025a053c02485af042a3e0c26c83b123a909e60bf85670ad2151a0abc5670ad2055a10cc2b7043219dc1c383392b35094eaf082f50b464b3a10cc0030f1d08563c791e083a316840e84211873a3dd20e8c1d7002d055e18b85448007002422582190896005c13a80090422005c0e880090896000c13a815502ae02fc047892904c612fa0abc3b9056e0cec13c815710ce1cfc129415786760ee4151873f042a0c340ab42a3877238a412987cc84f30e341e9425393321ce415b83b913660e2435e836c82af0e3419d82b70eae0a8c10d897d04f21834129887d027e055c712444b802e2d8c00480bf0aee043a224c2190011111e19984bc888b381c989444183a2005a211c59711890eae03f85e5084611041d483ab244d110e7cb839d23ed11067c692050726480221fc351276510f633c87328877137426d801688731434ab1432d865a1292219c4332061059e0b38bd50a5e14ac86144378126023448c4435a51e0722219d02b0a5a3fe2218cf83072e3e32217cfa7078e3e0a216c96f06a24aa2215cf371e720e5c79d4429885210ac819839f205d10ae1b583a7205510a6818902d074240da213c427204a40b41cd9036884f109c81083c7205d109e1cb83a7204d108e7d08fa7074e3e32210c4211faa0e6c7ec4421874e0f1c7e8441ba4a656ec6d1441992821af44c3441384ae094406c4411823e005a207c86b03e910362e192d488170c2403344098c96101e0fa93d107951016155929883e313fc507928503e10fde27c815287e71e3c0f6429f9b8e0a7c8c7853323590a7e296829e87c31f949258e6310362e121b7c3e106dd06fe26d82ea82e329bc508868d151505b68f88397239d058e19a817082bf058c0b881bf02da1f2c0af42a387720adc151423b847600221f7c99b25510f861f08607245d0fae0d681ab1a150fa602682f287cf15a40e193ef00cd0f9614d953887c7013400583fa84b7096c1f191d3072e48521f1c39f072a477212dd1ff238e0dec8f9400b8b36002a0e5c25b03960e7c132437d8b860df4a0a43e18a5a14ac871422181e637b41b5837b22ae088488843df884e19c20fbc42703ed07d621381f483e7109c0f943d7884e0f9a1e8c427262107c621381f08797109c2084153884e054a043c445010d0f262238086878f110c04343bf8986021a1ddc441010d0ece21f80868763112c04343af8aa6021a1d5c43b010d0ea621c8086874f10dc04343a5886a021a1d0c433010d0e7e2188086873b10bc043439b885a021a1cbc42b010d0e5621480868727113c043438f889a021a1b5c449010d0a461b5829082df48ec0b742b1a8c60ac205fc3c3017d06262c0818881ab035452b415d86b20572143c633050d036e2e480da87171664698438981a630fa1c1c0d30df10e069d78fab01690dfe3198a4686fb166c2e18e2709da494c334851b2576006c178437b887a021a0a2c145031d086615482a704310dde9b884ed08a10b961bb82e51ff60c0c80e42e5860a0b921bbcff520290dd694988090ec90dce276861326e205cc103437185561e3a1b7d20b23fe43242a5852f15090db62c08d2c86d351bc2c1436783ae00621a9ccb51cd6129c2a4847711690d3e29d854109350d2e2f789d4869313b49df8582868f07fc4fc434596b651e205ac0b508de021a19fc4851cf90b6e16d859f002d0cde00092cf246e123c96a4333880a021a134c6d91279099e34f88b101a6547a132c2651f76099c7ed426584ca09a488d4331939222c2196ca5b04f50c9e0438887259e249203fc46d00fe021a192c09d07fd0c8e14a8fcb09023f32190c3e3010d0c664c6899a861f170c27684fb131e17c2043ca6303be021a184c5692c010c1e2e18d9c860336f4a9c42f5a46e5782157c471055d) (q (ReplayFast.packedGroup 6 0xa4194833d06ce03cc2208003005d03ce0bf937300520ca419d80f3016a00840ef8e270fb64dcc3c489f718ad03ce1b3817f26e600a4194833d28ea31f40e180210da64b2432f867705d21b64533807b12761db4250878f03be35ac604953880534dcc01480f282374bc41fe8253221903ce05a8f6f06761f6c6f680f3114a0ec41b58f50805314e4096874305f614fc3a09373005203be1b382ef005f1e3c13a81e28053178c369804500421e2436c829b005219dc0f081df0c6a54e444a89f7005d023e1d8837b1f0100a60bf851d124206641bf86332c2a12741a9402182fe008402280290b8617940478e2702be505439d874327de4aec00d80ef0f125332077c0b505e2033e06780ef1dc60e4c6a740ef87620dac6ab40cf86da354a047c02100521e2401080290bca023c2e1804502fe1c7caa880cf032e43f40d180670a960d5c1c6857909e61d8c21c816d01a205c2067c71f0676008401485e503b605fc0cf921b016a07346a8854a811f077c014c021002e09d4047871f119a00a2047c275125200a60ee878e804303bc00b8021033a0cec077930304ea0b5c73480bd0dd206241db867d00fe4c8430282bf076a4dcc0144021811e03bc00b82750e3e0adcaa8817f017a046c4cf83290042033c9b982f50646110a08dc4051aa218dc375408f81de046c9b9801702fe50542b3854b0e861cec27681dd011e053c38c82930a36186c9eb80bd0cf9023e13a934d299a023c0dd411b81de05fc34883290e761d0c08d94150ace35e49818017017a062415b934b1cf60eda0c4d4cd02161baa08dc17f06521d0c39d96150d2222440cf814f0a2a046c3aa81891065046ea6694ff297d03be0bf85c301de07642cd84fb26e2505439d874326e64aec012801b03d2067c0a7869102361c743019615008a20cc26b847c83d313b42e1817f26e2166c19d88ef03320c3c00541d981de05fc0ec833b25b252049b181e90a9621c419041e98e3e167ca4092d90b864dcc0f4854918fa13cc72a929283d34aec012859f0eaa170c385835703d220ca0ecc0ef0b8605fc0cf81db2436076419080b526e617841948743257600940ac82ed255a0d7c1b0883303124a6430181e9927a11f20ecc1d9039a1b6c20541cda6e64b2432f832902b21cec0e68d5083b3170c0ec937325920ca40ac92951aa10766318854b0a8e1cec6a8856906e903be2e1817f07ce179c0ce88910a96580c39d81e901de28fc36d837481df170c49e81e902fe0674448960303b6077c15e942101be03bc0ec41e982fe170c0ce88910a8e15f42bd85790a961cecb0181db03be0f9c2f381971aa210e438f82b71c4a135c1c680df0bd607662108fe6839b0e4408d41c78676077c0cb8d6105ee0d44ab382e283470cec15b815f02fe0a4c9f681df0bca559c19482eb2a79057e2e1833b02fe053ca0a88910525046e3c4811a82770ebc53f411d84f62842077d4210bd5035652080ef142d033605e80cd1b36005a066c0cd03b6035208dc59f1af1035608a80bd019a171426b87850876130408d86b30efa1ddc1a8811d027650840af81a311ae29444ec80d50fca1fa42cb83850fb21e9c0da8177015e2a1416e87370631068e153815e82ef16ec0778471088d057e05e8a248277045406684d70f0a02f4260813b054e274c50f885d13fe165c23895b108461f7451388430b3e500a09dc8d7271a29f208eca4f054e287208dc115017a289406684c1017a135c53782af065504560f080cd802e02f626f84d9019a077413a81d7021e02f2066c43b09b2046c066827b259e04740d19373064210ec33086350ced033608e811502be10ec0d1937309be136436886dd0d421a54066813b28760d941588f270ae2159c1a8835d12aa36cc0bb41bba36a462c1cd919883470ae426f81a3009d03262df80c88347137c17782a70011063e1939373048905061278261031d033626f827509b2046c08a811d037603340a081c705de068a0e3c907071a10ec9b981c706760adc23681cd0dda0c9a0e6c43b0dbe0c820e3c9070876085c9f9801b07fa0c820a0c11b0376047408a84d9087605020bbc23b02ed050615c9373028103360dd84df022a0bbc13a80cd0572068e1f9804e828310ec1f7842d0db6068a066c43b26e606ec0eb811d022a046c26f82ef04ea023c3c7814103260d0418a854b0199050626c843b09be46e40bb901f23324b3c14584bb085a05020ddc11d02361b4436b86d503760e34483900304fa203c12a87c5048906ee21d84d902361b4413d92cf038e4dcc99086650572006c32b86ca8167023c05941af83d6051c50081ce83474b3c1904177a33208448c5415f89be0bba09dc017007b009c0eb81550056136409d81fd062600f20a2c43123c20e747d0402782ee068c013835106aa057c3628299053a535c372402783ae05dc0af86c50dca0ef401581550882051401383db0346061c00481af12960d8c80341af87b6207411d931282bf051401383db02761122013c1dd03ae0cbc0d1813b004e11040af82a90011068e0d1814482ef05140bb81a3900a06ba0bbc1dd04761104015868703ae0554004824b022505160eb81dd02aa009c2208003017e07a40c781cd037654dc0bb413b88820764177802703ae03342bb813b02aa00ac0c381a3065e05120d1c3850012068c027414585de) (ReplayFast.packedGroup 6 0x5566b38002829b366c00141479b26000a0a1c4fb000505066b28002826f050c00141359256000a099c921000504c6b138002825f494c001412babfa000a094c93d00050496a108002823f4cfc00141138b86000a087c59b000504160ef800281fb1e2400140ed8f0a000a06dc5c5000503262e38002818b1e3400140c383aa000a060c4d7000502fe2f38002817b179400140b98bc6000a05bc5e1000502ce2ef8002815b167400140a186f645ea04ac0030bca02ca044c65f015901be001859b137d013e0618a58805729bc50882a901722762013c06f265d005e2358320801f0eac0014009912609044ba400786f20602001c0030142005a001c3c300120d9c00380030255001e22081870266043c00b83c3047602f41b381550882092c01581130d0e16647b480af1336001c01384f706f218a406482c3009e02fc12886c501b636f2004c441030e0f0c3b78007001205340998a01009d00262e083c30ede00ac1bc82ab0f1e0e8c00b80bd28da1acc373868702260562003c00f020a001c015800906ce055404480b724960302044c009028200ac0038105001e0d9c0aa877f0182025404494ad028d03063eb88bd068620c43f880af0d0e09348018162812b03a4076836702aa16640d28379055604bc92588cb0f36071404494ad129a515c35b86b50972215429886f1025205a43e78709107e1ccc09a87031bd5022619a81ce801f04143bf81a5005600241bc8141055604bc044800f028e073c10f8367051e0f14106946d02aa14c440d859901821112007c3790efe0a3c0b081b3001e0832044c009020a05040158379078a206c92580b701ca20743ec88cb0efe0a3c0ad8007002e02f41b38155106202bc08f8095011203140e4843f1b320aa407e41058882002413782ab032a04c40d48137000e005c0158141025e04140eb826d02aa097c0d38b0b08e204462de8379078a0834a3684bf0226156440d872f0e561cc435a862510aa17fc27e8124820b110414440078012001c2208212800f00ac004800706e20412003c017000e044415280fd03ae0554159930107c205d2082c77f002e02f4015800906f2075c0aa8599035e395ca9086870dce1acc08241c38fb6372c05a41bb803628f20a0c4410281063ea0e89b90dd505661b38154815302a4051929e82af13d4033411b942221b453740ff8bd63f9207bc43b08ca14e42f185c30b06000407b404982fe008407f87890a4a00840bf854b065218544cf871f0b8610ec0ed854909ea0ed4288819f08aa077c4fb803d09e6105402486e5046a090c4c694552279012601085c302fe152427a83290a96077c0ed852505fa185429483b5133e144438f819f08aa27dc024803d0486437c847922500c60456091840e821b170c010817f0cea2d6c36c86d3021a152ca3a83290a92185427988f712a1043636986d9004205fc5ad867503b61e2439d8d510c36019408680670af213d43428d2d1a160d8c1ae835504b2067c588815907a9043636c86d300ca10ec0ef81db0f12105c229900d033e178c09f85db1b960b1413d8a1113ee18248a182371f5103de2f1843b0f12119407b86431066065c0ae871e81ff024c160833e811f19d436c86d300ca0e0a02ac0551c61012681f9029207a0a147f8403da30e46cc8d5828520e100be0fd810d01fd00a604783d2804300840148049023600f44948e4f022a00ba01ec1150079046e02485e50051012601480bd0092005c014802102fe389cb0182c912421d0c9b981e92576585401280ef091e011420640ef9242494c16485c3008a046a024c0210d3605fc00b85c3009206740e381971122152c3a1893d07d203bc4fb9231241a0e5c8f54049805205fc024818f02ae0eac22882c12b31063e024802902fe063c0dd80b32c52237a0ddd2cb0a9611443198988831f0c547504157a6e6248c95d4049805207541b3802102fe006c024819902b235a40ab80b3075658a49b98dde82af041cacc845126e61b54079c1ed1449012600d836700520a4c02480f31372135c36d8d6b04f611449b982d881e7006c02480b281df23049dd40b3816603bc2fc83c9244d03be1c9808723c902ce2178fa0809358a4acc83ab26e6237a014c17f0052068c05985c303b613ec183840b0bce1d0c9f781df0b3a012495d82150036056417980b48167068c2208029260600841b381e304ea03bc079819d032e02cc0ce8d6105ee0e349de95570dd503ce07780292606068c010817f01e60744160832481e711041b381e304ea0cec1638263243a0ec47d740ef8052008427680ef033a06640e8851d1132055c174818e81df13b4010817f01de22440cb8d17282903be014804500421a6c0bf81d1033e144c160809d07fa03bc9b99615065220cc3a18e3a81df152c03f87430ced00f600b8275007a1e3a014c0f302fe00a461196030aea03ba0d1c1e105dd03ce1b3817f0052152c079807f0e86008433b863304b6068c0f0878b0432098a0d1c17f0a961b643a186770c6605b41b38c23005e019c3c481df01a227dc44a817083130ec41cf837b1eed00be220802e82bf140c95f412da3220a1c8bd40f381e60bbc079802918460dc2079c19d02fe00a4010960303be071c0798073012e0b0409640f381e604b612d878913ed03ce14387db0f3100a60bf8029033a2242014d37302fe)))) (q (q (ReplayFast.packedGroup 6 0x5d436988ff053254e2077c63301da074206bc11301de04bc06b8601293e064c07d81de81af04bc01e80350226061c09980ed017e06a40ef856b0a8a064c6a88d491582035a099c12f01de00f40998989030e0414097803d006a044c2a58545277e064c0c881a909e61b4c38d82f7158248dc34280d102da113430d866114de12047ad4133830e12ac01a81130ce6121c0698193032205f423381330a8a4efc2be81a909e610e4369861b15821a12099c1130a7a354417b923501624b5a097c0ef0226062c0ef854b0cba03ee076848681df00f40bf833b021a077a01ec143030e03b401e80ef01f604bc099813703c219740bf94f08267044c32f8453004253c41bb40fb807a061c07781430da603b4061810506ce062c0f08453011227e40858a8d01f608a2085c1b9151d03be08981cf0266062c0a7891726e100f601e81cf032e02d201ec0ef09da00f40a180ed030e0504085819102710506089819326e219a4a78833b2699042e077863d0a2e13b401e810f0226067c0be81730a86042c00092d700b20dcc0d6800b0b06105423d861b0e22082208fc10f0016033c00e89b0821713b40778517033e044c0bf80ff9abe52fa077c4ed007a00d40978141034e06640cb80ef03da4dcc03794be81df04bc0cb84ed007a03fc4968417019e03ba07fc12f031613b401e811326e219a40cb8199034e05040998187021e00940d692bb07e2034c419847b0c3603ac03781c9297d02c605681ad24d501860898191201a151a025c11327de1e8201ec067032201fa01ac10b032200d436c900d03bd00d6025810b032e047c0e7818700c204141b3852502b211940c780350d421a7c31b863b01be0bdc4fb803d048603fa01ac0b901261a1c01a8197039e034c058941d03aa186c33f8833009206c20eac11301d606c678e8798816303b40498197039e044c05884f30f421cec0ea40b1839e06c438d80b083ab1d8c3a382f70df609c4a9e418f8216065c08f81cf00c20564049804b0322061c089812902ea19f40ea861b0d62068437d8f1d031e0e34a9e418f831e1e620eac1a3020a1a840ea814d2a7107563508367030e068c0858197023e073c030819102ea075431d82f70732044c05f856d02b2012c343803512660edc0c18d0b04ae44b43cc41d58c6e4a620e7c4ed03b1056608581910226056443d80be82b3012c08581910226008407690fd090d012e08f810b03220414a3d804b02ea152c36c866d02b106be119834705ca2ef41528c0682b355a4110404b823e51ec010810b0322065c0c380610186068c08281130cd21cf432e81e103be0284aa8825b13ee0bdc0258e532a8a33740ff8426823f042c0c880610d0e044c0268639023e02fc36c80350272127c200854d0d4e12442a58ce104ce19ac3cc413983c214140ac410b80c2044c0858139039e01fc06781d5021e13b4022849b035e4ad20ead57328660b04022834e839f044c36c8143025235ea09cc10b00c2044c09c86d908a6073c0a181a900ce151491a817d02fe10d40044139821618e40308687022601fca51841701a604e405c8035066206bc20084ed0b0619fc30d81d5033e15240a7873b086a070ca5f41d589da030c089818b02fe10940ea8d5f265644fca5f41af82260074160853b06d104e608580610226050c05f8129041a48d40cf817f035207a4a5f410b820a044c05a86d90252050c0c3806103460d9c0e8867308ce042c4c68139034305fc39d81748273148c6fa410b83a2037c9ba802b1fd63cf47eb81f11fc501860d1810506ce044c0ce81990326061c09c821100c21b643178155035e05d40ef929905d2105c3e881a1131a037c08541a182ea077c20b87d1022606bc34d8b9d0df60d041c682f904e6042e537827f0216120c79e822b1f91042e8ac822b1f0501860ce81930272084408980b500fe18e420b80d300c206144588617066101860ce81930272084405a863901a601fc0c381990186068c08283670226042c19d852300c2037c5ce86b1136e068466b867f0d0210e40979571080254ac150953880c3044c4c6838d09e6084c15d854929e204bc030410b833a064c09c8211016a18e4069807f030e066406181a3020a0d9c089834101d6263466b861b0216037c1cc8681025e0684200952b062254e209cc1930332067406181a3020a008410a80cf00fe02d40c38113042e043c0ac84ed025e016c09c86690e2225642864217816a01fca19957300361a9ca958bcb2a7108560ce81130db21b340a1812905aa0742014c3d300523e741dd91dc8427044cabe421196b6528a106c05725a107f6089850c814307f4106839f014108368be8397231907f68c7919b072a45fa0fdc0a9239646fc1d091d6815302a48f6839b241d02a61ca83b323f1000e054800282af055c00140f781ee000a024c04900050436086800281df03bc00141ed89a2000a0f5c461000507a618b800283c74eec00141e1ac06000a0efc40b0005077620c8002837f06fc001406780ce000a005c00b0005076e1f1800283b344dc00141d7881a000a0eac41b0005073e1348002839b0df400141c7a52e000a0e2d121000506ce6d18002835f24d400141a98612000a0d3c2c9000506561798002830f0bac001418185a6000a0bac307000503ee07d800282c734a400141618bf2000a0acce270005) (q (ReplayFast.packedGroup 6 0x77c22d86ea800b009400e81130ad64b04a3a8683015602fc3ba86cb052e10fc1ad899b2a7a080a001c00d032e073c0c8819d020a01cc3d8802103060fac68580031172199c0028035011e116c35f86eb00921cec30d80f7014e11e44d6408f8042077c3698464800b06443d8843b0041000e0cb81910f62060c0108d0b01320fac17e8033001a06742928003210e46a486a80430246001422c854b23fa19ac035808e800b149401a92132452189c24083d1104e4ea40b4806b000a47f2001c1910f62000c0108459006a001622d86e4800706443d881970306008468583eb05fa01cc019800d039e06741b381a3020a14942a580670e4e3c94335831f06361cec271857b290e000c002918f20d601ac3288063824600569b483ca8007095c05180031f6e00ac99c81ef13ee1c7c86b400584ae0264039800500c601ac81680a300063f64015933903de27dc0e0400585fa023c83c8651079620d441c92910fde4d6c0b48015000a049c04d90590c5a28bc1eb847f0b1e0294844850b21d6216c31b86f3087a4212052d0590dfe0b3417b81f904ba037c1a58fb28137244c23280bd2115023e021812302d21f3c9ad87c90e1220e434985f703ca0f2c88b831d23fd00ce0068191033a065c292917f217a41d4091809b014a1ec40108033237e023c03591db02d219449ad88390795023e0528529011d00ce0c880a50f620084019845b08b214a409b40a5801a067424c917e813742f417e83030f624552019c00d033a45fc082803308b20084ab48523221e088c8aa4033811e064400690bd204a018c0ce917f032e0d9c0828035239600cc8ed91d900ea41d485e8525008e04cc7f6809723ae187c323809b23be14e446e80a5045a4552052c6150a460c7c0c18896813705044e5408f8322003485e902500c63aac0cb9075033a45fc7548367020a14940528047013600d48ec8133011e01d47f6809723ae187c07780e123be272c32481418fa6046644683de81df02e48f040e18322011c03a81970a72237408280970cca044c05f883329261dd405383d90d96220c21b835b052d023e01a804703220d9c08281130a96019c0ef86630ad215e40688d6b29f2025c0478464814b003408280332396026e00681608067130401a8027894a26b2006c191033a065c06181050a4a003401380210a4602940709065215e451c019830b27de4622019c0692ad243e40f2812300ea025c0238fcb00664e7c3e787d30e121ff404d901923ce4eb41418119230903860528105001a01d40138097008e00cc01085232ad2065c0c880c30a4a038407790e721323ee40f3806902460c0c0b487cf0fa61c243fe809b2002479c9d6828322260466329820e81df009c010800d014a148c11e8223201a455a070d0530446417a052c105001a01d40138097008e00842919569032e0f1c0708119014a02f48488027032e008407081cf0346140465d8335190902961e3837b006a029407790808233403400640ef86f6140416582231f8e09ac8b140e1801a403401383c706f6065c0ce852502c60502013c00d00ea06440ce819706ce030c082852508b6024c22c803501de0564070906920da41bc2408027023204cc11686e514de41740db80d11105009e0138119823229ba0acc0ef001a116401a845b033a030c08281592032009c08c827914dd0566077819d001a116c8c08459006a460c30f819720ca064485781230a4a018c0fa840f10b20bf4446852307be19348a340ef801a116c0c881970a4a03bc0ac8243217e048c0c79157060601a4207418f8a4a065c0c8800d08b6116401a80ef02b2090c85f812300ea072417e818f204e018c207418f88b2116c29486e482b3090c83b40ef801a090c077413381b2037c05381c481df14940c8845b0126116401a80e1032e03bc11a905a81df065c292819108b6024c22c803501c2420484680ef211e120482683eb00ea18fc09940ef81de24ba099d08d0c4e105429287bd20c60c0c03481f510ca218c94893a9272e0f42070c501050a010c0fb886525221f241eb861d0c5a189c86e81b1227100360c881970a4a0384049813308ca02f40ac818f034e1404142804303ee219494887c907ae1874316800d218e44640d8c1b127910036021850103ee219494883d70c5a18742f48863261e1f2414283cb001a01ac9e390a103630b0c10441a7848642420c7c0e10266119405e91e501c204cc23280bd0a4a07d4431930f23920644292864b079601ac860415981c204cc23280bd033a065c2928141a36a41cc142918a826706440ab80e11a16019c2be85790ad2152c089865d08c6023c05f40e18322019c2b483670186068c0828113004204cc07d80bf0252038403385690226152c07d80bf0cba121c33b80cd1812560a07dc54b0cba044c07d4133828202f4097c13306d604ba099c133073e0dec8e04133826647320a0c19100ce15a408980bf028205641e3920482eb0074012809682e705040ac907d240a08e4900404b8af2012a0acc39b072e489a0a0d1c902c20e9c8f24139a2fe0ecc8d24137806a1b92099c39723dd04be0fd83a7078e46f2077d28503e9035e06b865f0cee03bc0ce8197293d03be31a863101ae197c01080ef126604bc08281990326557cab881750da62254180412f8042148c31886352b8a37bca4f81050316) (ReplayFast.packedGroup 6 0x55c2a5819d032e149417e80210e86117c685803501320104019801520c608f482740418c8226dc91a80c706a5005634882fd27da545c020864b047a005484a4027800a06440828001001a019c279857d0af6152c0f0828702ae01340ce81970a4a1ebc03987b11e4a0c7c04b803105fa095c04c951505ee00cc025864b03ea218c98783cb00d6018411e90a30c42009a030c23d2089012e2928041211e416c16681bf05cd010602090a100d60452020c2cb0082437c021c50318b900ce01990d1210644cc020c06b02460102019c033047a4162019c64b002a08f484f401580d6018a002c00300020644082800d03c20a1c0ce81970a4a0014019914d20d642cc8c791a50f62048c035864b05fa0052019c191020a00040068157000a342c04c800300ce15f40f082870a960f740ce81970a4a00cc096914f20da42d43d787b1024601ac88082fd00834e7c0f2804111f100ce0c88105000200340ab80051a16000c03384f30afa15ec2a581e1033a065c019914920ce1ebc3d88f25063e43ec12b951505ee465428182d118b900ce0c8810500020034002845f006a055c685800300ce15f42bc85690a9607840ce81970a4a192c01987b105fa010c2e58de70c3a012c8d090b720e21d4c035898a8097192c204806b004e4122021cf250cd6044c1f683830d7e0192019c525214e01ac2044005800600040c88105001a0784143819d00421ec48a69149074e453a001c191020a000400681e1050e067400180050066010c1cf83a702c646d2021c0050006149432c806d080d00ce002865900da000c2928407006500fe41c92c303e900ce002800300020644082800d03c20a1c026819d032e00841d39237021200cc11190a080670bdc1058303044600bc61e905a800b00040c88105001a07841438005006648dc1188223223100ce002800300020644082800d03c20a1c0cb80330462431a019c1e1050e149403483030462045483d4005800606440828001001a152c0f083dd033a065c2929067025a1934002845f006a464c30f8027232a18f40df9298804f140c23481f6800b48dc11390fa80070414000800d033a000c002918e801b013403a8455012d00160268113000a025c4858075050e08c48fc400584621a2a001c0010322067420181e1050e000c03090b2800700040c8840303c20a1c32c806d032e14940018005079648dc118822322650016181820b10724d6c0b481231b9d000e000819108060784143819d045a4692000c191033a030c082800d0066000405e8005007e010c001839b21b60c0c8d286db0daa499c8d391a901ea406a001c043033a06440068003000a00fc051800100960c0c7078e0d004e4312025c043033a06440068003000a00fc05180011d163a24013918e808700fc0028001017a00cc0068191033a065c292845902ae342c04c8043218a0c0c8c7404383ce01b432c83cb106a117483590b30086048c384403f800202f4001800d22d9009e05b8026800b000405e8003001a45b400080bd001a064400290da804f012c419400583ce000405e8003006600340cb819d018604142928069007e00848458027011a2904933800501d227aa046c6d524ce0a6c8b58a16807f01a40f38001006600340c8819d032e149422c846302ae342c04c802720d608c484140278086246a000c003006600340c8819d032e030c0828525006a000404d803f2422457c83f90cb0f82009c31380692862264c055403f8136000401a8003006600340c881970a4a0294054803f210e435491480690c4e1204055403f832e06440068033000600d404d80a9033a00fc85980a70962431480680618462434201fc10506ce065c0068033000600d404d80a5015200fc034865303ce11fc4c9848101ce53e484290390132010c091828d0e121fdc107403f8a4a04140618367032e00340198003006a026c04980a5015201a4329808d033a038401f80ad01a2113c030808e81c3194c14684b7041e213c0a9403f80d200fc0738fef2072189c055403f807e187431686270c4640e489a9221020e26e480193b4807f01a40558fb31fde00fc08383d105061fd2055c04302464eac1e840a5813600d40018033001a065c05280a9a0c245a4021862709020f44415884d03e50296000800d0322067405291a906064352052c19d0322003400180a305fa026c1f5808d000200d40198197039e030c08280a5096e02a4960810300ca02ac80680fb03bd02ae1a2803502261b8405c80f7070502a6259900d011d0296053830320d602948d340a7a096434c052c0430c4e12041fb83d081475654181830521b1026e0008003006600340cb8191033a030c08281130a4a008443d9267017e009c1d9839501460294053809b015603ec05440aba01a4fbcab48dd10271029e8b3900d22b50296911900d23f9028e81b900d2059026e14684b705363002013d15f242641fc86587c1206201a43298123051a4d740b440018002000c0068191033a030c082809b249e009c047409ba01a1b4c0ef4027806a00340c88367020a044c0728027008e53e409980ad038a0344437858128ea03842a3408fa022001680d8231206d00060c8810502ea0d1401a8003001a065c0ce80c30346023c05c86d308ca1e640d68187039e0004053800480030004419832914aa292419a9594811f))) (q (ReplayFast.packedGroup 6 0x4aec04380b5004a05f430980c100b64d3c7098832800b10ec00281930006084401a803b042603b421d86eb0dce19d43dc403b834610ec002803d065e030c082818706ce00ec19d89a3145627e41d689f700a32a2c25f89de8077068c21d8367030e04140618005065e295401d89f8809327ec4e789ed01c627f2002c0c3020a10ec0c383670226068c024803d000a051c094810d13f2026452a803b8caa069452488f514fe2a2c4ef8a8d14f200ec2c883790b821e5c08884b90889001621d8003011e119c20b800502a201440768df480a310ec0248003011e119c20b800502a20144082803506ce01546fa86d300120a6c4dc909b266e400a02ac43b0092000c0478467082e00140a880510ce619d40618105006a068c1e08df50da60024ab689b9213612ac1c6803110fa36b473940058876000c0478467082e012401e86730cea00d40868075034215ac002821b1be9014621d8003011e119c20b8049007a19cc33a8187006a044c0288e3100aa052c02b80eb021a01d42b580050436002202bc43b00ad0146082843b0006023c2338417034600d40bf815101360144004409b94de09e404cc13d14a9023e0248675087600f40018401246a006c160817f00af054400440498006041421d811300fe02d4024819f02fe14ec02b8099011e016407f4099887601fc29d80b5030e044c31e864107e20bdc4fb8d5f18ad023e21d803d0801015e21d800300fe14eca5180b5022606141f6896701a602c2024c43b000601fc20b94a3016a030c08280350346062c02b803d011e15e40d484f509e614e40768049006202641f68cb5018e001410292a1035d026621d80b5246a0262047c003087602d402b818b00fe105ca5180350226023c05683ed01a602c4018813f035612741a981c301330544a5f408f8316044c2a48003087602d401e805700fe105c200809f011e10ec01a86eb0172000c05a803d246a01fc0828187048e4a8c41983d9012709ec0b8408f887604da046c4ef0dea06ca043c08d011e3be40438eac811f0e4c1e48ea8811b355c6a983c71a8d01d608980be80d34e1c374405f85b603f451f4037806e017c03483a50752484201bc03700be01a48f883b1067101b613d8265142101a601b805f1f163e4c1cf833880bf00dc02f80bd24120ea4916405f817a3eb201bc03700be0ee47c980872421017e05e80371f5a021c9164037806e01a49b9805f045645ba02fc08d00da00dc03a805f1f564b2400d959903ae123c01e408d80da0304047806880db00dc03a806900be01b48f1808d011f0a8c8e7408d8dbe47a2036ce1d022601b40ca801d00364aec2bf860107f214340c040759e163acc3198dc280d300dc7bf82e91f4500de03480371efd01ae31e834d07fa007400d8e1d0afe07f201bcf9b06d63e4c6ae805f00d600dcb09807500fb19a4a02806d2576006c0ca4075815a123c225406b9f360dac7c981050cde017c9b9806b02260cdc6cb406b950a4f6c2978f4680d301ac034406d87124bc2035c3930cde01ac451896480d70e4c1c7921100be044c19b823f226901a6337830c80c7018c90c8fa1074a4802033c1ab09e21272031c06307620ea48fb40639f1a0e7c7cb404380861b640314043817a019c0218003275d010e02180b480cf02f401a8faa80c702f40198a19001d01860208333027647b2021c04303764b22021c0431c3a01142768113021e033c2c1838707fa291c00d811e80874b9c1fc80f107f618043d6807e80830efc537403f82da12044c98485007e3f42019c12f03f5000600a81470096011c45d80410da6000454280330086030c170829b00c247b4259916b143d010600a804b008e22ec0a380ad017e04ac06481130d9a0b8402080330536010c900806186f60d1c815404b815a129425186d90ae602fa021c395002a06440b3865d05be19da019c015008200cc02186d30db2129402381171176030c0c882e1007e0a6c8e581d311524092021c19123c200fe1cf852d217500ce01f8032808302b402080bf0ae6071c08b8a8480831b64aff8a84807f00548e486d901a2065c0ec4033a37e02b400a803f017e04ac2b980cb006500fe00091bd237e0dac8e080150db2129408b803382762a12000c001002b11340c4844d002a3dec1ca8f86804f06740c8829e802b11341d283bb237d001630d895b00f9000e0828191000200340f08157000a0054019845f1a1600d401f8003222e08f4345400380020644082800d03c200cc22f81571a1600d401f8015000a000c03384f30afa15ec143854b033a065c01387b11e4a0c7c12b951505ee010482a815f223d010611e907b24060b2c021403f936e48d406381ea80670054002800300020644082800d03c20a1c01092370f62009e874823d22b90056002800300020644082800d03c20a1c026819d032e14940138033002a48dc08482f7007e0e9c87791730596140c519403fa2ce08f487640158a4a065c0c88001020a00340f08287000600140138033002a152c22f803503be00fc8b490a922ce187c035864b079620ec08c403f80824584855803f0bd217cc3289171269245cc0fa82cf0a06583a01fc03f0ea5010632581f510c62164987888d079601ac856861f07bd00ce830904720c601ac20483a6802b009c002800303220414000800d00ce13cc2b481e1050e) (q (ReplayFast.packedGroup 6 0x1b7c36d86d509823eac00480c30016001c0a6829b07de19842f58677085618d4318805f05be06440cb819d06de147c17b89f6801728945378a7913f237ec95b81768013000c00080051f561b7c0428144800f228406f82510292008c1e74005800600040608005275e387404a4005820a000c542800f0002001c05e8004800f001c00780030002030402692cf07fa18f416f8105002d001e0618001020a03344fc4005832e05ca000c00300123eac0348007033a000c00080091f5602d4061800b001a26dc4518cd9189a0012006cfab0d4e4e1c372400b81fa010c01b80b5259e04140494009800e06740318007033a01fc00a819900021b640058cb5001248dc02c8a1b1131002e0ce8015259e0022003c1a3000d002608281cb0239001e00180070702001c00a819700660414004866100150026003801503220284082801b0026041400080070066012c02080150322000c542865d0cee18bc01f8cec800f004c0018105150a003400392cf0082002403f804d01e20ff404b81210c7a01c40398ecb005e03e41668a3080134b3c4cb81bd0cc20022003c00d0002030c003801d020a01347298429012e01cc3cc8ce10d4e0cb41a3401d800e0414026809700e601c40068003150a4f5c013801b86520262003c0c3000204d40a3800d00060414542807f00c61b640de86610cba0414004923700b21f6c52d909b029e55344cd819f10ce056c04c810b0176001c027400d820a000c45182e9001a52fc91b87db029e4f6c0cf4013802600741748105001a000c451841f083a4f6c00d8601033e0ffc0a7850f00de115a00ec0130186000c0828a850002007401081bd0cba198432d81670322018c36c81eb24ca007c0484021800604145428013003a051c061807f009a06440cb8e53012e059c219807305be0ffc04687450cc6007e082829b068d00760618003003a01fc0268191032e0ff40b381db05be03b40d4401d820a000c51e81bd003a006c160865d0cc2196c00f82b5020200840484013800604145428381006600540c8819702ce1974005c6770c62017ca4f851f13ee096a000c013008e041400c80250002002c0828019002600cc0618029286210a4023913107ea00b4ae9834708261bac37284af274602cc4ad835f09de1272016c105012d00a60828003001600040198a850026011c08483ff247648dc3028601028e1d1400bc191032e06741b7816505ee0a7c1668a348003004c023800b020a005cacc8001002e002c0018105150a018453c40178026011c0828019002e00966b58096802f004c0018147004a065c00b4025802606440d1810500062a140058013008e22ec0ce832901320a7a010c105068d005e0468d0c80270414001800b002a2a1400b814700a601fcacc80c309260064057802101fa03143698045004a031c01480e5020e4cbc03c84132882540c1af80b3221a553c1978049002616ec0278a6d088a278a014c00b002e0094063800300fe00840628105002a2a140a380532b3200a432e8661008a014c05980670062020c0c9817b0026026414a4029801600540de807e804b002c03f801700421b4c02280c5020a005489880532b3218cc00c95d326a203640168065004a186c27780b3040d009633083e48043002c0314017802a080403f400b8006041400c800b020a38aa005c003020a006400581051ad6107a005c6a700064e1c7d586e4800b04141a382248007044c0028021002e002c05680c10252030c0628003008a00f491b80250052014c24980c72b320ffc4ca800f006201ec0408105044a52fc1a08c27068d00a60128017000a002c060803d246e00d413d4025802e001400580c1007a48dc00180ad006a0d9c0a3802525da32d4014801b0076064c02a92c926e652fa02ac005020a002c0608035002e0d9c001803d004a48dc0e58a108077044c06e40298042044c1ff896712661522012c10500a6574cacc83ff1f62003a005c367002e00140108105004a002c05e803c804b4b3c07892e7069a0fec1fc9573006e006c300802503c605c448189f7105e315a012d57301e200dc07e816f02e1002e0828025001617ac014400b821e13b400b8005259e008408281130522002c0d98181031618042a3937100b64aec03e8d6b06ae09da005c11309da043c1488143259e486c31e800b10e6007413b835706b20f34035834902f20732014c0250346050c061810501be04c4014803b00aa0534066956080ab005c002921b09da0084089805700aa016c0c9815c80af13b400280172436002c00d801d02264dc414081930afe05746d2850c8077005c002921b09da0084089819b007601541408da500d5015690d800b003a043ca78860b0cd2197423e850d11e236241d38d948077005c117934d1a6900a6276810f002e00140d993e306fe1b8a012c005002e0fe430083fb00364aec002801725ce03c40074017800a00940018095002d00960018017000a1b7c0a28005002e041436a808921264dcc36f80f2802f005c0028105030e009400181a301ae1c7c4fb8028804b000c05a4017839e053c08784ed0a3200140108113002e0ddc48b86f50cba08bc3a34017821e13b428c81cf000a00840898017004a000c3aa822f010e160c0c5890f28e9005e0e781e1031a005a012c1cf029e043c27685191cd20014010811321fa) (ReplayFast.packedGroup 4 0x2000c0828a8480030414006800906f200040038a6f0b2a002c00792510ec21a1c3af86ff00321f64002811b1d2a277c52482a7036a289405783b504a2400c13d816b13ee4dbc51a92550071003e74a83a30b720de446787e5103a1dc43b9880129620f1452487270516056c9b7821d1449002e06189f88003003c005800900222a3400085bb1a9634ac21d80db017e053400180d503ba4d5433a809d0bf5004606181a313fa0534aa6400b8186002400589fd029a0a9c4f3400b8016003e0768a8c801716ec0d287ed00121d3c0038a6f0032000400589e313ba3804007400b800210ec0d480090fca001c537800b001e2a0c087838a801f036c0a681551321002e2dd81a50fda139439a8a78800f051c54680c3001627e400680071d2a29e45248a01144a01dc0088a10801b00145454007800a2a2c00080070876022c005c01913bd00260d18a54800f068c52a8147000a00644fb936f13460e8c0284005834629540928df0800304140018a85000200140608007020a1b6c967922b00063eac036833314f1001e06181a30012000c00080051f561b5436d86df020a006406084c10016001c00692672a5610ac02e802b029229c2006c001020a03040018019000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37113 : (runProg 6 (evenMask 217) (s37113,get4 s37113 0) p37113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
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
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4609 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [60] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6375 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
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
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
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
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h8 h20 h24 h60 h64 h76 h80 h84 h103 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s37113 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,Z7085,(R u1 Z3 1)⟩,⟨Z929,(R Z4800 u8 8),(R (R Z7781 u64 64) u108 108),Z929⟩,⟨Z1763,(R Z5524 u103 103),Z1763,Z1763⟩,⟨(R u113 Z2506 113),Z6250,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u65 Z130 65),Z3765,Z7266,(R u65 Z130 65)⟩,⟨(R Z1147 u88 88),(R Z4887 u8 8),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1936,(R Z5682 u103 103),Z1936,Z1936⟩,⟨(R u113 Z2714 113),Z6498,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z347,Z4122,Z7516,Z347⟩,⟨Z1366,Z5148,Z1366,Z1366⟩,⟨Z2151,(R (R (R Z5829 u60 60) u103 103) u124 124),Z2151,Z2151⟩,⟨Z2952,(R Z6644 u108 108),Z2952,Z2952⟩⟩,⟨⟨Z551,Z4556,Z7691,Z551⟩,⟨(R u29 Z1508 29),(R (R (R Z5289 u60 60) u103 103) u124 124),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2326 109),Z6058,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u120 Z3292 120),Z6845,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3618,Z7128,(R u65 Z22 65)⟩,⟨(R u24 (R u20 Z990 20) 24),(R Z4819 u8 8),(R Z7818 u108 108),(R u24 (R u20 Z990 20) 24)⟩,⟨(R Z1814 u103 103),(R Z5551 u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2524 49),Z6350,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3830,Z7314,(R u1 Z207 1)⟩,⟨Z1200,Z5066,Z1200,Z1200⟩,⟨Z1971,Z5718,Z1971,Z1971⟩,⟨(R u120 Z2773 120),Z6534,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z406,Z4234,Z7537,Z406⟩,⟨Z1406,(R (R Z5180 u60 60) u124 124),Z1406,Z1406⟩,⟨Z2187,(R (R Z5866 u60 60) u124 124),Z2187,Z2187⟩,⟨(R Z2996 u124 124),Z6678,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z618,Z4615,Z7709,Z618⟩,⟨(R u29 Z1556 29),Z5425,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2359 109),Z6092,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3326,(R (R Z6868 u64 64) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3672,Z7165,(R u1 Z43 1)⟩,⟨(R u24 (R u20 Z1006 20) 24),(R (R Z4841 u8 8) u103 103),(R u24 (R u20 Z1006 20) 24),(R u24 (R u20 Z1006 20) 24)⟩,⟨Z1831,Z5593,Z1831,Z1831⟩,⟨(R u113 Z2558 113),Z6382,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3875,(R Z7361 u64 64),Z277⟩,⟨Z1304,Z5102,Z1304,Z1304⟩,⟨Z2030,Z5738,Z2030,Z2030⟩,⟨(R u120 Z2818 120),(R Z6568 u64 64),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4352,(R Z7556 u64 64),(R u76 Z489 76)⟩,⟨(R (R Z1461 u84 84) u124 124),Z5226,(R (R Z1461 u84 84) u124 124),(R (R Z1461 u84 84) u124 124)⟩,⟨Z2233,Z5980,Z2233,Z2233⟩,⟨Z3044,Z6735,Z3044,Z3044⟩⟩,⟨⟨Z724,(R (R Z4683 u60 60) u124 124),Z7735,Z724⟩,⟨Z1604,Z5457,Z1604,Z1604⟩,⟨(R u45 Z2398 45),Z6138,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3384,Z6953,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3724,(R Z7220 u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z1099 24),(R Z4863 u8 8),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1860,Z5645,Z1860,Z1860⟩,⟨(R u113 Z2605 113),Z6420,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z298,(R Z3994 u8 8),Z7390,Z298⟩,⟨Z1343,Z5126,Z1343,Z1343⟩,⟨(R Z2078 u103 103),Z5768,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u120 Z2887 120),(R Z6604 u108 108),(R u120 Z2887 120),(R u120 Z2887 120)⟩⟩,⟨⟨Z531,Z4466,Z7606,Z531⟩,⟨(R u93 Z1492 93),(R Z5260 u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z6016,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z3182 u64 64),Z6812,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),(R Z4766 u8 8),(R (R Z7753 u64 64) u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1733,Z5479,Z1733,Z1733⟩,⟨(R u80 Z2476 80),Z6198,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3458,(R Z7017 u108 108),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3559,Z7089,(R u1 Z7 1)⟩,⟨(R Z933 u84 84),(R Z4804 u8 8),(R Z7790 u64 64),(R Z933 u84 84)⟩,⟨Z1783,Z5531,Z1783,Z1783⟩,⟨(R u113 Z2510 113),Z6260,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u76 Z172 76),Z3794,(R Z7275 u108 108),(R u76 Z172 76)⟩,⟨(R u24 Z1155 24),(R Z4897 u8 8),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1945,Z5693,Z1945,Z1945⟩,⟨Z2742,(R Z6506 u108 108),Z2742,Z2742⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4178 u60 60) u124 124),(R Z7521 u64 64),(R Z351 u103 103)⟩,⟨Z1376,Z5158,Z1376,Z1376⟩,⟨Z2157,(R (R (R Z5836 u60 60) u103 103) u124 124),Z2157,Z2157⟩,⟨(R Z2968 u60 60),Z6654,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z564,Z4561,Z7695,Z564⟩,⟨(R u93 Z1528 93),Z5296,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2331 45),Z6066,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u120 Z3304 120),Z6850,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3633,Z7134,(R u65 Z26 65)⟩,⟨(R u24 (R u20 Z994 20) 24),(R Z4825 u8 8),(R Z7823 u108 108),(R u24 (R u20 Z994 20) 24)⟩,⟨Z1819,(R Z5560 u103 103),Z1819,Z1819⟩,⟨(R u49 Z2529 49),Z6362,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3845,(R Z7325 u108 108),(R u65 Z233 65)⟩,⟨(R u24 (R u20 Z1212 20) 24),Z5072,(R u24 (R u20 Z1212 20) 24),(R u24 (R u20 Z1212 20) 24)⟩,⟨Z1975,Z5723,Z1975,Z1975⟩,⟨Z2777,(R Z6542 u108 108),Z2777,Z2777⟩⟩,⟨⟨(R u1 Z421 1),Z4314,Z7541,(R u1 Z421 1)⟩,⟨Z1410,(R (R Z5191 u60 60) u124 124),Z1410,Z1410⟩,⟨Z2193,Z5875,Z2193,Z2193⟩,⟨Z3011,(R Z6688 u64 64),Z3011,Z3011⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4627 u103 103),(R Z7714 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1567 29),Z5432,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2363 109),Z6108,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,Z6875,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3689,Z7177,(R u65 Z63 65)⟩,⟨Z1042,(R (R (R Z4846 u8 8) u60 60) u124 124),Z1042,Z1042⟩,⟨Z1835,Z5603,Z1835,Z1835⟩,⟨(R u49 Z2577 49),Z6392,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z285,Z3879,Z7367,Z285⟩,⟨Z1317,(R Z5107 u103 103),Z1317,Z1317⟩,⟨Z2041,(R (R Z5750 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2831,(R Z6576 u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u76 Z498 76),Z4382,Z7579,(R u76 Z498 76)⟩,⟨(R u29 Z1473 29),Z5234,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R Z2238 u108 108),Z5992,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3048 u124 124),Z6793,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 Z755 80),(R (R Z4727 u60 60) u124 124),(R Z7740 u64 64),(R u80 Z755 80)⟩,⟨(R u80 Z1651 80),Z5462,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u109 Z2420 109),Z6150,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3413,(R Z6970 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3730,Z7240,(R u1 Z102 1)⟩,⟨(R u24 Z1111 24),(R (R Z4868 u8 8) u103 103),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1867,Z5652,Z1867,Z1867⟩,⟨(R u113 Z2615 113),Z6428,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z315,(R Z4012 u8 8),Z7492,Z315⟩,⟨Z1349,Z5132,Z1349,Z1349⟩,⟨(R u45 Z2096 45),(R (R Z5786 u60 60) u124 124),(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6612,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨(R Z536 u12 12),Z4510,(R Z7613 u108 108),(R Z536 u12 12)⟩,⟨(R u93 Z1496 93),(R (R Z5265 u60 60) u124 124),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2314 109),Z6024,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3207,Z6829,Z3207,Z3207⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4771 u8 8),(R Z7762 u64 64),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1737,(R (R (R Z5485 u60 60) u103 103) u124 124),Z1737,Z1737⟩,⟨(R u49 Z2490 49),(R Z6208 u108 108),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3464,Z7029,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7100 u108 108),(R u1 Z12 1)⟩,⟨Z979,(R (R (R Z4810 u8 8) u60 60) u124 124),(R Z7798 u108 108),Z979⟩,⟨Z1789,Z5537,Z1789,Z1789⟩,⟨(R u113 Z2514 113),Z6270,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z180,Z3811,(R Z7282 u64 64),Z180⟩,⟨Z1187,Z5058,Z1187,Z1187⟩,⟨Z1956,(R (R Z5705 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u120 Z2762 120),Z6514,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u80 Z384 80),Z4196,Z7525,(R u80 Z384 80)⟩,⟨Z1388,Z5164,Z1388,Z1388⟩,⟨Z2179,(R (R Z5844 u60 60) u124 124),Z2179,Z2179⟩,⟨Z2982,Z6662,Z2982,Z2982⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R (R Z4579 u60 60) u124 124),Z7699,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1533 93),(R (R Z5304 u60 60) u124 124),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2335 45),(R Z6074 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3317,Z6857,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R Z7145 u108 108),(R u65 Z34 65)⟩,⟨(R u20 Z998 20),(R (R Z4830 u8 8) u103 103),(R (R Z7831 u64 64) u108 108),(R u20 Z998 20)⟩,⟨Z1823,(R (R Z5574 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2550 113),Z6367,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z255,Z3854,Z7344,Z255⟩,⟨(R u29 Z1260 29),Z5092,(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z1983,(R Z5727 u103 103),Z1983,Z1983⟩,⟨Z2785,Z6550,Z2785,Z2785⟩⟩,⟨⟨Z466,Z4326,(R Z7545 u64 64),Z466⟩,⟨Z1414,Z5211,Z1414,Z1414⟩,⟨Z2205,Z5956,Z2205,Z2205⟩,⟨Z3018,(R Z6700 u64 64),Z3018,Z3018⟩⟩,⟨⟨Z688,(R Z4643 u103 103),Z7718,Z688⟩,⟨(R u93 Z1581 93),Z5438,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2383 45),Z6118,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3353,Z6887,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3697,Z7204,(R u65 Z67 65)⟩,⟨(R u93 Z1070 93),(R (R Z4851 u8 8) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1845,Z5608,Z1845,Z1845⟩,⟨(R u49 Z2587 49),(R Z6400 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z290,Z3885,(R Z7377 u108 108),Z290⟩,⟨Z1327,Z5114,Z1327,Z1327⟩,⟨Z2067,Z5755,Z2067,Z2067⟩,⟨(R u120 Z2869 120),Z6584,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z502,(R Z4392 u103 103),Z7585,Z502⟩,⟨(R u93 Z1484 93),(R (R Z5244 u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2243,Z6000,Z2243,Z2243⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6800,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4753 u8 8),Z7744,(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5467,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2440,Z6160,Z2440,Z2440⟩,⟨Z3427,Z6992,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,Z7245,(R u65 Z116 65)⟩,⟨Z1139,(R Z4874 u8 8),Z1139,Z1139⟩,⟨(R u45 Z1873 45),Z5658,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R (R Z2649 u56 56) u60 60),Z6436,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z321 u8 8),(R (R Z4020 u8 8) u103 103),Z7496,(R Z321 u8 8)⟩,⟨Z1354,Z5137,Z1354,Z1354⟩,⟨(R u109 Z2116 109),(R (R Z5804 u60 60) u124 124),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u49 Z2907 49),Z6620,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u76 Z541 76),Z4527,Z7619,(R u76 Z541 76)⟩,⟨Z1500,(R Z5269 u103 103),Z1500,Z1500⟩,⟨(R u109 Z2318 109),Z6030,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3234 u64 64),Z6834,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4775 u8 8),Z7771,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1752,Z5494,Z1752,Z1752⟩,⟨(R u49 Z2495 49),Z6216,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3491,Z7050,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7118,(R u1 Z18 1)⟩,⟨(R Z984 u84 84),(R Z4815 u8 8),(R (R Z7802 u64 64) u108 108),(R Z984 u84 84)⟩,⟨Z1801,(R Z5543 u103 103),Z1801,Z1801⟩,⟨(R u113 Z2519 113),Z6278,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z194,Z3821,Z7310,Z194⟩,⟨(R Z1196 u88 88),Z5062,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1966,(R Z5709 u103 103),Z1966,Z1966⟩,⟨Z2769,Z6524,Z2769,Z2769⟩⟩,⟨⟨Z392,Z4211,Z7533,Z392⟩,⟨Z1400,(R Z5171 u103 103),Z1400,Z1400⟩,⟨(R Z2183 u108 108),(R (R Z5854 u60 60) u124 124),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z6671 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),(R Z4592 u103 103),(R Z7704 u64 64),(R u80 (R u76 Z603 76) 80)⟩,⟨Z1552,Z5312,Z1552,Z1552⟩,⟨(R u45 Z2339 45),Z6082,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3321,(R Z6863 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3647,(R Z7153 u108 108),(R u1 Z38 1)⟩,⟨(R u24 (R u20 Z1002 20) 24),(R Z4837 u8 8),Z7846,(R u24 (R u20 Z1002 20) 24)⟩,⟨Z1827,(R (R Z5584 u60 60) u124 124),Z1827,Z1827⟩,⟨(R u113 Z2554 113),(R Z6375 u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z267,Z3866,Z7351,Z267⟩,⟨(R u93 Z1286 93),Z5097,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z1993,Z5733,Z1993,Z1993⟩,⟨Z2807,Z6560,Z2807,Z2807⟩⟩,⟨⟨(R Z481 u12 12),Z4336,Z7552,(R Z481 u12 12)⟩,⟨Z1440,Z5217,Z1440,Z1440⟩,⟨Z2229,Z5966,Z2229,Z2229⟩,⟨Z3038,Z6722,Z3038,Z3038⟩⟩,⟨⟨(R u80 Z708 80),Z4652,(R Z7729 u64 64),(R u80 Z708 80)⟩,⟨(R u93 Z1592 93),(R Z5446 u103 103),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2394 45),Z6130,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3373,Z6949,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R Z7208 u108 108),(R u65 Z71 65)⟩,⟨(R u93 Z1083 93),(R Z4858 u8 8),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1851,(R (R Z5622 u60 60) u124 124),Z1851,Z1851⟩,⟨(R u49 Z2591 49),Z6412,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z294,(R Z3983 u8 8),(R Z7381 u108 108),Z294⟩,⟨Z1335,Z5121,Z1335,Z1335⟩,⟨(R u120 Z2072 120),(R Z5762 u103 103),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u120 Z2877 120),Z6596,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z510,(R (R Z4410 u60 60) u124 124),(R Z7596 u64 64),Z510⟩,⟨(R u93 Z1488 93),Z5256,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2263 u60 60),Z6008,(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6807,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4757 u8 8),(R Z7749 u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5473 u103 103),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6182,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,(R Z7002 u108 108),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3759,(R Z7258 u108 108),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 Z1906 109),Z5666,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),(R Z6446 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z332,(R (R (R Z4039 u8 8) u60 60) u124 124),Z7512,Z332⟩,⟨Z1358,Z5143,Z1358,Z1358⟩,⟨Z2140,(R (R Z5815 u60 60) u124 124),Z2140,Z2140⟩,⟨(R u113 Z2933 113),(R Z6630 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4546,(R Z7629 u64 64),(R u76 Z545 76)⟩,⟨(R u29 Z1504 29),(R (R Z5282 u60 60) u124 124),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2322 109),Z6046,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3259,Z6840,Z3259,Z3259⟩⟩,⟨⟨Z908,(R (R (R Z4781 u8 8) u60 60) u124 124),(R Z7776 u108 108),Z908⟩,⟨Z1759,Z5502,Z1759,Z1759⟩,⟨(R u49 Z2500 49),Z6238,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3501,Z7060,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3551,Z7086,(R u1 Z4 1)⟩,⟨(R Z930 u84 84),(R Z4801 u8 8),Z7784,(R Z930 u84 84)⟩,⟨Z1765,Z5526,Z1765,Z1765⟩,⟨(R u113 Z2507 113),Z6252,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z139,Z3767,(R Z7272 u108 108),Z139⟩,⟨Z1148,(R Z4888 u8 8),Z1148,Z1148⟩,⟨Z1937,(R (R (R Z5684 u60 60) u103 103) u124 124),Z1937,Z1937⟩,⟨(R u113 Z2719 113),Z6500,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4130,Z7517,(R Z348 u103 103)⟩,⟨Z1368,(R Z5149 u103 103),Z1368,Z1368⟩,⟨Z2152,(R Z5830 u103 103),Z2152,Z2152⟩,⟨Z2963,(R Z6648 u108 108),Z2963,Z2963⟩⟩,⟨⟨Z554,(R Z4557 u103 103),Z7692,Z554⟩,⟨(R u29 Z1509 29),(R Z5290 u103 103),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u109 Z2328 109),Z6060,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3294,(R Z6847 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3619,Z7129,(R u65 Z23 65)⟩,⟨(R u20 Z991 20),(R Z4820 u8 8),(R Z7819 u108 108),(R u20 Z991 20)⟩,⟨Z1815,Z5552,Z1815,Z1815⟩,⟨(R u49 Z2525 49),Z6352,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3833,Z7317,(R u65 Z221 65)⟩,⟨(R u24 (R u20 Z1202 20) 24),Z5068,(R u24 (R u20 Z1202 20) 24),(R u24 (R u20 Z1202 20) 24)⟩,⟨Z1972,Z5719,Z1972,Z1972⟩,⟨(R u120 Z2774 120),Z6536,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4243 u60 60) u124 124),(R Z7538 u64 64),(R u1 Z408 1)⟩,⟨Z1407,(R (R Z5184 u60 60) u124 124),Z1407,Z1407⟩,⟨(R Z2188 u108 108),(R (R Z5867 u60 60) u124 124),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,Z6680,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4619,Z7710,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1557 29),Z5426,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2360 109),Z6096,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3327,Z6869,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3675,(R Z7169 u64 64),(R u1 Z44 1)⟩,⟨(R u24 (R u20 Z1007 20) 24),(R Z4842 u8 8),(R u24 (R u20 Z1007 20) 24),(R u24 (R u20 Z1007 20) 24)⟩,⟨Z1832,(R (R Z5595 u60 60) u124 124),Z1832,Z1832⟩,⟨Z2574,Z6384,Z2574,Z2574⟩⟩,⟨⟨Z281,Z3876,Z7362,Z281⟩,⟨Z1307,Z5103,Z1307,Z1307⟩,⟨Z2031,(R (R Z5740 u60 60) u124 124),Z2031,Z2031⟩,⟨(R u120 Z2820 120),Z6570,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z495,(R (R Z4357 u60 60) u124 124),Z7558,Z495⟩,⟨(R u29 Z1468 29),(R Z5227 u103 103),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2235,Z5986,Z2235,Z2235⟩,⟨Z3045,Z6742,Z3045,Z3045⟩⟩,⟨⟨(R Z746 u16 16),Z4687,Z7736,(R Z746 u16 16)⟩,⟨Z1606,Z5458,Z1606,Z1606⟩,⟨(R u109 Z2409 109),Z6140,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3385,Z6956,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3725,Z7221,(R u1 Z99 1)⟩,⟨Z1105,(R (R (R Z4865 u8 8) u60 60) u124 124),Z1105,Z1105⟩,⟨Z1863,Z5646,Z1863,Z1863⟩,⟨(R u113 Z2612 113),(R Z6422 u108 108),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z299,(R Z3996 u8 8),Z7395,Z299⟩,⟨Z1344,Z5127,Z1344,Z1344⟩,⟨Z2083,(R (R Z5771 u60 60) u124 124),Z2083,Z2083⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6606,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4469,Z7607,(R Z533 u12 12)⟩,⟨(R u93 Z1493 93),Z5261,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2297 45),Z6018,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3195,Z6813,Z3195,Z3195⟩⟩,⟨⟨(R u80 Z827 80),(R Z4767 u8 8),Z7754,(R u80 Z827 80)⟩,⟨Z1734,Z5480,Z1734,Z1734⟩,⟨(R u80 Z2477 80),Z6202,(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3460,(R (R Z7021 u64 64) u108 108),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3564,Z7091,(R u1 Z8 1)⟩,⟨Z936,(R (R Z4805 u8 8) u103 103),Z7794,Z936⟩,⟨Z1786,Z5533,Z1786,Z1786⟩,⟨(R u113 Z2511 113),Z6264,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z174,Z3797,(R (R Z7277 u64 64) u108 108),Z174⟩,⟨(R u24 Z1158 24),(R (R (R Z4901 u8 8) u60 60) u124 124),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1946,(R (R Z5699 u60 60) u124 124),Z1946,Z1946⟩,⟨Z2751,(R Z6508 u108 108),Z2751,Z2751⟩⟩,⟨⟨(R Z352 u103 103),(R (R Z4179 u60 60) u124 124),Z7522,(R Z352 u103 103)⟩,⟨Z1380,Z5160,Z1380,Z1380⟩,⟨Z2159,(R (R Z5840 u60 60) u124 124),Z2159,Z2159⟩,⟨(R Z2970 u60 60),Z6656,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4565,(R Z7696 u64 64),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u93 Z1530 93),(R (R Z5300 u60 60) u124 124),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2332 45),Z6068,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u120 Z3305 120),Z6851,(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3635,Z7137,(R u65 Z27 65)⟩,⟨(R u24 (R u20 Z995 20) 24),(R Z4827 u8 8),(R Z7825 u108 108),(R u24 (R u20 Z995 20) 24)⟩,⟨Z1820,(R Z5561 u103 103),Z1820,Z1820⟩,⟨(R u49 Z2530 49),Z6364,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3848,Z7326,(R u65 Z239 65)⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),Z5088,(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨Z1976,Z5724,Z1976,Z1976⟩,⟨Z2778,(R Z6544 u108 108),Z2778,Z2778⟩⟩,⟨⟨Z455,Z4316,Z7542,Z455⟩,⟨Z1411,Z5192,Z1411,Z1411⟩,⟨Z2197,Z5919,Z2197,Z2197⟩,⟨Z3012,Z6690,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4628 u103 103),(R Z7715 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1568 29),Z5433,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2364 109),Z6113,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3339,Z6876,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3690,(R Z7181 u108 108),(R u65 Z64 65)⟩,⟨(R u29 Z1044 29),(R Z4847 u8 8),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1836,(R (R Z5605 u60 60) u124 124),Z1836,Z1836⟩,⟨(R u49 Z2578 49),Z6394,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z286,Z3880,(R Z7370 u108 108),Z286⟩,⟨Z1321,Z5108,Z1321,Z1321⟩,⟨(R Z2051 u56 56),(R (R Z5751 u60 60) u124 124),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R Z2839 u103 103),Z6578,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u76 Z499 76),Z4386,Z7580,(R u76 Z499 76)⟩,⟨(R u29 Z1475 29),Z5236,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R Z2239 u108 108),Z5994,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R Z3049 u124 124),Z6795,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4730,(R Z7741 u108 108),(R u80 Z758 80)⟩,⟨(R Z1654 u88 88),Z5463,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u109 Z2421 109),Z6152,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3417,Z6982,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3732,(R Z7241 u108 108),(R u1 Z103 1)⟩,⟨Z1114,(R Z4869 u8 8),Z1114,Z1114⟩,⟨(R Z1868 u108 108),Z5654,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2616 113),Z6430,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z317,(R Z4015 u8 8),Z7493,Z317⟩,⟨Z1350,Z5133,Z1350,Z1350⟩,⟨Z2107,(R (R Z5787 u60 60) u124 124),Z2107,Z2107⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6614,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z537 u12 12),Z4519,(R Z7614 u108 108),(R Z537 u12 12)⟩,⟨(R u93 Z1497 93),Z5266,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2315 109),(R Z6026 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3208,Z6831,Z3208,Z3208⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4772 u8 8),(R Z7767 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1749,(R Z5487 u103 103),Z1749,Z1749⟩,⟨(R u49 Z2492 49),Z6210,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3465,(R Z7035 u64 64),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3591,Z7101,(R u1 Z14 1)⟩,⟨Z980,(R Z4811 u8 8),(R Z7799 u108 108),Z980⟩,⟨Z1791,(R (R Z5539 u60 60) u124 124),Z1791,Z1791⟩,⟨(R u113 Z2515 113),Z6272,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3813,Z7285,(R u76 Z182 76)⟩,⟨Z1192,Z5059,Z1192,Z1192⟩,⟨Z1957,(R (R Z5706 u60 60) u124 124),Z1957,Z1957⟩,⟨(R u120 Z2763 120),Z6516,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z386,Z4206,Z7527,Z386⟩,⟨Z1394,(R Z5165 u103 103),Z1394,Z1394⟩,⟨Z2180,(R (R Z5850 u60 60) u124 124),Z2180,Z2180⟩,⟨Z2989,Z6664,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4580 u60 60) u124 124),Z7700,(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1534 93),Z5306,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2336 45),(R Z6076 u108 108),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3318,Z6858,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z35,Z3642,Z7146,Z35⟩,⟨(R u20 Z999 20),(R Z4831 u8 8),(R (R Z7832 u64 64) u108 108),(R u20 Z999 20)⟩,⟨Z1824,(R (R Z5578 u60 60) u124 124),Z1824,Z1824⟩,⟨(R u113 Z2551 113),Z6368,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z256,Z3855,(R Z7346 u108 108),Z256⟩,⟨(R u29 Z1261 29),Z5093,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z1984,(R (R (R Z5729 u60 60) u103 103) u124 124),Z1984,Z1984⟩,⟨Z2787,Z6552,Z2787,Z2787⟩⟩,⟨⟨Z476,Z4331,(R Z7546 u108 108),Z476⟩,⟨(R u20 Z1415 20),Z5213,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2209,Z5958,Z2209,Z2209⟩,⟨(R Z3021 u60 60),(R Z6708 u64 64),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R Z694 u16 16),(R Z4644 u103 103),Z7720,(R Z694 u16 16)⟩,⟨(R u93 Z1583 93),(R (R Z5440 u60 60) u124 124),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2384 45),Z6120,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3357,(R Z6910 u108 108),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3699,Z7205,(R u65 Z68 65)⟩,⟨(R u93 Z1076 93),(R Z4852 u8 8),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1847,(R Z5609 u103 103),Z1847,Z1847⟩,⟨(R u49 Z2588 49),Z6406,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z291,Z3886,(R Z7378 u108 108),Z291⟩,⟨Z1328,Z5117,Z1328,Z1328⟩,⟨(R u120 Z2068 120),(R (R Z5758 u60 60) u124 124),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u120 Z2871 120),Z6588,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z503,Z4395,(R Z7587 u64 64),Z503⟩,⟨(R u93 Z1485 93),(R Z5250 u103 103),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2244,(R Z6002 u108 108),Z2244,Z2244⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6801,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4754 u8 8),Z7745,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5470 u60 60) u124 124),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2446,Z6164,Z2446,Z2446⟩,⟨Z3428,Z6993,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3741,(R Z7247 u64 64),(R u65 Z117 65)⟩,⟨Z1140,(R Z4875 u8 8),Z1140,Z1140⟩,⟨(R u45 Z1885 45),(R (R Z5660 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u120 Z2660 120),Z6438,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z323 u8 8),(R Z4024 u8 8),Z7498,(R Z323 u8 8)⟩,⟨Z1355,Z5138,Z1355,Z1355⟩,⟨(R u109 Z2121 109),(R (R Z5808 u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2916,Z6624,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z542 76),Z4529,Z7620,(R u76 Z542 76)⟩,⟨(R u29 Z1501 29),(R (R Z5274 u60 60) u124 124),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2319 109),Z6032,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3235 u64 64),Z6837,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4776 u8 8) u103 103),Z7773,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1753,(R (R Z5496 u60 60) u124 124),Z1753,Z1753⟩,⟨(R u49 Z2496 49),Z6218,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3495,Z7054,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3614,(R Z7121 u108 108),(R u65 Z19 65)⟩,⟨(R Z985 u84 84),(R Z4816 u8 8),Z7810,(R Z985 u84 84)⟩,⟨Z1811,Z5544,Z1811,Z1811⟩,⟨(R u113 Z2521 113),Z6284,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3823,Z7311,(R u1 Z195 1)⟩,⟨(R Z1197 u88 88),Z5063,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1967,(R (R Z5714 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2770,Z6528,Z2770,Z2770⟩⟩,⟨⟨(R u80 Z394 80),Z4215,Z7534,(R u80 Z394 80)⟩,⟨Z1401,(R (R Z5175 u60 60) u124 124),Z1401,Z1401⟩,⟨(R Z2184 u108 108),Z5856,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2993 u124 124),(R Z6672 u64 64),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u76 Z605 76),Z4595,(R Z7705 u108 108),(R u76 Z605 76)⟩,⟨Z1553,Z5419,Z1553,Z1553⟩,⟨(R u109 Z2356 109),Z6084,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3323,(R Z6864 u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3649,(R Z7154 u108 108),(R u1 Z39 1)⟩,⟨(R u20 Z1003 20),(R Z4838 u8 8),(R Z7848 u64 64),(R u20 Z1003 20)⟩,⟨Z1828,(R (R Z5585 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u113 Z2555 113),(R Z6376 u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3868,Z7354,(R Z270 u8 8)⟩,⟨(R u93 Z1287 93),(R (R Z5099 u60 60) u124 124),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z1996,(R (R Z5735 u60 60) u124 124),Z1996,Z1996⟩,⟨(R Z2810 u56 56),Z6564,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z483 u12 12),(R Z4338 u103 103),Z7553,(R Z483 u12 12)⟩,⟨(R u76 Z1442 76),(R (R Z5219 u60 60) u124 124),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2230,Z5974,Z2230,Z2230⟩,⟨Z3041,(R Z6724 u108 108),Z3041,Z3041⟩⟩,⟨⟨(R u80 Z711 80),(R (R Z4663 u60 60) u124 124),(R Z7731 u64 64),(R u80 Z711 80)⟩,⟨(R u93 Z1593 93),Z5449,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2395 45),Z6132,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3375,Z6950,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3707,Z7209,Z88⟩,⟨(R u93 Z1088 93),(R (R Z4860 u8 8) u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1854,(R (R (R Z5629 u60 60) u103 103) u124 124),Z1854,Z1854⟩,⟨(R u113 Z2602 113),Z6414,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z295,(R Z3989 u8 8),(R (R Z7382 u64 64) u108 108),Z295⟩,⟨Z1337,Z5122,Z1337,Z1337⟩,⟨(R u120 Z2073 120),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u120 Z2878 120),(R Z6599 u64 64),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z512,Z4442,(R Z7598 u108 108),Z512⟩,⟨(R u93 Z1489 93),Z5257,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R Z2264 u12 12),Z6010,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6808,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R Z4758 u8 8),(R Z7750 u108 108),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5474,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6190,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3454,Z7004,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,Z7259,(R u65 Z127 65)⟩,⟨(R Z1144 u88 88),(R (R Z4881 u8 8) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u109 Z1917 109),(R (R Z5669 u60 60) u124 124),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2693 49),(R Z6448 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z334,(R (R (R Z4040 u8 8) u60 60) u124 124),Z7513,Z334⟩,⟨Z1359,(R (R Z5145 u60 60) u124 124),Z1359,Z1359⟩,⟨Z2145,(R Z5817 u103 103),Z2145,Z2145⟩,⟨(R u113 Z2934 113),(R Z6632 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4547,Z7688,(R u76 Z546 76)⟩,⟨(R u29 Z1505 29),Z5284,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2323 109),Z6048,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3260,(R Z6841 u108 108),Z3260,Z3260⟩⟩,⟨⟨Z926,(R Z4782 u8 8),(R Z7777 u108 108),Z926⟩,⟨Z1760,(R (R Z5506 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u49 Z2502 49),Z6240,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3503,Z7066,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,Z7087,(R u1 Z5 1)⟩,⟨(R Z931 u84 84),(R Z4802 u8 8),(R Z7786 u64 64),(R Z931 u84 84)⟩,⟨Z1770,Z5527,Z1770,Z1770⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z141,Z3773,(R Z7273 u108 108),Z141⟩,⟨(R u24 Z1151 24),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1940,(R (R Z5690 u60 60) u124 124),Z1940,Z1940⟩,⟨Z2731,Z6502,Z2731,Z2731⟩⟩,⟨⟨(R Z349 u103 103),Z4134,Z7519,(R Z349 u103 103)⟩,⟨Z1369,(R (R Z5154 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2154,(R Z5831 u103 103),Z2154,Z2154⟩,⟨Z2965,(R (R Z6651 u64 64) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z556,(R Z4559 u103 103),Z7693,Z556⟩,⟨(R u29 Z1510 29),(R Z5291 u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨Z2329,Z6062,Z2329,Z2329⟩,⟨(R u120 Z3298 120),Z6848,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3620,(R Z7130 u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z992 20),(R (R (R Z4823 u8 8) u60 60) u124 124),(R Z7820 u108 108),(R u20 Z992 20)⟩,⟨(R Z1817 u103 103),(R (R Z5556 u60 60) u124 124),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2527 49),Z6358,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3842,Z7318,(R u65 Z226 65)⟩,⟨(R u24 Z1203 24),(R (R Z5070 u60 60) u124 124),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨(R u120 Z2775 120),Z6538,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u1 Z415 1),Z4246,(R Z7539 u108 108),(R u1 Z415 1)⟩,⟨Z1408,Z5185,Z1408,Z1408⟩,⟨Z2189,Z5868,Z2189,Z2189⟩,⟨(R Z2998 u124 124),Z6682,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4623 u103 103),(R Z7712 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1565 29),(R (R Z5428 u60 60) u124 124),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2361 109),(R Z6098 u64 64),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3331,Z6871,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3680,Z7174,(R u1 Z45 1)⟩,⟨(R u24 (R u20 Z1008 20) 24),(R Z4843 u8 8),(R u24 (R u20 Z1008 20) 24),(R u24 (R u20 Z1008 20) 24)⟩,⟨Z1833,Z5599,Z1833,Z1833⟩,⟨Z2575,Z6386,Z2575,Z2575⟩⟩,⟨⟨Z282,Z3877,(R Z7363 u108 108),Z282⟩,⟨Z1310,Z5105,Z1310,Z1310⟩,⟨Z2032,(R (R Z5744 u60 60) u124 124),Z2032,Z2032⟩,⟨(R u120 Z2822 120),Z6572,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u76 Z496 76),Z4361,Z7559,(R u76 Z496 76)⟩,⟨(R u29 Z1471 29),Z5230,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R Z2236 u108 108),Z5988,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3046 u124 124),(R Z6772 u108 108),(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4699 u60 60) u124 124),Z7737,(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),Z5459,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u109 Z2411 109),Z6146,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3390,(R Z6958 u64 64),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3726,Z7238,(R u1 Z100 1)⟩,⟨(R u24 Z1107 24),(R Z4866 u8 8),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨(R Z1865 u108 108),(R (R Z5650 u60 60) u124 124),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2613 113),(R Z6424 u108 108),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z300,(R Z4001 u8 8),Z7490,Z300⟩,⟨Z1347,(R Z5130 u103 103),Z1347,Z1347⟩,⟨(R u45 Z2084 45),(R (R Z5776 u60 60) u124 124),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6608,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4503 u60 60) u124 124),(R Z7611 u64 64),(R Z534 u12 12)⟩,⟨(R u93 Z1494 93),Z5262,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2312 45),Z6020,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3205,Z6815,Z3205,Z3205⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4769 u8 8),(R Z7758 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1735,(R Z5482 u103 103),Z1735,Z1735⟩,⟨(R u80 Z2481 80),Z6204,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3462,Z7024,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,Z7093,(R u1 Z9 1)⟩,⟨(R u20 Z941 20),(R Z4806 u8 8),(R Z7795 u64 64),(R u20 Z941 20)⟩,⟨Z1787,(R Z5534 u103 103),Z1787,Z1787⟩,⟨(R u113 Z2512 113),(R Z6266 u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3799,Z7278,(R u76 Z176 76)⟩,⟨Z1167,(R (R (R Z4902 u8 8) u60 60) u124 124),Z1167,Z1167⟩,⟨Z1948,Z5700,Z1948,Z1948⟩,⟨Z2754,Z6510,Z2754,Z2754⟩⟩,⟨⟨Z380,Z4186,Z7523,Z380⟩,⟨Z1381,(R (R Z5162 u60 60) u124 124),Z1381,Z1381⟩,⟨Z2170,Z5841,Z2170,Z2170⟩,⟨Z2978,Z6658,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z593 76),Z4566,Z7697,(R u76 Z593 76)⟩,⟨(R u93 Z1531 93),Z5301,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2333 45),Z6070,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u120 Z3310 120),(R Z6855 u64 64),(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3637,(R Z7138 u108 108),(R u65 Z28 65)⟩,⟨(R u24 (R u20 Z996 20) 24),(R Z4828 u8 8),(R (R Z7826 u64 64) u108 108),(R u24 (R u20 Z996 20) 24)⟩,⟨Z1821,(R (R (R Z5563 u60 60) u103 103) u124 124),Z1821,Z1821⟩,⟨(R u49 Z2532 49),Z6365,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3850,Z7327,Z244⟩,⟨Z1254,Z5089,Z1254,Z1254⟩,⟨Z1980,(R Z5725 u103 103),Z1980,Z1980⟩,⟨Z2779,Z6546,Z2779,Z2779⟩⟩,⟨⟨Z459,Z4318,Z7543,Z459⟩,⟨Z1412,Z5208,Z1412,Z1412⟩,⟨Z2198,Z5939,Z2198,Z2198⟩,⟨Z3016,Z6692,Z3016,Z3016⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4639 u60 60) u103 103) u124 124),(R Z7716 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1569 29),Z5434,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2365 109),Z6114,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3351,(R Z6877 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3691,Z7182,(R u65 Z65 65)⟩,⟨(R u29 Z1050 29),(R Z4848 u8 8),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨Z1837,Z5606,Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6396,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z287,Z3881,Z7375,Z287⟩,⟨Z1322,(R (R Z5112 u60 60) u124 124),Z1322,Z1322⟩,⟨(R (R Z2053 u8 8) u56 56),Z5752,(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u120 Z2867 120),Z6580,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4388,(R Z7581 u108 108),(R u76 Z500 76)⟩,⟨(R u29 Z1476 29),Z5238,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2240 u108 108),Z5996,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3050 u124 124),Z6798,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨Z776,Z4731,Z7742,Z776⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5464,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u109 Z2424 109),Z6154,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3422,Z6984,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,Z7242,(R u1 Z104 1)⟩,⟨Z1127,(R Z4870 u8 8),Z1127,Z1127⟩,⟨(R Z1869 u108 108),(R Z5655 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,(R Z4016 u8 8),(R Z7494 u108 108),Z318⟩,⟨Z1352,(R (R Z5135 u60 60) u124 124),Z1352,Z1352⟩,⟨(R u109 Z2110 109),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2893,Z6616,Z2893,Z2893⟩⟩,⟨⟨Z538,(R Z4521 u103 103),(R (R Z7617 u64 64) u108 108),Z538⟩,⟨(R u93 Z1498 93),Z5267,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2316 109),(R Z6027 u64 64),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3209,(R Z6832 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4773 u8 8),(R Z7769 u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1750,Z5489,Z1750,Z1750⟩,⟨(R u49 Z2493 49),Z6212,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3467,Z7039,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3595,Z7105,(R u1 Z15 1)⟩,⟨Z982,(R Z4812 u8 8),(R Z7800 u108 108),Z982⟩,⟨Z1799,Z5541,Z1799,Z1799⟩,⟨(R u113 Z2516 113),Z6274,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u76 Z185 76),Z3816,Z7307,(R u76 Z185 76)⟩,⟨Z1193,Z5060,Z1193,Z1193⟩,⟨Z1962,Z5707,Z1962,Z1962⟩,⟨(R u120 Z2764 120),Z6518,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u80 Z388 80),Z4207,Z7531,(R u80 Z388 80)⟩,⟨Z1395,(R (R (R Z5169 u60 60) u103 103) u124 124),Z1395,Z1395⟩,⟨Z2181,(R (R Z5851 u60 60) u124 124),Z2181,Z2181⟩,⟨Z2990,Z6666,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),Z4583,Z7702,(R u76 Z599 76)⟩,⟨(R u93 Z1535 93),(R (R Z5310 u60 60) u124 124),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u45 Z2337 45),Z6078,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3319,Z6860,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,Z7150,(R u1 Z36 1)⟩,⟨(R u24 (R u20 Z1000 20) 24),(R (R (R Z4835 u8 8) u60 60) u124 124),Z7835,(R u24 (R u20 Z1000 20) 24)⟩,⟨Z1825,Z5579,Z1825,Z1825⟩,⟨(R u113 Z2552 113),Z6370,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z264,Z3857,Z7347,Z264⟩,⟨Z1278,(R Z5094 u103 103),Z1278,Z1278⟩,⟨Z1986,(R Z5730 u103 103),Z1986,Z1986⟩,⟨Z2801,Z6554,Z2801,Z2801⟩⟩,⟨⟨Z477,Z4333,(R Z7547 u108 108),Z477⟩,⟨(R u20 Z1418 20),(R Z5214 u103 103),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2210,Z5960,Z2210,Z2210⟩,⟨(R Z3023 u60 60),(R Z6712 u64 64),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R Z695 u16 16),Z4649,(R Z7722 u64 64),(R Z695 u16 16)⟩,⟨(R u93 Z1590 93),Z5441,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2385 45),Z6126,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3359,Z6918,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,Z7206,(R u65 Z69 65)⟩,⟨(R u93 Z1077 93),(R (R (R Z4856 u8 8) u60 60) u124 124),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1848,(R (R Z5614 u60 60) u124 124),Z1848,Z1848⟩,⟨(R u49 Z2589 49),Z6408,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z292,(R Z3978 u8 8),(R Z7379 u108 108),Z292⟩,⟨Z1329,Z5118,Z1329,Z1329⟩,⟨Z2069,Z5760,Z2069,Z2069⟩,⟨(R u120 Z2872 120),Z6590,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z504,Z4396,(R Z7590 u108 108),Z504⟩,⟨(R u93 Z1486 93),Z5253,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2247,(R Z6004 u108 108),Z2247,Z2247⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6803,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4755 u8 8),(R Z7747 u64 64),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5471,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2456 u64 64),(R Z6168 u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3430,(R Z6994 u108 108),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3756,(R Z7250 u108 108),(R u65 Z118 65)⟩,⟨Z1141,(R (R Z4876 u8 8) u103 103),Z1141,Z1141⟩,⟨Z1894,Z5662,Z1894,Z1894⟩,⟨(R u120 Z2666 120),Z6440,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z325 u8 8),(R (R (R Z4037 u8 8) u60 60) u124 124),Z7499,(R Z325 u8 8)⟩,⟨Z1356,(R Z5140 u103 103),Z1356,Z1356⟩,⟨(R u109 Z2122 109),Z5809,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u113 Z2921 113),(R Z6626 u64 64),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4542 u60 60) u124 124),(R Z7622 u64 64),(R u76 Z543 76)⟩,⟨(R u29 Z1502 29),(R Z5277 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2320 109),Z6034,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3242,(R Z6838 u64 64),Z3242,Z3242⟩⟩,⟨⟨Z883,(R Z4777 u8 8),Z7774,Z883⟩,⟨Z1755,(R (R Z5500 u60 60) u124 124),Z1755,Z1755⟩,⟨(R u49 Z2497 49),Z6224,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3498,Z7055,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3615,Z7126,(R u65 Z20 65)⟩,⟨(R Z986 u84 84),(R Z4817 u8 8),(R Z7816 u64 64),(R Z986 u84 84)⟩,⟨(R Z1812 u103 103),Z5545,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨Z2522,Z6288,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3824,Z7312,(R u1 Z200 1)⟩,⟨(R Z1198 u88 88),Z5064,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1968,Z5716,Z1968,Z1968⟩,⟨(R u120 Z2771 120),(R Z6530 u64 64),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u80 Z397 80),(R Z4223 u103 103),Z7535,(R u80 Z397 80)⟩,⟨Z1403,Z5176,Z1403,Z1403⟩,⟨(R Z2185 u108 108),(R (R Z5860 u60 60) u124 124),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2994 u124 124),Z6674,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R (R Z4609 u60 60) u124 124),Z7706,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u29 Z1554 29),Z5422,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2357 109),Z6086,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3324,(R Z6866 u108 108),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3651,(R Z7155 u108 108),(R u1 Z40 1)⟩,⟨(R u20 Z1004 20),(R Z4839 u8 8),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1829,Z5591,Z1829,Z1829⟩,⟨(R u113 Z2556 113),Z6378,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3873,(R Z7355 u108 108),(R Z273 u8 8)⟩,⟨(R u93 Z1292 93),Z5100,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z1999,Z5736,Z1999,Z1999⟩,⟨(R u120 Z2815 120),(R Z6566 u64 64),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4340 u103 103),Z7554,(R u76 Z486 76)⟩,⟨(R u76 Z1445 76),Z5224,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2231,Z5976,Z2231,Z2231⟩,⟨Z3042,(R Z6730 u64 64),Z3042,Z3042⟩⟩,⟨⟨Z714,(R (R Z4664 u60 60) u124 124),Z7733,Z714⟩,⟨(R u93 Z1594 93),(R (R Z5451 u60 60) u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2396 45),Z6134,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3378,Z6951,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3708,Z7216,(R u1 Z90 1)⟩,⟨Z1095,(R Z4861 u8 8),Z1095,Z1095⟩,⟨Z1856,(R (R Z5635 u60 60) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2603 113),Z6416,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z296,(R Z3990 u8 8),Z7383,Z296⟩,⟨Z1341,(R (R Z5124 u60 60) u124 124),Z1341,Z1341⟩,⟨(R u120 Z2075 120),(R Z5766 u103 103),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u120 Z2880 120),(R Z6600 u64 64),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z524,(R (R Z4459 u60 60) u124 124),Z7599,Z524⟩,⟨(R u93 Z1490 93),Z5258,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2266 u12 12) u60 60),Z6012,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨Z3158,Z6810,Z3158,Z3158⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),(R (R Z4760 u8 8) u103 103),(R Z7751 u108 108),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1712,Z5475,Z1712,Z1712⟩,⟨(R (R Z2461 u16 16) u64 64),Z6192,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3455,(R Z7009 u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R Z7264 u64 64),(R u65 Z128 65)⟩,⟨(R Z1145 u88 88),(R (R Z4882 u8 8) u103 103),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R Z1920 u103 103),Z5675,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2708 113),Z6494,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z340,(R Z4042 u8 8),Z7514,Z340⟩,⟨Z1360,Z5146,Z1360,Z1360⟩,⟨Z2146,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2146,Z2146⟩,⟨Z2942,(R Z6634 u108 108),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),Z4550,Z7689,(R u76 Z547 76)⟩,⟨(R u29 Z1506 29),(R Z5286 u103 103),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2324 109),Z6050,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3261,Z6842,Z3261,Z3261⟩⟩,⟨⟨Z927,(R Z4783 u8 8),(R Z7778 u108 108),Z927⟩,⟨Z1761,(R (R Z5507 u60 60) u124 124),Z1761,Z1761⟩,⟨(R u49 Z2504 49),Z6242,(R u49 Z2504 49),(R u49 Z2504 49)⟩,⟨Z3505,Z7082,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3555,(R Z7088 u108 108),(R u1 Z6 1)⟩,⟨(R Z932 u84 84),(R Z4803 u8 8),Z7789,(R Z932 u84 84)⟩,⟨Z1782,(R (R Z5529 u60 60) u124 124),Z1782,Z1782⟩,⟨(R u113 Z2509 113),Z6258,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R Z163 u8 8) u12 12),Z3793,(R Z7274 u108 108),(R (R Z163 u8 8) u12 12)⟩,⟨(R u24 Z1154 24),(R (R (R Z4895 u8 8) u60 60) u124 124),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1943,Z5691,Z1943,Z1943⟩,⟨Z2734,Z6504,Z2734,Z2734⟩⟩,⟨⟨(R Z350 u103 103),Z4146,Z7520,(R Z350 u103 103)⟩,⟨Z1370,(R Z5157 u103 103),Z1370,Z1370⟩,⟨Z2156,(R (R (R Z5835 u60 60) u103 103) u124 124),Z2156,Z2156⟩,⟨(R Z2967 u60 60),(R (R Z6652 u64 64) u108 108),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩,⟨⟨Z557,(R Z4560 u103 103),Z7694,Z557⟩,⟨(R u93 Z1527 93),(R (R Z5295 u60 60) u124 124),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2330 45),Z6064,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u120 Z3299 120),(R Z6849 u108 108),(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3632,Z7131,(R u65 Z25 65)⟩,⟨(R u20 Z993 20),(R Z4824 u8 8),(R (R Z7822 u64 64) u108 108),(R u20 Z993 20)⟩,⟨Z1818,(R Z5559 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2528 49),Z6360,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3843,Z7321,(R u65 Z227 65)⟩,⟨(R u24 (R u20 Z1206 20) 24),Z5071,(R u24 (R u20 Z1206 20) 24),(R u24 (R u20 Z1206 20) 24)⟩,⟨Z1974,(R (R Z5722 u60 60) u124 124),Z1974,Z1974⟩,⟨(R u120 Z2776 120),Z6540,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4250,Z7540,(R u1 Z420 1)⟩,⟨Z1409,(R (R Z5190 u60 60) u124 124),Z1409,Z1409⟩,⟨Z2192,(R (R Z5872 u60 60) u124 124),Z2192,Z2192⟩,⟨Z2999,Z6684,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4624 u103 103),(R Z7713 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1566 29),Z5429,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2362 109),(R Z6100 u64 64),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,(R Z6873 u64 64),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3684,Z7175,(R u65 Z62 65)⟩,⟨(R u20 Z1009 20),(R Z4844 u8 8),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1834,(R Z5600 u103 103),Z1834,Z1834⟩,⟨(R u49 Z2576 49),Z6388,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z283,Z3878,Z7364,Z283⟩,⟨Z1311,Z5106,Z1311,Z1311⟩,⟨Z2035,Z5745,Z2035,Z2035⟩,⟨Z2828,(R Z6574 u108 108),Z2828,Z2828⟩⟩,⟨⟨(R u76 Z497 76),Z4366,Z7578,(R u76 Z497 76)⟩,⟨(R u29 Z1472 29),(R (R Z5232 u60 60) u124 124),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R Z2237 u108 108),Z5990,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3047 u124 124),Z6774,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4723 u60 60) u124 124),Z7738,(R Z748 u16 16)⟩,⟨(R u80 Z1642 80),(R (R Z5461 u60 60) u124 124),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2412 109),Z6148,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3412,Z6963,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3729,Z7239,(R u1 Z101 1)⟩,⟨(R u24 Z1108 24),(R Z4867 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R Z1866 u108 108),(R (R Z5651 u60 60) u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2614 113),Z6426,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z314,(R Z4006 u8 8),Z7491,Z314⟩,⟨Z1348,Z5131,Z1348,Z1348⟩,⟨(R u45 Z2095 45),(R (R Z5780 u60 60) u124 124),(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨(R u120 (R Z2890 u88 88) 120),Z6610,(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨(R Z535 u12 12),Z4507,(R Z7612 u108 108),(R Z535 u12 12)⟩,⟨(R u93 Z1495 93),Z5263,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2313 109),Z6022,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3206,(R Z6817 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4770 u8 8),Z7761,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1736,(R Z5483 u103 103),Z1736,Z1736⟩,⟨(R Z2482 u108 108),(R Z6206 u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3463,(R Z7026 u64 64),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3575,Z7096,(R u1 Z11 1)⟩,⟨Z962,(R Z4807 u8 8),(R Z7797 u108 108),Z962⟩,⟨Z1788,Z5535,Z1788,Z1788⟩,⟨(R u113 Z2513 113),(R Z6268 u108 108),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u76 Z178 76),Z3810,Z7280,(R u76 Z178 76)⟩,⟨Z1186,(R Z4903 u8 8),Z1186,Z1186⟩,⟨Z1951,Z5701,Z1951,Z1951⟩,⟨(R Z2757 u56 56),Z6512,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u80 Z381 80),Z4194,(R Z7524 u108 108),(R u80 Z381 80)⟩,⟨Z1382,Z5163,Z1382,Z1382⟩,⟨Z2171,Z5842,Z2171,Z2171⟩,⟨Z2979,Z6660,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z594 76),Z4568,(R Z7698 u108 108),(R u76 Z594 76)⟩,⟨(R u93 Z1532 93),Z5302,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2334 45),Z6072,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3313 u124 124),(R Z6856 u108 108),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,Z7139,(R u65 Z29 65)⟩,⟨(R u20 Z997 20),(R Z4829 u8 8),(R Z7830 u108 108),(R u20 Z997 20)⟩,⟨Z1822,(R (R Z5569 u60 60) u124 124),Z1822,Z1822⟩,⟨(R u113 Z2549 113),Z6366,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3852,Z7343,Z247⟩,⟨(R u29 Z1255 29),Z5090,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1981,(R Z5726 u103 103),Z1981,Z1981⟩,⟨Z2780,Z6548,Z2780,Z2780⟩⟩,⟨⟨Z465,Z4322,Z7544,Z465⟩,⟨Z1413,Z5209,Z1413,Z1413⟩,⟨Z2199,Z5954,Z2199,Z2199⟩,⟨Z3017,Z6694,Z3017,Z3017⟩⟩,⟨⟨Z671,(R (R (R Z4640 u60 60) u103 103) u124 124),(R (R Z7717 u64 64) u108 108),Z671⟩,⟨(R u93 Z1580 93),Z5436,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2381,Z6115,Z2381,Z2381⟩,⟨Z3352,(R Z6882 u64 64),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3696,Z7202,(R u65 Z66 65)⟩,⟨(R u29 Z1051 29),(R Z4850 u8 8),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨Z1838,Z5607,Z1838,Z1838⟩,⟨(R u49 Z2586 49),(R Z6398 u64 64),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z289,Z3882,(R Z7376 u64 64),Z289⟩,⟨Z1323,Z5113,Z1323,Z1323⟩,⟨(R (R Z2056 u8 8) u56 56),(R Z5753 u103 103),(R (R Z2056 u8 8) u56 56),(R (R Z2056 u8 8) u56 56)⟩,⟨(R u120 Z2868 120),Z6582,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u76 Z501 76),(R Z4390 u103 103),Z7582,(R u76 Z501 76)⟩,⟨(R u29 Z1483 29),(R Z5239 u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2241,Z5998,Z2241,Z2241⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6799 u108 108),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4751 u8 8),Z7743,(R u80 (R u76 Z804 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5465 u103 103),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2435,Z6156,Z2435,Z2435⟩,⟨Z3424,Z6987,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,Z7243,(R u65 Z115 65)⟩,⟨Z1128,(R (R (R Z4873 u8 8) u60 60) u124 124),Z1128,Z1128⟩,⟨(R Z1870 u108 108),Z5656,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2628,Z6434,Z2628,Z2628⟩⟩,⟨⟨Z320,(R (R Z4018 u8 8) u103 103),Z7495,Z320⟩,⟨Z1353,Z5136,Z1353,Z1353⟩,⟨(R u109 Z2115 109),(R (R Z5799 u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u49 Z2895 49),Z6618,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4523 u103 103),Z7618,(R u76 Z539 76)⟩,⟨(R u93 Z1499 93),Z5268,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2317 109),(R Z6028 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z6833,Z3211,Z3211⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4774 u8 8),Z7770,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1751,(R (R Z5491 u60 60) u124 124),Z1751,Z1751⟩,⟨(R u49 Z2494 49),Z6214,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3489,(R Z7046 u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3596,(R Z7106 u64 64),(R u1 Z16 1)⟩,⟨(R Z983 u84 84),(R Z4814 u8 8),(R Z7801 u108 108),(R Z983 u84 84)⟩,⟨Z1800,Z5542,Z1800,Z1800⟩,⟨(R u113 Z2518 113),Z6276,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3817,Z7309,(R Z190 u84 84)⟩,⟨(R Z1195 u88 88),Z5061,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z5708,Z1963,Z1963⟩,⟨Z2768,Z6520,Z2768,Z2768⟩⟩,⟨⟨(R u80 Z390 80),Z4210,(R Z7532 u108 108),(R u80 Z390 80)⟩,⟨Z1396,(R Z5170 u103 103),Z1396,Z1396⟩,⟨Z2182,Z5852,Z2182,Z2182⟩,⟨Z2991,Z6668,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R Z4590 u103 103),Z7703,(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5311 u60 60) u124 124),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u45 Z2338 45),Z6080,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3320,(R Z6862 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3645,(R Z7152 u108 108),(R u1 Z37 1)⟩,⟨(R u24 (R u20 Z1001 20) 24),(R Z4836 u8 8),Z7844,(R u24 (R u20 Z1001 20) 24)⟩,⟨Z1826,Z5580,Z1826,Z1826⟩,⟨(R u113 Z2553 113),Z6372,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z265,Z3861,Z7350,Z265⟩,⟨(R u93 Z1281 93),Z5095,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1987,(R Z5731 u103 103),Z1987,Z1987⟩,⟨Z2804,Z6556,Z2804,Z2804⟩⟩,⟨⟨Z478,Z4334,(R Z7550 u108 108),Z478⟩,⟨(R u20 Z1424 20),Z5216,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2211,Z5962,Z2211,Z2211⟩,⟨Z3037,Z6721,Z3037,Z3037⟩⟩,⟨⟨Z696,Z4650,Z7725,Z696⟩,⟨(R u93 Z1591 93),Z5443,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2386 45),Z6128,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3372,(R Z6925 u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,Z7207,(R u65 Z70 65)⟩,⟨(R u93 Z1082 93),(R Z4857 u8 8),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1850,Z5620,Z1850,Z1850⟩,⟨(R u49 Z2590 49),Z6410,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z293,(R Z3982 u8 8),(R Z7380 u108 108),Z293⟩,⟨Z1330,(R Z5119 u103 103),Z1330,Z1330⟩,⟨(R u120 Z2070 120),(R Z5761 u103 103),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u120 Z2874 120),Z6592,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z505,(R (R Z4409 u60 60) u124 124),Z7591,Z505⟩,⟨(R u93 Z1487 93),(R (R Z5255 u60 60) u124 124),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6805 u64 64),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),(R Z4756 u8 8),(R Z7748 u108 108),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5472,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6180,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,(R Z7000 u64 64),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3758,Z7251,(R u65 Z125 65)⟩,⟨(R Z1142 u88 88),(R (R Z4877 u8 8) u103 103),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 Z1905 109),(R Z5664 u103 103),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z6444,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z329,(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7500 u64 64),Z329⟩,⟨Z1357,Z5141,Z1357,Z1357⟩,⟨Z2136,(R (R Z5814 u60 60) u124 124),Z2136,Z2136⟩,⟨(R u113 Z2928 113),(R Z6628 u64 64),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4543 u60 60) u124 124),Z7625,(R u76 Z544 76)⟩,⟨(R u29 Z1503 29),Z5280,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2321 109),Z6036,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3258,Z6839,Z3258,Z3258⟩⟩,⟨⟨(R u20 Z894 20),(R Z4779 u8 8),(R Z7775 u64 64),(R u20 Z894 20)⟩,⟨Z1756,Z5501,Z1756,Z1756⟩,⟨(R u49 Z2498 49),(R Z6232 u64 64),(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3500,Z7057,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3616,(R Z7127 u64 64),(R u65 Z21 65)⟩,⟨Z988,(R (R Z4818 u8 8) u103 103),(R Z7817 u64 64),Z988⟩,⟨(R Z1813 u103 103),(R (R Z5548 u60 60) u124 124),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2523 49),(R Z6292 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3825,(R Z7313 u108 108),(R u1 Z201 1)⟩,⟨(R Z1199 u88 88),(R Z5065 u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1969,(R Z5717 u103 103),Z1969,Z1969⟩,⟨(R u120 Z2772 120),(R Z6532 u64 64),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4233,Z7536,(R Z402 u88 88)⟩,⟨Z1404,Z5177,Z1404,Z1404⟩,⟨(R Z2186 u108 108),(R (R Z5861 u60 60) u124 124),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2995 u124 124),Z6676,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z4611 u60 60) u124 124),Z7707,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1555 29),(R Z5423 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2358 109),Z6088,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3325,(R Z6867 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,Z7160,(R u1 Z42 1)⟩,⟨(R u20 Z1005 20),(R Z4840 u8 8),(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1830,Z5592,Z1830,Z1830⟩,⟨(R u113 Z2557 113),Z6380,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3874,Z7356,Z276⟩,⟨(R u93 Z1293 93),Z5101,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2001,Z5737,Z2001,Z2001⟩,⟨(R u120 Z2817 120),(R Z6567 u64 64),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4343,Z7555,(R u76 Z488 76)⟩,⟨(R u76 Z1451 76),Z5225,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2232,Z5978,Z2232,Z2232⟩,⟨Z3043,Z6734,Z3043,Z3043⟩⟩,⟨⟨Z722,Z4671,(R Z7734 u108 108),Z722⟩,⟨(R u93 Z1595 93),(R Z5456 u103 103),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2397 45),Z6136,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3382,(R Z6952 u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3716,Z7217,(R u1 Z91 1)⟩,⟨(R u24 Z1098 24),(R Z4862 u8 8),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1857,(R (R Z5644 u60 60) u124 124),Z1857,Z1857⟩,⟨(R u113 Z2604 113),Z6418,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z297,(R Z3992 u8 8),Z7385,Z297⟩,⟨Z1342,Z5125,Z1342,Z1342⟩,⟨(R u120 Z2076 120),(R Z5767 u103 103),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u120 Z2883 120),(R Z6602 u108 108),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z525,Z4463,(R Z7605 u108 108),Z525⟩,⟨(R u93 Z1491 93),Z5259,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z6014,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z3181 u64 64),(R Z6811 u108 108),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),(R (R (R Z4765 u8 8) u60 60) u124 124),(R Z7752 u108 108),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1723,(R (R Z5478 u60 60) u124 124),Z1723,Z1723⟩,⟨(R u80 Z2471 80),Z6196,(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3456,Z7011,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7265 u108 108),(R u65 Z129 65)⟩,⟨Z1146,(R (R (R Z4886 u8 8) u60 60) u124 124),Z1146,Z1146⟩,⟨Z1924,(R (R Z5677 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2713 113),Z6496,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z343,(R Z4046 u8 8),(R Z7515 u108 108),Z343⟩,⟨Z1363,Z5147,Z1363,Z1363⟩,⟨Z2150,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2150,Z2150⟩,⟨Z2946,(R Z6636 u108 108),Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),Z4553,(R Z7690 u108 108),(R u76 Z548 76)⟩,⟨(R u29 Z1507 29),(R Z5287 u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u109 Z2325 109),Z6052,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3263,Z6843,Z3263,Z3263⟩⟩,⟨⟨Z928,(R Z4799 u8 8),(R Z7779 u108 108),Z928⟩,⟨Z1762,(R (R Z5518 u60 60) u124 124),Z1762,Z1762⟩,⟨(R u49 Z2505 49),Z6244,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3506,Z7084,Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37113 ok37113)
