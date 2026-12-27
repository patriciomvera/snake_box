import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1040507) (lf 8781587019075087368230) (lf 57349)) (node (lf 1677893641) (lf 8265006115321614434320) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 105564659515436) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056413) (lf 1130534363923857512) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370119) (lf 3277079) (lf 1153035862406725702) (lf 110511187370119)) (node (lf 1351717) (lf 7896071238244798824472) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119024) (lf 139650191573046) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 133056612319460) (lf 9076680864566774104072) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 96217938911371) (lf 3342673) (lf 96217938911371) (lf 96217938911371)) (node (lf 25841409253391) (lf 7527136358968959959068) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 1130517864806744072) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 9445471634152094990350) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 117108257235091) (lf 6346382602065745772560) (lf 117108257235091) (lf 117108257235091)) (node (lf 64325255864357) (lf 98967589650476) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085524113) (lf 90168208441380) (lf 123709085524113) (lf 123709085524113)) (node (lf 132507057856689) (lf 1153003976569438230) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1409359877) (lf 70927023743073) (lf 1062946276331012144) (lf 1409359877)) (node (lf 253979) (lf 116557896908816) (lf 253979) (lf 253979)) (node (lf 2056371) (lf 7527136368864564609070) (lf 2056371) (lf 2056371)) (node (lf 6241820701) (lf 1153059509825962102) (lf 6241820701) (lf 6241820701))) (node (node (lf 11476787339) (lf 3162407) (lf 9076861061328427384936) (lf 11476787339)) (node (lf 1324114369164140550) (lf 6420178592157042720796) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1026937276696404100) (lf 117660629778496) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16443613413) (lf 9003074032256896827400) (lf 16443613413) (lf 16443613413))) (node (node (lf 3288473615) (lf 3260777) (lf 3288473615) (lf 3288473615)) (node (lf 131403384938639) (lf 9371900838335818137628) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 1130531059214909452) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826572574767) (lf 7231862348601457147924) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7822230218758660702340) (lf 7526983229984559317008) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9002857885867424759972) (lf 100067638165556) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 7852433429) (lf 1130533259983028262) (lf 7852433429) (lf 7852433429)) (node (lf 16443662547) (lf 7231916400593078714404) (lf 16443662547) (lf 16443662547)))) (node (node (node (lf 11074183301) (lf 3187075) (lf 8560172056890246201400) (lf 11074183301)) (node (lf 2080563215) (lf 86871619387416) (lf 2080563215) (lf 2080563215)) (node (lf 12684992669) (lf 7822284277342989189172) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 7674521149379438624776) (lf 17114603743) (lf 17114603743))) (node (node (lf 86321394720901) (lf 3424567) (lf 86321394720901) (lf 86321394720901)) (node (lf 15772016811) (lf 116558702215196) (lf 15772016811) (lf 15772016811)) (node (lf 4899528713) (lf 123158724870216) (lf 4899528713) (lf 4899528713)) (node (lf 7986798631) (lf 7674584201973245181964) (lf 7986798631) (lf 7986798631))) (node (node (lf 97316511015049) (lf 3178869) (lf 97316511015049) (lf 97316511015049)) (node (lf 62126769446957) (lf 8264916051025648255006) (lf 62126769446957) (lf 62126769446957)) (node (lf 53331750395977) (lf 1153059502846640142) (lf 53331750395977) (lf 53331750395977)) (node (lf 9372026984762366017710) (lf 8560172037099036901396) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 100615985504407) (lf 123154966773776) (lf 100615985504407) (lf 100615985504407)) (node (lf 105015777091751) (lf 116561655005256) (lf 105015777091751) (lf 105015777091751)) (node (lf 5839052823) (lf 138001057890360) (lf 5839052823) (lf 5839052823)) (node (lf 2023543) (lf 9076626836764408348708) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 936856480001867844) (lf 10134560903)) (node (lf 6509813777) (lf 123155503644696) (lf 6509813777) (lf 6509813777)) (node (lf 17114325175) (lf 9371909858729212428340) (lf 17114325175) (lf 17114325175)) (node (lf 140752589668572) (lf 8781442887394336833544) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 1171471) (lf 3227973) (lf 1171471) (lf 1171471)) (node (lf 103915728511117) (lf 6715398554930970476572) (lf 103915728511117) (lf 103915728511117)) (node (lf 127557309112516) (lf 131956428636256) (lf 127557309112516) (lf 127557309112516)) (node (lf 16175145191) (lf 1152998479011299340) (lf 16175145191) (lf 16175145191))) (node (node (lf 14161191059) (lf 3441023) (lf 14161191059) (lf 14161191059)) (node (lf 864788446912544912) (lf 9371810767442782191646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206733) (lf 1130500273559961622) (lf 15101206733) (lf 15101206733)) (node (lf 70926084153425) (lf 9076536757075279380502) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 7896026205551489900678) (lf 8855220860888101011472) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076653868811560468630) (lf 2080894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5839069209) (lf 138002668585030) (lf 5839069209) (lf 5839069209)) (node (lf 16577896681) (lf 9002947946860493013028) (lf 16577896681) (lf 16577896681))))) (node (node (node (node (lf 155655) (lf 2089087) (lf 828759093157494832) (lf 155655)) (node (lf 466969) (lf 7527172381168909221904) (lf 466969) (lf 466969)) (node (lf 864792845495992472) (lf 9371846803936382615596) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1826971) (lf 1130534364192292972) (lf 1826971) (lf 1826971))) (node (node (lf 110511187435657) (lf 3473693) (lf 1153049056546455622) (lf 110511187435657)) (node (lf 1315106070263537668) (lf 7896107267041817853976) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 11953940565911115726917) (lf 109964048269376) (lf 11953940565911115726917) (lf 11953940565911115726917)) (node (lf 7047258181) (lf 1062924286098456584) (lf 7047258181) (lf 7047258181))) (node (node (lf 10671480967) (lf 3277145) (lf 10671480967) (lf 10671480967)) (node (lf 131403519221931) (lf 105563585773596) (lf 131403519221931) (lf 131403519221931)) (node (lf 100344827939109294114947084) (lf 1130534357481406472) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 132507057873101) (lf 9445561706144642564110) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 86321931657349) (lf 7379400270195359711248) (lf 86321931657349) (lf 86321931657349)) (node (lf 101716973740181) (lf 112161729380396) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839167571) (lf 1130531060825522212) (lf 5839167571) (lf 5839167571)) (node (lf 141303419314385) (lf 9076861016248450646038) (lf 141303419314385) (lf 141303419314385)))) (node (node (node (lf 2483134469) (lf 1729453183866896480) (lf 1153018270220599344) (lf 2483134469)) (node (lf 1269899) (lf 123154966773776) (lf 1269899) (lf 1269899)) (node (lf 1548349) (lf 105564793733166) (lf 1548349) (lf 1548349)) (node (lf 15101304989) (lf 7231754255613330292744) (lf 15101304989) (lf 15101304989))) (node (node (lf 24740957921293) (lf 3309863) (lf 9445840980998586548332) (lf 24740957921293)) (node (lf 100067236438150) (lf 7822131141761518780444) (lf 100067236438150) (lf 100067236438150)) (node (lf 1468229558448218118) (lf 9372026958916594040896) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443547813) (lf 9445831918823750402056) (lf 16443547813) (lf 16443547813))) (node (node (lf 26939175837705) (lf 3244397) (lf 26939175837705) (lf 26939175837705)) (node (lf 8781442908838841073806) (lf 123155772080156) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027415695) (lf 1153059502712422412) (lf 14027415695) (lf 14027415695)) (node (lf 16175194347) (lf 8707601874500905631764) (lf 16175194347) (lf 16175194347))) (node (node (lf 47830836387863) (lf 8855148803294062952464) (lf 47830836387863) (lf 47830836387863)) (node (lf 9002857885867424645268) (lf 123157382692916) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470319253) (lf 1153059504457252902) (lf 134704470319253) (lf 134704470319253)) (node (lf 9224480056519836713138) (lf 8707655926492527198244) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1105927) (lf 3260675) (lf 936849882932101176) (lf 1105927)) (node (lf 999886538786652302) (lf 7822131139562495524888) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523358271) (lf 105565196386356) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 7231862342004387381256) (lf 14967038111) (lf 14967038111))) (node (node (lf 112710479126669) (lf 3309881) (lf 112710479126669) (lf 112710479126669)) (node (lf 59926672416805) (lf 1277980) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120437257) (lf 139651399532616) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 7231916387398939181068) (lf 15638257831) (lf 15638257831))) (node (node (lf 114908697043081) (lf 3211639) (lf 114908697043081) (lf 114908697043081)) (node (lf 11216124835161333678096) (lf 8264952079822667284510) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843418129) (lf 1130500273425743892) (lf 62127843418129) (lf 62127843418129)) (node (lf 62129856946257) (lf 9076861015148939018260) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 118209782161559) (lf 6420241635954756255760) (lf 118209782161559) (lf 118209782161559)) (node (lf 135802102669479) (lf 1638472) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804653068439) (lf 1130537659237564472) (lf 135804653068439) (lf 135804653068439)) (node (lf 13798700558169410289718) (lf 8707745998485074772004) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 11208417415) (lf 3244301) (lf 1107993268392083524) (lf 11208417415)) (node (lf 6509797401) (lf 7527046284777389129752) (lf 6509797401) (lf 6509797401)) (node (lf 9371810785588483047582) (lf 7822284278442500816950) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 843877) (lf 7231952413996934955016) (lf 843877) (lf 843877))) (node (node (lf 9961448974183116652550) (lf 3162439) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 130303739076749) (lf 95667980976156) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557309112456) (lf 138005219033115) (lf 127557309112456) (lf 127557309112456)) (node (lf 15638241481) (lf 6789077437138304417806) (lf 15638241481) (lf 15638241481))) (node (node (lf 1220629) (lf 3211649) (lf 1220629) (lf 1220629)) (node (lf 1080969475564880016) (lf 8855337962174994251806) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 16174948553) (lf 1130517865746268182) (lf 16174948553) (lf 16174948553)) (node (lf 111225898279995991998988336) (lf 792716002487304214) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 13745439023113) (lf 8264952072126085890064) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737953558553) (lf 95669054717996) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510157849) (lf 138004682096710) (lf 6510157849) (lf 6510157849)) (node (lf 16577798329) (lf 9003056033251550101540) (lf 16577798329) (lf 16577798329))))) (node (node (node (node (lf 1138821) (lf 115457101795695841518534718) (lf 882802288686039088) (lf 1138821)) (node (lf 101715094462601) (lf 8855337954478412857360) (lf 101715094462601) (lf 101715094462601)) (node (lf 1548467) (lf 9371909854331165917228) (lf 1548467) (lf 1548467)) (node (lf 2056395) (lf 1108015258960576620) (lf 2056395) (lf 2056395))) (node (node (lf 900803497552822404) (lf 3211553) (lf 1153052355081388102) (lf 900803497552822404)) (node (lf 98967590576260) (lf 8265096191712208519192) (lf 98967590576260) (lf 98967590576260)) (node (lf 11953940565911115702276) (lf 9371864829330008408128) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 7315693605) (lf 1152996279988043784) (lf 7315693605) (lf 7315693605))) (node (node (lf 1187857) (lf 3490139) (lf 1187857) (lf 1187857)) (node (lf 105015240155279) (lf 8265042150715703230492) (lf 105015240155279) (lf 105015240155279)) (node (lf 130306155323589) (lf 1130484879725854732) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057627309) (lf 1152999578522927118) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 8264843985735028801552) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916265447589) (lf 131952938975276) (lf 103916265447589) (lf 103916265447589)) (node (lf 16309215443) (lf 1130538757407031332) (lf 16309215443) (lf 16309215443)) (node (lf 9445818464107210014896) (lf 7231871364596804927524) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 4630814725) (lf 141304358904001) (lf 9002947953457562779696) (lf 4630814725)) (node (lf 103914386137229) (lf 85772107743256) (lf 103914386137229) (lf 103914386137229)) (node (lf 4094074925) (lf 8855392014166615818286) (lf 4094074925) (lf 4094074925)) (node (lf 1008927826794610844) (lf 7674485120582419595272) (lf 1008927826794610844) (lf 1008927826794610844))) (node (node (lf 80999653353768227677749252) (lf 3457325) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1035927981531652230) (lf 86871887822876) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120453701) (lf 112163608428616) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449944167) (lf 6051207673089068548108) (lf 7449944167) (lf 7449944167))) (node (node (lf 44533509398541) (lf 3244399) (lf 44533509398541) (lf 44533509398541)) (node (lf 1450033) (lf 94568603549726) (lf 1450033) (lf 1450033)) (node (lf 16040845455) (lf 1130494775464869902) (lf 16040845455) (lf 16040845455)) (node (lf 132507192058031) (lf 7674638249566820237332) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 95667175669776) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 65424767508503) (lf 117659958689846) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364932) (lf 1130517867491098672) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724904574675183108148) (lf 9445525689442251440164) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 4764803079) (lf 3326211) (lf 1107986671322316856) (lf 4764803079)) (node (lf 2080612377) (lf 94568200896536) (lf 2080612377) (lf 2080612377)) (node (lf 8523341871) (lf 109963242962996) (lf 8523341871) (lf 8523341871)) (node (lf 1843297) (lf 9445471630853560107016) (lf 1843297) (lf 1843297))) (node (node (lf 112711552835717) (lf 3506491) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390292645) (lf 7084324429206577840156) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 123158993305676) (lf 7047094345) (lf 7047094345)) (node (lf 1108016365787996326) (lf 7231952416195958210572) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 936828446616682632) (lf 3342711) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 132503030849709) (lf 100066161770526) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192721) (lf 1130517865612050452) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129856913457) (lf 6789140491931134230550) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100615985488007) (lf 7527046280379342618640) (lf 100615985488007) (lf 100615985488007)) (node (lf 135801968418967) (lf 123159530176596) (lf 135801968418967) (lf 135801968418967)) (node (lf 135254360342678) (lf 1130517868833275972) (lf 135254360342678) (lf 135254360342678)) (node (lf 17114783975) (lf 936838887815823396) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 9739988966106397196292) (lf 3244303) (lf 9445669822222513602628) (lf 9739988966106397196292)) (node (lf 4362280977) (lf 95667712540696) (lf 4362280977) (lf 4362280977)) (node (lf 8657575993) (lf 8855337975369133785142) (lf 8657575993) (lf 8657575993)) (node (lf 942187) (lf 8707691939896383438856) (lf 942187) (lf 942187))) (node (node (lf 96216999387275) (lf 3293511) (lf 96216999387275) (lf 96216999387275)) (node (lf 8707655931444491223180) (lf 7822230220953321111580) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1130485978969063432) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 7231862345302922264590) (lf 7449976939) (lf 7449976939))) (node (node (lf 46732801155093) (lf 7084234350616960499728) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 112160789856286) (lf 12148170899) (lf 12148170899)) (node (lf 16174948497) (lf 1153059503383511062) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363561) (lf 8560117995003019984918) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 3825410071) (lf 7527091316375616405520) (lf 3825410071) (lf 3825410071)) (node (lf 1405158271937331224) (lf 7896017206044386557996) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 1549291054011318296) (lf 1130531063778312272) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 17248886969) (lf 9076870031144286797860) (lf 17248886969) (lf 17248886969))))) (node (node (node (node (lf 1204363) (lf 9445881521099733975230) (lf 9002893910262034235440) (lf 1204363)) (node (lf 101165338640532) (lf 7896125277042280857616) (lf 101165338640532) (lf 101165338640532)) (node (lf 1564843) (lf 7084369475098456277038) (lf 1564843) (lf 1564843)) (node (lf 6510321749) (lf 1130538762373087342) (lf 6510321749) (lf 6510321749))) (node (node (lf 1006739467) (lf 3227941) (lf 9003074071839315427408) (lf 1006739467)) (node (lf 1026919682631049348) (lf 131951596797976) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289221) (lf 116561118134336) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 8707908112678497615880) (lf 15906709733) (lf 15906709733))) (node (node (lf 44531361898509) (lf 3195235) (lf 44531361898509) (lf 44531361898509)) (node (lf 131403384971431) (lf 8855355975473992138780) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 1130504670935449612) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080994218401956012) (lf 6789077440436839301140) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 117110136348821) (lf 86871082516496) (lf 117110136348821) (lf 117110136348821)) (node (lf 134702591025301) (lf 105564793733166) (lf 134702591025301) (lf 134702591025301)) (node (lf 1744981) (lf 1130511269750145062) (lf 1744981) (lf 1744981)) (node (lf 9445818463007429755056) (lf 8707610890496253411364) (lf 9445818463007429755056) (lf 9445818463007429755056)))) (node (node (node (lf 13221568645) (lf 17248821441) (lf 9445804919216218685488) (lf 13221568645)) (node (lf 990895282651873428) (lf 7526974227183351070744) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12953559213) (lf 131953073193006) (lf 12953559213) (lf 12953559213)) (node (lf 8523604055) (lf 666607516339306504) (lf 8523604055) (lf 8523604055))) (node (node (lf 95117487743115) (lf 3211569) (lf 95117487743115) (lf 95117487743115)) (node (lf 11745468587) (lf 98966515908636) (lf 11745468587) (lf 11745468587)) (node (lf 5436416071) (lf 116561655005256) (lf 5436416071) (lf 5436416071)) (node (lf 7986864231) (lf 6493992581253686394892) (lf 7986864231) (lf 7986864231))) (node (node (lf 5436219409) (lf 3375473) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622097) (lf 109961766567966) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071978771065159822) (lf 137998239318030) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16040943791) (lf 7674674278363839266836) (lf 16040943791) (lf 16040943791))) (node (node (lf 87421443301523) (lf 109960827043856) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407757334) (lf 123158187999296) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653250196) (lf 1130537658700693552) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16443547861) (lf 8560118002699601379364) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 2617434119) (lf 3178761) (lf 9076861034940148318264) (lf 2617434119)) (node (lf 2080579601) (lf 109961363914776) (lf 2080579601) (lf 2080579601)) (node (lf 12953575583) (lf 8265096207105371308084) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490641) (lf 792708305905909768) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 7527046280383705464964) (lf 3522881) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 7895981168451274506268) (lf 130303739125901) (lf 130303739125901)) (node (lf 128107132035269) (lf 131955623329876) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 882782497476739084) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1204243) (lf 3416479) (lf 1204243) (lf 1204243)) (node (lf 106114751766673) (lf 7822284265248361283614) (lf 106114751766673) (lf 106114751766673)) (node (lf 12396716473473078755344) (lf 1130538756333289492) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129722695729) (lf 8560027923010472411158) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 6715326495144419672198) (lf 6715398548333900709904) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651925158) (lf 131955757547606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167561) (lf 1130537660042870852) (lf 5839167561) (lf 5839167561)) (node (lf 16577781943) (lf 1153011673150832676) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9740205143287027277830) (lf 3195157) (lf 9445795923012080205892) (lf 9740205143287027277830)) (node (lf 10625612833327407104016) (lf 98966247473176) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 869299194305118384) (lf 8265105215404137693238) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1990885) (lf 7674728314962298044424) (lf 1990885) (lf 1990885))) (node (node (lf 9731956871) (lf 3178833) (lf 9731956871) (lf 9731956871)) (node (lf 1433647) (lf 7822239228152575868956) (lf 1433647) (lf 1433647)) (node (lf 1679437) (lf 1130504670667014152) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 8707601871202370748430) (lf 16040943787) (lf 16040943787))) (node (node (lf 83418980840614172431630340) (lf 8264825971336519286800) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1089971177462849682) (lf 123155906297886) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 132506252353741) (lf 1130504672546062372) (lf 132506252353741) (lf 132506252353741)) (node (lf 141303419363505) (lf 9076680872263355498518) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 3825410071) (lf 100065222246416) (lf 3825410071) (lf 3825410071)) (node (lf 12416639157) (lf 100067101294636) (lf 12416639157) (lf 12416639157)) (node (lf 104576584825608356753915930) (lf 1130538760359821392) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 135256306679992) (lf 9445615762534310641702) (lf 135256306679992) (lf 135256306679992)))))) (node (node (node (node (node (lf 90117) (lf 2089211) (lf 9445669805729839185958) (lf 90117)) (node (lf 3825410069) (lf 8855301925681393827856) (lf 3825410069) (lf 3825410069)) (node (lf 12953526453) (lf 7527172396562072010796) (lf 12953526453) (lf 12953526453)) (node (lf 1827027) (lf 1130537662458789992) (lf 1827027) (lf 1827027))) (node (node (lf 84122371432581) (lf 3326231) (lf 1062977062656868422) (lf 84122371432581)) (node (lf 1315079681447600132) (lf 8265006119719660945432) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 1153027620096901296) (lf 7822320312737077985344) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 1876069) (lf 9445615746041636225032) (lf 1876069) (lf 1876069))) (node (node (lf 10671480971) (lf 3178841) (lf 10671480971) (lf 10671480971)) (node (lf 61026049777679) (lf 7822284264148849655836) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388872717) (lf 1044920334828765192) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930162339885) (lf 7674593210272011567118) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 99516339626131) (lf 6420169578360718196752) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864341) (lf 100067101294636) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178546321) (lf 137999715713060) (lf 132505178546321) (lf 132505178546321)) (node (lf 141303419347153) (lf 9445669796933746163734) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 2483101701) (lf 70927023743041) (lf 1071953475719970864) (lf 2483101701)) (node (lf 1286299) (lf 9371900831738748370960) (lf 1286299) (lf 1286299)) (node (lf 2056363) (lf 7822284274044454305838) (lf 2056363) (lf 2056363)) (node (lf 6241755165) (lf 6051162634893771505672) (lf 6241755165) (lf 6241755165))) (node (node (lf 7453250302387237781643) (lf 3211559) (lf 9076870070726705397868) (lf 7453250302387237781643)) (node (lf 10847144912193109417990) (lf 7084261378811794538524) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1026937276964839556) (lf 9371909865326282195008) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676933) (lf 9076861008551869251592) (lf 15906676933) (lf 15906676933))) (node (node (lf 5435957263) (lf 3309929) (lf 5435957263) (lf 5435957263)) (node (lf 131404458745999) (lf 8855401011470265925660) (lf 131404458745999) (lf 131404458745999)) (node (lf 8707854107422429315212) (lf 1130533258238197772) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324271) (lf 738671707447132180) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 7822230220957683957892) (lf 7822131135164449013776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9002857885867424759956) (lf 105565196386356) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135043605) (lf 1130534359494672422) (lf 64327135043605) (lf 64327135043605)) (node (lf 16443662515) (lf 792723699068698660) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 13221666949) (lf 3195139) (lf 8707746009480191049784) (lf 13221666949)) (node (lf 86441664369572064459407374) (lf 6346391613663047041048) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 864795044384964764) (lf 7896071253637961613364) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321375) (lf 9445408580458776805384) (lf 15101321375) (lf 15101321375))) (node (node (lf 95117487743109) (lf 3178809) (lf 95117487743109) (lf 95117487743109)) (node (lf 1053937981860438154) (lf 117658213859356) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 57729259986953) (lf 9371954905720602493000) (lf 57729259986953) (lf 57729259986953)) (node (lf 6912794663) (lf 8560027917512914272268) (lf 6912794663) (lf 6912794663))) (node (node (lf 114908697059465) (lf 3195253) (lf 114908697059465) (lf 114908697059465)) (node (lf 62125695672337) (lf 8855211861385427648542) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843418185) (lf 1130485979774369812) (lf 62127843418185) (lf 62127843418185)) (node (lf 1974385) (lf 1044916484390305812) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 131951059927056) (lf 118208171548823) (lf 118208171548823)) (node (lf 105015777091735) (lf 117661166649416) (lf 105015777091735) (lf 105015777091735)) (node (lf 7986667543) (lf 1130517868027969592) (lf 7986667543) (lf 7986667543)) (node (lf 69826975260727) (lf 9445561718239270469668) (lf 69826975260727) (lf 69826975260727)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 1044942872669372484) (lf 11208302727)) (node (lf 6510092319) (lf 131951596797976) (lf 6510092319) (lf 6510092319)) (node (lf 12819226783) (lf 8855446060660679245876) (lf 12819226783) (lf 12819226783)) (node (lf 1153045214564942032) (lf 9002803816279254106120) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 25840603766799) (lf 3260741) (lf 25840603766799) (lf 25840603766799)) (node (lf 130304812916909) (lf 7379481341585722294300) (lf 130304812916909) (lf 130304812916909)) (node (lf 114362699776136) (lf 139653010145376) (lf 114362699776136) (lf 114362699776136)) (node (lf 132506789404873) (lf 9076861010750892507148) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 12013723795) (lf 3473791) (lf 12013723795) (lf 12013723795)) (node (lf 1080969475564880044) (lf 7527172388865490616350) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16174948557) (lf 1130504671606538262) (lf 16174948557) (lf 16174948557)) (node (lf 70926084153393) (lf 9445471638550141501462) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 7896026205551422750854) (lf 95667175669776) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1515577) (lf 7084333445201925619756) (lf 1515577) (lf 1515577)) (node (lf 6510256201) (lf 127553751547974) (lf 6510256201) (lf 6510256201)) (node (lf 16577896633) (lf 9076734923155465437220) (lf 16577896633) (lf 16577896633))))) (node (node (node (node (lf 155659) (lf 70927023792239) (lf 7674674293757002055728) (lf 155659)) (node (lf 3825410057) (lf 7822320286348798918672) (lf 3825410057) (lf 3825410057)) (node (lf 516147) (lf 8855392013067104190508) (lf 516147) (lf 516147)) (node (lf 1728715) (lf 1130537662727225452) (lf 1728715) (lf 1728715))) (node (node (lf 684626317392527492) (lf 3490077) (lf 1099008059235991622) (lf 684626317392527492)) (node (lf 99517413499013) (lf 109961363914776) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953868503918762827780) (lf 7822338327135587500096) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 7047258149) (lf 1071931485487415304) (lf 7047258149) (lf 7047258149))) (node (node (lf 11745222791) (lf 3293529) (lf 11745222791) (lf 11745222791)) (node (lf 105015240155303) (lf 9371810766343270563868) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912724082885) (lf 1130537656016338952) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873069) (lf 882783596988366862) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 99516339658901) (lf 7526974222785304559632) (lf 99516339658901) (lf 99516339658901)) (node (lf 134702591025331) (lf 116559775957036) (lf 134702591025331) (lf 134702591025331)) (node (lf 14430150867) (lf 1130533259848810532) (lf 14430150867) (lf 14430150867)) (node (lf 141303419314353) (lf 9076897045045469675542) (lf 141303419314353) (lf 141303419314353)))) (node (node (node (lf 4630618117) (lf 17249067249) (lf 8560226095687728234544) (lf 4630618117)) (node (lf 1286173) (lf 131951059927056) (lf 1286173) (lf 1286173)) (node (lf 4362575925) (lf 7822320302841473335342) (lf 4362575925) (lf 4362575925)) (node (lf 14832804045) (lf 7674476113383164837896) (lf 14832804045) (lf 14832804045))) (node (node (lf 42333143965709) (lf 3326247) (lf 42333143965709) (lf 42333143965709)) (node (lf 126456052433063) (lf 7895918118056491204636) (lf 126456052433063) (lf 126456052433063)) (node (lf 12027736550504451858438) (lf 139650862661696) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15369543845) (lf 6051171644292049518604) (lf 15369543845) (lf 15369543845))) (node (node (lf 44531361882121) (lf 3260781) (lf 44531361882121) (lf 44531361882121)) (node (lf 8781505959783715651726) (lf 131951865233436) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14966988943) (lf 1130484879860072462) (lf 14966988943) (lf 14966988943)) (node (lf 132507192090799) (lf 9002749779680795328532) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 47832447000599) (lf 86871082516496) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499191) (lf 1474612) (lf 1499191) (lf 1499191)) (node (lf 134705007206597) (lf 1130504673351368752) (lf 134705007206597) (lf 134705007206597)) (node (lf 2007157) (lf 8781442902787499622436) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1006706695) (lf 3285391) (lf 1044936275599605816) (lf 1006706695)) (node (lf 999903581552459926) (lf 7895918115857467949080) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4228309039) (lf 9371810779537410097204) (lf 4228309039) (lf 4228309039)) (node (lf 2089183) (lf 738665110377365512) (lf 2089183) (lf 2089183))) (node (node (lf 112711552868493) (lf 3359035) (lf 112711552868493) (lf 112711552868493)) (node (lf 59926672416781) (lf 139648446742556) (lf 59926672416781) (lf 59926672416781)) (node (lf 7047028805) (lf 116561923440716) (lf 7047028805) (lf 7047028805)) (node (lf 16577847527) (lf 792710504929165324) (lf 16577847527) (lf 16577847527))) (node (node (lf 114910844559501) (lf 3252619) (lf 114910844559501) (lf 114910844559501)) (node (lf 11216124835161333661712) (lf 98966650126366) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192777) (lf 1130504671472320532) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856946225) (lf 9445831925420820168724) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 100615985488019) (lf 6641602564839673528336) (lf 100615985488019) (lf 100615985488019)) (node (lf 135802102669463) (lf 139651399532616) (lf 135802102669463) (lf 135802102669463)) (node (lf 135254830145746) (lf 1130538758749208632) (lf 135254830145746) (lf 135254830145746)) (node (lf 17114783987) (lf 9002893903664964468772) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 747680011046158471) (lf 3293453) (lf 1153029265336877124) (lf 747680011046158471)) (node (lf 4362313745) (lf 7895981166252251250712) (lf 4362313745) (lf 4362313745)) (node (lf 1581121) (lf 7896071254737473241142) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 828737102924939272) (lf 942181) (lf 942181))) (node (node (lf 9961448981879765196806) (lf 3211591) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 130304812884109) (lf 7084360458003596869660) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044949476249731208) (lf 1130480481410842632) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 16175145161) (lf 6125057700878335901710) (lf 16175145161) (lf 16175145161))) (node (node (lf 29139004465171) (lf 5756068777307456864272) (lf 29139004465171) (lf 29139004465171)) (node (lf 1080969475564863632) (lf 109961766567966) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14027399313) (lf 1130531059885998102) (lf 14027399313) (lf 14027399313)) (node (lf 132507192107241) (lf 9076590800270807924758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 31337759301653) (lf 8855247882485865283600) (lf 31337759301653) (lf 31337759301653)) (node (lf 35737953542169) (lf 7084360466799689891884) (lf 35737953542169) (lf 35737953542169)) (node (lf 1549291054145634376) (lf 138005084799046) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 17248985321) (lf 9076843009546522525732) (lf 17248985321) (lf 17248985321))))) (node (node (node (node (lf 1204357) (lf 141304358887615) (lf 7674728336952530599984) (lf 1204357)) (node (lf 101715094446217) (lf 109960827043856) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548459) (lf 139649520484396) (lf 1548459) (lf 1548459)) (node (lf 1663131) (lf 1130538762238869612) (lf 1663131) (lf 1663131))) (node (node (lf 900803498022609030) (lf 3244321) (lf 1108019656671526982) (lf 900803498022609030)) (node (lf 125356406571173) (lf 116558433779736) (lf 125356406571173) (lf 125356406571173)) (node (lf 125907840344261) (lf 7896161332227578953792) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 8560226073697495678984) (lf 7852564549) (lf 7852564549))) (node (node (lf 9346855575561) (lf 3318163) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458762415) (lf 8855337961075482624028) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912724033677) (lf 1130493675819008012) (lf 114912724033677) (lf 114912724033677)) (node (lf 1080994218402152652) (lf 8781587005880947834894) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 117110136316053) (lf 8855139796094808195088) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916265447573) (lf 1409068) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134419) (lf 1153059504323035172) (lf 14430134419) (lf 14430134419)) (node (lf 8892402629997261095088) (lf 747687702794911780) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 9463472261) (lf 141304358772929) (lf 9076734929752535203888) (lf 9463472261)) (node (lf 121506572181645) (lf 6346382606463792283672) (lf 121506572181645) (lf 121506572181645)) (node (lf 4094074909) (lf 116559910174766) (lf 4094074909) (lf 4094074909)) (node (lf 6510338135) (lf 5534689829625983565832) (lf 6510338135) (lf 6510338135))) (node (node (lf 81000833945388945089052676) (lf 3506477) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1400875) (lf 9371657643955939688476) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 9371864833728054919240) (lf 4899528773) (lf 4899528773)) (node (lf 7986815079) (lf 6493929530858903093260) (lf 7986815079) (lf 7986815079))) (node (node (lf 3288473609) (lf 3285391) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 95668115193886) (lf 35737416622125) (lf 35737416622125)) (node (lf 130856783577290) (lf 1130500273023090702) (lf 130856783577290) (lf 130856783577290)) (node (lf 17114734831) (lf 8707655917696434176020) (lf 17114734831) (lf 17114734831))) (node (node (lf 84023517546408279848181778) (lf 98965710602256) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 65424633159703) (lf 123157516910646) (lf 65424633159703) (lf 65424633159703)) (node (lf 990909030104334484) (lf 1130531061630828592) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1675403389523623988) (lf 7231952429390097743908) (lf 1675403389523623988) (lf 1675403389523623988)))) (node (node (node (lf 1543626759) (lf 3350935) (lf 1153022668267110456) (lf 1543626759)) (node (lf 2080612369) (lf 98966247473176) (lf 2080612369) (lf 2080612369)) (node (lf 8523341855) (lf 7822338320538517733428) (lf 8523341855) (lf 8523341855)) (node (lf 794705) (lf 6789149491433807593480) (lf 794705) (lf 794705))) (node (node (lf 112711552966797) (lf 3522875) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318390292621) (lf 7379472334386467536924) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436416009) (lf 131955086458956) (lf 5436416009) (lf 5436416009)) (node (lf 1908841) (lf 7674674273965792755724) (lf 1908841) (lf 1908841))) (node (node (lf 936845489248256140) (lf 3449251) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 106114751783057) (lf 9371765731446508404766) (lf 106114751783057) (lf 106114751783057)) (node (lf 12396716473473078755400) (lf 1130531059751780372) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856716849) (lf 7231862349700968775702) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118208171532423) (lf 7822194185559232315408) (lf 118208171532423) (lf 118208171532423)) (node (lf 105015642742935) (lf 131955623329876) (lf 105015642742935) (lf 105015642742935)) (node (lf 135254830145686) (lf 1130531062973005892) (lf 135254830145686) (lf 135254830145686)) (node (lf 17114783959) (lf 1044925280483328036) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 79791760533807327459983364) (lf 3260687) (lf 8707908145663846449220) (lf 79791760533807327459983364)) (node (lf 6509764625) (lf 6715425574329711493144) (lf 6509764625) (lf 6509764625)) (node (lf 96718788228421268288241712) (lf 109963377180726) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1594336947366314084) (lf 9076626821371245559816) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 9731956875) (lf 3342663) (lf 9731956875) (lf 9731956875)) (node (lf 8707709976289488486540) (lf 98966515908636) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1925323) (lf 1130493675550572552) (lf 1925323) (lf 1925323)) (node (lf 16040960235) (lf 738668408912248846) (lf 16040960235) (lf 16040960235))) (node (node (lf 46732801187861) (lf 7379382255796850196496) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 116558836432926) (lf 16308936883) (lf 16308936883)) (node (lf 123709085556937) (lf 1130494776941264932) (lf 123709085556937) (lf 123709085556937)) (node (lf 132507192074449) (lf 9076626829067826954262) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 204823) (lf 7822239221555506102288) (lf 204823) (lf 204823)) (node (lf 1405158271937314840) (lf 8855247897879028072492) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 778333) (lf 1130533262801600592) (lf 778333) (lf 778333)) (node (lf 140753999134952) (lf 7674638259462424887334) (lf 140753999134952) (lf 140753999134952))))) (node (node (node (node (lf 80273610948740) (lf 9445881521099197104318) (lf 9445615768031868780592) (lf 80273610948740)) (node (lf 101165338640520) (lf 8855355968876922372112) (lf 101165338640520) (lf 101165338640520)) (node (lf 2056383) (lf 7896026214343152943150) (lf 2056383) (lf 2056383)) (node (lf 6510321741) (lf 1153059509289091182) (lf 6510321741) (lf 6510321741))) (node (node (lf 9597722763) (lf 3260709) (lf 9076861048134287851600) (lf 9597722763)) (node (lf 1368103) (lf 139648178307096) (lf 1368103) (lf 1368103)) (node (lf 1026937276964864197) (lf 9371900858127027437632) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 16443580645) (lf 8781695088973470040072) (lf 16443580645) (lf 16443580645))) (node (node (lf 1140973577) (lf 3178857) (lf 1140973577) (lf 1140973577)) (node (lf 131403384971407) (lf 112160655638556) (lf 131403384971407) (lf 131403384971407)) (node (lf 8707854109071898132676) (lf 1130511268005314572) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 6125057704176870785044) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 6641530511650192507012) (lf 6346391609265000529936) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103915996881045) (lf 109962840309806) (lf 103915996881045) (lf 103915996881045)) (node (lf 5704933445) (lf 137999849930790) (lf 5704933445) (lf 5704933445)) (node (lf 1990771) (lf 9076545771971115532324) (lf 1990771) (lf 1990771)))) (node (node (node (lf 10000375941) (lf 141303419248833) (lf 9445840948013237714992) (lf 10000375941)) (node (lf 990895282651873420) (lf 7822122132363240767512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12953559197) (lf 139649654702126) (lf 12953559197) (lf 12953559197)) (node (lf 8523603999) (lf 8559955857719852957704) (lf 8523603999) (lf 8523603999))) (node (node (lf 112709673787531) (lf 3244337) (lf 112709673787531) (lf 112709673787531)) (node (lf 11611234443) (lf 105563585773596) (lf 11611234443) (lf 11611234443)) (node (lf 57729796874311) (lf 8265105225299742343240) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927751) (lf 6789140486433576091660) (lf 7449927751) (lf 7449927751))) (node (node (lf 79724190736521) (lf 3408241) (lf 79724190736521) (lf 79724190736521)) (node (lf 62126769446959) (lf 123155906297886) (lf 62126769446959) (lf 62126769446959)) (node (lf 130856783577230) (lf 1130531059349127182) (lf 130856783577230) (lf 130856783577230)) (node (lf 17114718439) (lf 8560117993903508357140) (lf 17114718439) (lf 17114718439))) (node (node (lf 100615582834835) (lf 112159850332176) (lf 100615582834835) (lf 100615582834835)) (node (lf 101717107957927) (lf 131954281152576) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1130538758212337712) (lf 1761367) (lf 1761367)) (node (lf 16443547829) (lf 8707691955289546227748) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 4764917767) (lf 3211529) (lf 9445795916415010439224) (lf 4764917767)) (node (lf 4362330137) (lf 112160387203096) (lf 4362330137) (lf 4362330137)) (node (lf 17114341567) (lf 116560312827956) (lf 17114341567) (lf 17114341567)) (node (lf 141302345474257) (lf 7674638242969750470664) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 7527046286980976582794) (lf 3547567) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 103915728511141) (lf 8264916049926136627228) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912455598217) (lf 139652204838996) (lf 114912455598217) (lf 114912455598217)) (node (lf 1621353597059760200) (lf 8560172032700990390284) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (node (lf 132504104607917) (lf 8265006123018195828766) (lf 132504104607917) (lf 132504104607917)) (node (lf 12396716473473078722576) (lf 1153059503249293332) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 70926084186193) (lf 8707601875600417259542) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7895918115861830975622) (lf 7084333429808762830864) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925142) (lf 1753174) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839167513) (lf 1130538759554515012) (lf 5839167513) (lf 5839167513)) (node (lf 16577650871) (lf 8560226089090658467876) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 9740205143287027277828) (lf 3277077) (lf 9445804930211334963268) (lf 9740205143287027277828)) (node (lf 10625756948515482959888) (lf 7896026202248525037592) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 9445602264933595545776) (lf 8855401025763917086774) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1925351) (lf 8560172030501967134728) (lf 1925351) (lf 1925351))) (node (node (lf 96217938927759) (lf 3211601) (lf 96217938927759) (lf 96217938927759)) (node (lf 26941189316623) (lf 100066027552796) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388921925) (lf 1130511267736879112) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234301610) (lf 8781388847497343172622) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83418980840616371656237060) (lf 83572547584016) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1482805) (lf 131951999451166) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 1130511269615927332) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507191877809) (lf 9445615753738217619478) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1677893641) (lf 7379562399781945344016) (lf 1677893641) (lf 1677893641)) (node (lf 106115288719513) (lf 7822284272944942678060) (lf 106115288719513) (lf 106115288719513)) (node (lf 1827037) (lf 1153035864219058256) (lf 1827037) (lf 1827037)) (node (lf 140753999036600) (lf 936839987327451174) (lf 140753999036600) (lf 140753999036600)))))) (node (node (node (node (node (lf 155653) (lf 2056435) (lf 9076861025044543668262) (lf 155653)) (node (lf 3825410057) (lf 105562780467216) (lf 3825410057) (lf 3825410057)) (node (lf 12416622745) (lf 7896107278036934131756) (lf 12416622745) (lf 12416622745)) (node (lf 1827019) (lf 1130538761970434152) (lf 1827019) (lf 1827019))) (node (node (lf 110510650499205) (lf 3375389) (lf 1071984262045827142) (lf 110510650499205)) (node (lf 1315106070263595045) (lf 105563317338136) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 1613893) (lf 7896107289032050409536) (lf 1613893) (lf 1613893)) (node (lf 7315726437) (lf 936823494653034504) (lf 7315726437) (lf 7315726437))) (node (node (lf 11745222795) (lf 3211609) (lf 11745222795) (lf 11745222795)) (node (lf 91277957943850287122169870) (lf 8265006121918684200988) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162573) (lf 1130531058946473992) (lf 59928820162573) (lf 59928820162573)) (node (lf 13429734148749317144652) (lf 7674638246268285353998) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 117108525670547) (lf 6715317483540607893520) (lf 117108525670547) (lf 117108525670547)) (node (lf 64324987297813) (lf 105564659515436) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353681) (lf 936838892849070116) (lf 132506252353681) (lf 132506252353681)) (node (lf 141303419347121) (lf 9076843001849941131286) (lf 141303419347121) (lf 141303419347121)))) (node (node (node (lf 4630585349) (lf 70927023611969) (lf 1098975073886847024) (lf 4630585349)) (node (lf 1302683) (lf 8855401004873196158992) (lf 1302683) (lf 1302683)) (node (lf 2056347) (lf 7896071250339426730030) (lf 2056347) (lf 2056347)) (node (lf 15101305045) (lf 6493884492663606050824) (lf 15101305045) (lf 15101305045))) (node (node (lf 1155085) (lf 3227943) (lf 9076897092324469669996) (lf 1155085)) (node (lf 100617059360903) (lf 7379409283991684235292) (lf 100617059360903) (lf 100617059360903)) (node (lf 1468229559387750471) (lf 123158187999296) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15906676901) (lf 9445795890026731372552) (lf 15906676901) (lf 15906676901))) (node (node (lf 44533509398543) (lf 3342697) (lf 44533509398543) (lf 44533509398543)) (node (lf 7010555477762724118670) (lf 117658213859356) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 8707854109071898083468) (lf 1130534357749841932) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 13503521126143666995246) (lf 7674584206371291693076) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 7822230220957885309060) (lf 7895918111459421437968) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002839869819446395028) (lf 109963242962996) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 1130537658029604902) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880243) (lf 7674638258362913259556) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 9002893914660080746552) (lf 13221798021)) (node (lf 105014031999119) (lf 7084261376612771282968) (lf 105014031999119) (lf 105014031999119)) (node (lf 1564735) (lf 8265006135112823734324) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 6493992579054663139336) (lf 1827031) (lf 1827031))) (node (node (lf 112709673787525) (lf 3211577) (lf 112709673787525) (lf 112709673787525)) (node (lf 1417261) (lf 123155772080156) (lf 1417261) (lf 1417261)) (node (lf 5436416069) (lf 131954818023496) (lf 5436416069) (lf 5436416069)) (node (lf 16040927463) (lf 8781388846397831544844) (lf 16040927463) (lf 16040927463))) (node (node (lf 114910844559503) (lf 3277173) (lf 114910844559503) (lf 114910844559503)) (node (lf 62126769446929) (lf 94568603549726) (lf 62126769446929) (lf 62126769446929)) (node (lf 62128917192781) (lf 1130493676355878932) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856946281) (lf 1107966880113016852) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 100615582834823) (lf 1179664) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802505339063) (lf 123158724870216) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1130531062167699512) (lf 65426780905495) (lf 65426780905495)) (node (lf 69826975031351) (lf 882795691616272420) (lf 69826975031351) (lf 69826975031351)))) (node (node (node (lf 10134610055) (lf 3178765) (lf 1062957271447289924) (lf 10134610055)) (node (lf 1946361873) (lf 1245208) (lf 1946361873) (lf 1946361873)) (node (lf 17114325167) (lf 131953475846196) (lf 17114325167) (lf 17114325167)) (node (lf 140752589668560) (lf 9076590792574226530312) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 81604190059559036492267526) (lf 3293509) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 130304007577741) (lf 7527055294175667142684) (lf 130304007577741) (lf 130304007577741)) (node (lf 1044949476249731208) (lf 139654083887216) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15638257865) (lf 6051198666989325418510) (lf 15638257865) (lf 15638257865))) (node (node (lf 14161207443) (lf 3506559) (lf 14161207443) (lf 14161207443)) (node (lf 1080961229026328720) (lf 7896107270340352737310) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027432081) (lf 1130511268676403222) (lf 14027432081) (lf 14027432081)) (node (lf 62129454063665) (lf 6789149499130388987926) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1253401) (lf 7084360451406527102992) (lf 1253401) (lf 1253401)) (node (lf 35737953558581) (lf 7379481350381815316524) (lf 35737953558581) (lf 35737953558581)) (node (lf 6510256153) (lf 138004279394374) (lf 6510256153) (lf 6510256153)) (node (lf 17249001705) (lf 9445669804630327558180) (lf 17249001705) (lf 17249001705))))) (node (node (node (node (lf 1161938600137375748) (lf 115457138711704186634616894) (lf 9002839867066505691184) (lf 1161938600137375748)) (node (lf 84122774184073) (lf 7896107262643771342864) (lf 84122774184073) (lf 84122774184073)) (node (lf 94905178124558540946620442) (lf 116559775957036) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 2056403) (lf 1108015258624950299) (lf 2056403) (lf 2056403))) (node (node (lf 7379382255801213173892) (lf 3490079) (lf 1108015258624950342) (lf 7379382255801213173892)) (node (lf 125906229502117) (lf 7822338305145354944536) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940561512800755716) (lf 7896125303430559924288) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852630117) (lf 1098953083654291464) (lf 7852630117) (lf 7852630117))) (node (node (lf 11745353871) (lf 3342681) (lf 11745353871) (lf 11745353871)) (node (lf 97318524477583) (lf 7822320292945868685340) (lf 97318524477583) (lf 97318524477583)) (node (lf 114912724082829) (lf 1130538755527983112) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057823949) (lf 8560172033800502018062) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108525703317) (lf 7822122127965194256400) (lf 117108525703317) (lf 117108525703317)) (node (lf 134702322573477) (lf 117659287601196) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309199059) (lf 1130534359360454692) (lf 16309199059) (lf 16309199059)) (node (lf 132506789224625) (lf 6494001601647080685604) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 2483200005) (lf 17249067233) (lf 8707800048277673082928) (lf 2483200005)) (node (lf 1946329101) (lf 139647641436176) (lf 1946329101) (lf 1946329101)) (node (lf 4362575917) (lf 7896107279136445759534) (lf 4362575917) (lf 4362575917)) (node (lf 14832803997) (lf 8707493781512778776584) (lf 14832803997) (lf 14832803997))) (node (node (lf 42334217707533) (lf 3375405) (lf 42334217707533) (lf 42334217707533)) (node (lf 126455515504774) (lf 8264852999531353325596) (lf 126455515504774) (lf 126455515504774)) (node (lf 1468229559387742214) (lf 8265060189303468556360) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 9003074085041038983332) (lf 6051198665889813790732) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 3288473613) (lf 3309933) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715618958) (lf 9372026939125384740892) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040730767) (lf 738675560569667598) (lf 16040730767) (lf 16040730767)) (node (lf 140203907735783) (lf 9076536755975767752724) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47832447049751) (lf 9371657637358869921808) (lf 47832447049751) (lf 47832447049751)) (node (lf 31339772698647) (lf 105565330604086) (lf 31339772698647) (lf 31339772698647)) (node (lf 121510330671253) (lf 1130511270421233712) (lf 121510330671253) (lf 121510330671253)) (node (lf 1675403390463279188) (lf 9002803831672416895012) (lf 1675403390463279188) (lf 1675403390463279188)))) (node (node (node (lf 1543577607) (lf 3293443) (lf 1062950674377523256) (lf 1543577607)) (node (lf 999903581552459918) (lf 8264852997332330070040) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 8523341879) (lf 7822320306140008218676) (lf 8523341879) (lf 8523341879)) (node (lf 1826975) (lf 7674584199774221926408) (lf 1826975) (lf 1826975))) (node (node (lf 95118293049477) (lf 3391803) (lf 95118293049477) (lf 95118293049477)) (node (lf 59926403915789) (lf 6641602571436743295004) (lf 59926403915789) (lf 59926403915789)) (node (lf 4899512329) (lf 8265105227498765598796) (lf 4899512329) (lf 4899512329)) (node (lf 16040911015) (lf 7674638245168773726220) (lf 16040911015) (lf 16040911015))) (node (node (lf 114910844559497) (lf 3277175) (lf 114910844559497) (lf 114910844559497)) (node (lf 106114751783085) (lf 7084369466302363254814) (lf 106114751783085) (lf 106114751783085)) (node (lf 53331750363153) (lf 1130511268542185492) (lf 53331750363153) (lf 53331750363153)) (node (lf 70926084202601) (lf 6125057705276382412822) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 118208171532435) (lf 7084324422609508073488) (lf 118208171532435) (lf 118208171532435)) (node (lf 100617327796375) (lf 1671244) (lf 100617327796375) (lf 100617327796375)) (node (lf 122060220809366) (lf 1153059505665212472) (lf 122060220809366) (lf 122060220809366)) (node (lf 16577880279) (lf 9076680879959936892964) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1122313) (lf 3326221) (lf 8560226106682844512324) (lf 1122313)) (node (lf 6509797393) (lf 8264916047727113371672) (lf 6509797393) (lf 6509797393)) (node (lf 4362543153) (lf 105565330604086) (lf 4362543153) (lf 4362543153)) (node (lf 876647) (lf 7674674271766769500168) (lf 876647) (lf 876647))) (node (node (lf 9961448981879698046982) (lf 3227975) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 6936768500368374268044) (lf 7379508363183486566428) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1679563) (lf 1130481580922486792) (lf 1679563) (lf 1679563)) (node (lf 1080992019110461640) (lf 6493992582353198022670) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 29139004497941) (lf 5829855753602429288464) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691421747) (lf 9371846796239801221150) (lf 3691421747) (lf 3691421747)) (node (lf 16175079633) (lf 1130537656955863062) (lf 16175079633) (lf 16175079633)) (node (lf 141303419363565) (lf 828744799506333718) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1677910037) (lf 98965710602256) (lf 1677910037) (lf 1677910037)) (node (lf 11511056563710617616408) (lf 7379508371979579588652) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 1549285556453179416) (lf 138005219033158) (lf 1549285556453179416) (lf 1549285556453179416)) (node (lf 17248985273) (lf 9003074047650059616292) (lf 17248985273) (lf 17248985273))))) (node (node (node (node (lf 1138823) (lf 9445881521099734106334) (lf 8560172052492199690288) (lf 1138823)) (node (lf 828746454143238280) (lf 9371846788543219826704) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 2056381) (lf 7084360467899201519662) (lf 2056381) (lf 2056381)) (node (lf 9224371956932425629850) (lf 1153059509154873452) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 900803498022609028) (lf 3178789) (lf 1153055653616320582) (lf 900803498022609028)) (node (lf 125355869642884) (lf 8265105198911463276568) (lf 125355869642884) (lf 125355869642884)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564517) (lf 8707800026287440527368) (lf 7852564517) (lf 7852564517))) (node (node (lf 1140973581) (lf 3514795) (lf 1140973581) (lf 1140973581)) (node (lf 131403519221903) (lf 109961632350236) (lf 131403519221903) (lf 131403519221903)) (node (lf 130306155323533) (lf 1130494775330652172) (lf 130306155323533) (lf 130306155323533)) (node (lf 1080994218402152620) (lf 9076861011850404134926) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 99516339626117) (lf 85771570872336) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973625493) (lf 139649520484396) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309182611) (lf 1130500274633703462) (lf 16309182611) (lf 16309182611)) (node (lf 9445818464107209818288) (lf 7674593222366639472676) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 10000343173) (lf 17248952545) (lf 9445669811227397324848) (lf 10000343173)) (node (lf 846763051944411276) (lf 7084252369413516525592) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4094009373) (lf 117659421818926) (lf 4094009373) (lf 4094009373)) (node (lf 8523620447) (lf 6493920521460625080328) (lf 8523620447) (lf 8523620447))) (node (node (lf 81000834017446539126980612) (lf 3457327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154485291) (lf 94568469331996) (lf 3154485291) (lf 3154485291)) (node (lf 57729259987013) (lf 8265096218100487585864) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274567) (lf 8707538819708075819020) (lf 7047274567) (lf 7047274567))) (node (node (lf 5435957257) (lf 3309935) (lf 5435957257) (lf 5435957257)) (node (lf 26941189365777) (lf 100066161770526) (lf 26941189365777) (lf 26941189365777)) (node (lf 122059750981774) (lf 1130504671069667342) (lf 122059750981774) (lf 122059750981774)) (node (lf 16175194287) (lf 7231952420594004721684) (lf 16175194287) (lf 16175194287))) (node (node (lf 84023517546404981246148614) (lf 100065222246416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730989123407855638) (lf 109964048269376) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1098999269653364884) (lf 1130533260654116912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443662549) (lf 828752496087728164) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2617368583) (lf 3482023) (lf 8707800052675719594040) (lf 2617368583)) (node (lf 4362330141) (lf 100065759117336) (lf 4362330141) (lf 4362330141)) (node (lf 12953575607) (lf 112162266251316) (lf 12953575607) (lf 12953575607)) (node (lf 1056865) (lf 6789194527430081380360) (lf 1056865) (lf 1056865))) (node (node (lf 6346382602072256233604) (lf 3350935) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 7527046286976412385308) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874249) (lf 139651667968076) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 8707691942095406694412) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 936845489248256136) (lf 3187075) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 132504104607919) (lf 7379562407478526738462) (lf 132504104607919) (lf 132504104607919)) (node (lf 12396644407632368042000) (lf 1130533258775068692) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 70926084186217) (lf 738672806958759958) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 118209782210711) (lf 8855211853688846254096) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 1736788) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 1130533261996294212) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 17114783927) (lf 1062939679261245476) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 9740205138888510980100) (lf 3326223) (lf 9003074065242245660740) (lf 9740205138888510980100)) (node (lf 6510092313) (lf 7379508360984463310872) (lf 6510092313) (lf 6510092313)) (node (lf 141300197744817) (lf 112162400469046) (lf 141300197744817) (lf 141300197744817)) (node (lf 1892581) (lf 9445561702846107680776) (lf 1892581) (lf 1892581))) (node (node (lf 87420906365063) (lf 3391821) (lf 87420906365063) (lf 87420906365063)) (node (lf 8707709974640019669132) (lf 7379517370382741323804) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1663115) (lf 1130494775062216712) (lf 1663115) (lf 1663115)) (node (lf 15906726091) (lf 7674584203072756809742) (lf 15906726091) (lf 15906726091))) (node (node (lf 83418980732527781374738436) (lf 7822104113566684741648) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 8265105202209998159902) (lf 12282388627) (lf 12282388627)) (node (lf 132505178579145) (lf 792723704772952100) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192074417) (lf 9445561710542689075222) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 31337759301641) (lf 7896026197850478526480) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719541) (lf 98967589650476) (lf 106115288719541) (lf 106115288719541)) (node (lf 778315) (lf 1130534362313244752) (lf 778315) (lf 778315)) (node (lf 1153056760913526968) (lf 828753595599355942) (lf 1153056760913526968) (lf 1153056760913526968))))) (node (node (node (node (lf 1089541) (lf 9408965512754617893054) (lf 936845484885590064) (lf 1089541)) (node (lf 101165338624136) (lf 112159850332176) (lf 101165338624136) (lf 101165338624136)) (node (lf 1466539) (lf 100067235512366) (lf 1466539) (lf 1466539)) (node (lf 6510321693) (lf 1130538762775740532) (lf 6510321693) (lf 6510321693))) (node (node (lf 11476770955) (lf 3309861) (lf 9445795929609149972560) (lf 11476770955)) (node (lf 1324087980348203014) (lf 86871887822876) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 954875284611965060) (lf 8265105220901695832128) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 15638241477) (lf 9076842994153359736840) (lf 15638241477) (lf 15638241477))) (node (node (lf 26939175854089) (lf 3211625) (lf 26939175854089) (lf 26939175854089)) (node (lf 105015105872015) (lf 7896161312436369653788) (lf 105015105872015) (lf 105015105872015)) (node (lf 8117504253868195217548) (lf 137998105100300) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080994217999302828) (lf 6493992585651732906004) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 7822122132367603810436) (lf 6715326490739862650896) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702322458773) (lf 123156980039726) (lf 134702322458773) (lf 134702322458773)) (node (lf 7852433477) (lf 1130517866820010022) (lf 7852433477) (lf 7852433477)) (node (lf 7986913395) (lf 9445480653445977653284) (lf 7986913395) (lf 7986913395)))) (node (node (node (lf 11074117765) (lf 1157564758318907584) (lf 882806686732550200) (lf 11074117765)) (node (lf 8117414155484147122316) (lf 8264843990133075312664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12685058221) (lf 7896026217641687826484) (lf 12685058221) (lf 12685058221)) (node (lf 15101321431) (lf 9445399573259522048008) (lf 15101321431) (lf 15101321431))) (node (node (lf 95118293049483) (lf 3309873) (lf 95118293049483) (lf 95118293049483)) (node (lf 15772000427) (lf 109961632350236) (lf 15772000427) (lf 15772000427)) (node (lf 44535120453641) (lf 8855401035659521736776) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927719) (lf 7231862344203410636812) (lf 7449927719) (lf 7449927719))) (node (node (lf 97316511015053) (lf 3457393) (lf 97316511015053) (lf 97316511015053)) (node (lf 62125695688721) (lf 131951999451166) (lf 62125695688721) (lf 62125695688721)) (node (lf 130856783528078) (lf 1130534357884059662) (lf 130856783528078) (lf 130856783528078)) (node (lf 16040911023) (lf 9445561709443177447444) (lf 16040911023) (lf 16040911023))) (node (node (lf 118207768879251) (lf 116557896908816) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957911) (lf 1572928) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054807) (lf 1153059505128341552) (lf 6376054807) (lf 6376054807)) (node (lf 16443416757) (lf 8781478931584518651940) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4765048839) (lf 3227913) (lf 9445804923614265196600) (lf 4765048839)) (node (lf 6509813785) (lf 116558433779736) (lf 6509813785) (lf 6509813785)) (node (lf 12819292335) (lf 8855401024664405458996) (lf 12819292335) (lf 12819292335)) (node (lf 1153045214564942032) (lf 8560081958509419560968) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 7527046286980775231620) (lf 3178821) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 97318390243469) (lf 8855211860285916020764) (lf 97318390243469) (lf 97318390243469)) (node (lf 128106595131529) (lf 131955757547606) (lf 128106595131529) (lf 128106595131529)) (node (lf 1621357445551800392) (lf 8707745985290935238668) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 10134659219) (lf 3383707) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 8855301933377975222302) (lf 132503030833297) (lf 132503030833297)) (node (lf 101553901350691461164236816) (lf 1130493676490096662) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 70926084186161) (lf 8781388851895389683734) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 7896026205551489900690) (lf 7527055287578597376016) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 9076626847213796245654) (lf 1835104) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510272585) (lf 1153029267149291588) (lf 6510272585) (lf 6510272585)) (node (lf 9372058511608756486326) (lf 8707800041680603316260) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 84122371432583) (lf 3293461) (lf 9445831951809099235396) (lf 84122371432583)) (node (lf 10625756967207314849808) (lf 7379562404179991855128) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 1153027620231151800) (lf 117659958689846) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990887) (lf 8707745983091911983112) (lf 1990887) (lf 1990887))) (node (node (lf 10671497359) (lf 3244369) (lf 10671497359) (lf 10671497359)) (node (lf 61026184060967) (lf 9371765730346996776988) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921869) (lf 85221278531592) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 9002749776382260445198) (lf 1941613) (lf 1941613))) (node (node (lf 86321931657363) (lf 5829873768000938803216) (lf 86321931657363) (lf 86321931657363)) (node (lf 29140480991253) (lf 139648580960286) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178579089) (lf 90164651393051) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347177) (lf 1044917583901933590) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 204821) (lf 7527136352371890192400) (lf 204821) (lf 204821)) (node (lf 12953526455) (lf 7896071249239915102252) (lf 12953526455) (lf 12953526455)) (node (lf 1810643) (lf 1153059507275825232) (lf 1810643) (lf 1810643)) (node (lf 140753864818872) (lf 1044926379994955814) (lf 140753864818872) (lf 140753864818872)))))) (node (node (node (node (node (lf 90119) (lf 2056427) (lf 7231952435987167510576) (lf 90119)) (node (lf 204809) (lf 9371810759746200797200) (lf 204809) (lf 204809)) (node (lf 12953526425) (lf 109962706092076) (lf 12953526425) (lf 12953526425)) (node (lf 2056415) (lf 1153059508886437992) (lf 2056415) (lf 2056415))) (node (node (lf 110511187370117) (lf 3391773) (lf 1108013059601662022) (lf 110511187370117)) (node (lf 1315106069726666756) (lf 7822320290746845429784) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 46734412161093) (lf 8265042170506912530496) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852597349) (lf 1044909887320539144) (lf 7852597349) (lf 7852597349))) (node (node (lf 96217938911367) (lf 3227993) (lf 96217938911367) (lf 96217938911367)) (node (lf 97318524510375) (lf 8855301932278463594524) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928551661581) (lf 1130533257969762312) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8707655914397899292686) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 117110136283283) (lf 7084252365015470014480) (lf 117110136283283) (lf 117110136283283)) (node (lf 101716973740197) (lf 109962706092076) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855446076609772716176) (lf 1130517866685792292) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 132507057660081) (lf 9445777883324803252246) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1409392645) (lf 70926084087873) (lf 1107982273275805744) (lf 1409392645)) (node (lf 1269907) (lf 117657408552976) (lf 1269907) (lf 1269907)) (node (lf 9224227824150015983770) (lf 8855301942174068244526) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 15101305037) (lf 6789032397843495747592) (lf 15101305037) (lf 15101305037))) (node (node (lf 42334217674763) (lf 3260711) (lf 9445831973799331790956) (lf 42334217674763)) (node (lf 127005875364007) (lf 7526983236581629083676) (lf 127005875364007) (lf 127005875364007)) (node (lf 1468220762355195910) (lf 131954281152576) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 16443547845) (lf 9445804897225986129928) (lf 16443547845) (lf 16443547845))) (node (node (lf 1140957193) (lf 3195245) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 9371909845535072895004) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730827) (lf 1130538755796418572) (lf 16040730827) (lf 16040730827)) (node (lf 140203907735787) (lf 8560027921910960783380) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1237015) (lf 8264852992934283558928) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 116560312827956) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 1130538757541249062) (lf 117112149942421) (lf 117112149942421)) (node (lf 16309182643) (lf 8560081973902582349860) (lf 16309182643) (lf 16309182643)))) (node (node (node (lf 7231862348606289805445) (lf 3227907) (lf 9445615772429915291704) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 7379409281792660979736) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 4362592303) (lf 8855301945472603127860) (lf 4362592303) (lf 4362592303)) (node (lf 17114587351) (lf 6789140484234552836104) (lf 17114587351) (lf 17114587351))) (node (node (lf 95118293082253) (lf 3277113) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055082509) (lf 131951865233436) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874309) (lf 9372026963314640552008) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 6789194529629104635916) (lf 16577798375) (lf 16577798375))) (node (node (lf 97316510998665) (lf 3162487) (lf 97316510998665) (lf 97316510998665)) (node (lf 11216124826914795126800) (lf 95668115193886) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750395921) (lf 1130494775867523092) (lf 53331750395921) (lf 53331750395921)) (node (lf 70926084202605) (lf 1153002877057810452) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 118207768879239) (lf 139647641436176) (lf 118207768879239) (lf 118207768879239)) (node (lf 101717107859607) (lf 131954818023496) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804116164759) (lf 1130533261190987832) (lf 135804116164759) (lf 135804116164759)) (node (lf 13798732086116386390102) (lf 7674728330355460833316) (lf 13798732086116386390102) (lf 13798732086116386390102)))) (node (node (node (lf 11208351879) (lf 3195149) (lf 1098986069003124804) (lf 11208351879)) (node (lf 4362313753) (lf 7379472332187444281368) (lf 4362313753) (lf 4362313753)) (node (lf 17114325151) (lf 139650057355316) (lf 17114325151) (lf 17114325151)) (node (lf 140752589652176) (lf 9445525674049088651272) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 9961376916589078724614) (lf 3342661) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 103915460010125) (lf 7822203199355556839452) (lf 103915460010125) (lf 103915460010125)) (node (lf 127556839309448) (lf 138004682096667) (lf 127556839309448) (lf 127556839309448)) (node (lf 16175145189) (lf 6051207674188580175886) (lf 16175145189) (lf 16175145189))) (node (node (lf 7748434236364146507923) (lf 3539327) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8855301943827497320592) (lf 8265042151815214858270) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101206729) (lf 137998776188950) (lf 15101206729) (lf 15101206729)) (node (lf 70926083956785) (lf 9076545764274534137878) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 1677910037) (lf 7822230214356251344912) (lf 1677910037) (lf 1677910037)) (node (lf 31339772813337) (lf 8855220876281263800364) (lf 31339772813337) (lf 31339772813337)) (node (lf 5704851481) (lf 138004547862598) (lf 5704851481) (lf 5704851481)) (node (lf 17249001657) (lf 8707908128071660404772) (lf 17249001657) (lf 17249001657))))) (node (node (node (node (lf 1106053) (lf 115457138711704186097745982) (lf 9445561724836340236336) (lf 1106053)) (node (lf 101715094462613) (lf 8265042144118633463824) (lf 101715094462613) (lf 101715094462613)) (node (lf 1564861) (lf 117659287601196) (lf 1564861) (lf 1564861)) (node (lf 1728667) (lf 1108015261108060268) (lf 1728667) (lf 1728667))) (node (node (lf 900799099506311300) (lf 3178785) (lf 1153051255569743942) (lf 900799099506311300)) (node (lf 125905692565637) (lf 8265060162915189489688) (lf 125905692565637) (lf 125905692565637)) (node (lf 11953940565910847266820) (lf 112163071557696) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 7315693637) (lf 1107960283043250184) (lf 7315693637) (lf 7315693637))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 131403519221927) (lf 7896107269240841109532) (lf 131403519221927) (lf 131403519221927)) (node (lf 121510062301381) (lf 1153059502443986952) (lf 121510062301381) (lf 121510062301381)) (node (lf 132507057823917) (lf 1044913185855422478) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 99516071190661) (lf 7895909104260166680592) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 123156845821996) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 1130537657895387172) (lf 14295916691) (lf 14295916691)) (node (lf 141303419117745) (lf 6789149506826970382372) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630683653) (lf 17249067201) (lf 8781587024572645507120) (lf 4630683653)) (node (lf 85837127663780156267462668) (lf 5829873772398985314328) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4362575901) (lf 109962840309806) (lf 4362575901) (lf 4362575901)) (node (lf 14832738461) (lf 9445363544462503018504) (lf 14832738461) (lf 14832738461))) (node (node (lf 42334217805837) (lf 3391789) (lf 42334217805837) (lf 42334217805837)) (node (lf 126456052375686) (lf 8855148809891132719132) (lf 126456052375686) (lf 126456052375686)) (node (lf 1646665) (lf 8855355999663247949896) (lf 1646665) (lf 1646665)) (node (lf 1892455) (lf 8707529812508821061644) (lf 1892455) (lf 1892455))) (node (node (lf 5435957261) (lf 3342701) (lf 5435957261) (lf 5435957261)) (node (lf 8781505959233624260750) (lf 139648446742556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040681615) (lf 1130493675953225742) (lf 16040681615) (lf 16040681615)) (node (lf 16175194343) (lf 9445471637450629873684) (lf 16175194343) (lf 16175194343))) (node (node (lf 84022336846697872777953286) (lf 94567664025616) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508519) (lf 109963377180726) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470204565) (lf 138000521019440) (lf 134704470204565) (lf 134704470204565)) (node (lf 1675403390463148084) (lf 9076590807967389319204) (lf 1675403390463148084) (lf 1675403390463148084)))) (node (node (node (lf 2617319431) (lf 3318163) (lf 1098979471933358136) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 86871619387416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 8265042163909842763828) (lf 4228243487) (lf 4228243487)) (node (lf 17114587295) (lf 8707601867903835865096) (lf 17114587295) (lf 17114587295))) (node (node (lf 112710479093893) (lf 3473723) (lf 112710479093893) (lf 112710479093893)) (node (lf 90673421238059478307651596) (lf 6715389547731715719196) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729259970569) (lf 117661435084876) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577781927) (lf 8707655913298387664908) (lf 16577781927) (lf 16577781927))) (node (node (lf 792713258540826760) (lf 3309943) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 97318524526737) (lf 7896026205547059920926) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843385361) (lf 137998641971220) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129856913489) (lf 6493992586751244533782) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118209782145171) (lf 7379472327789397770256) (lf 118209782145171) (lf 118209782145171)) (node (lf 135801968418983) (lf 117661971955796) (lf 135801968418983) (lf 135801968418983)) (node (lf 1108007568553951382) (lf 138001863196740) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880247) (lf 9445615761434799013924) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 40133852274697) (lf 3162383) (lf 8707800059272789360708) (lf 40133852274697)) (node (lf 6510092317) (lf 8264925054926368129048) (lf 6510092317) (lf 6510092317)) (node (lf 70922862534705) (lf 8265042165009354391606) (lf 70922862534705) (lf 70922862534705)) (node (lf 942183) (lf 8560117987306438590472) (lf 942183) (lf 942183))) (node (node (lf 87420906365067) (lf 3260743) (lf 87420906365067) (lf 87420906365067)) (node (lf 8707709976289488486564) (lf 7527082315773431414812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 1130484879457419272) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 6789140487533087719438) (lf 1925227) (lf 1925227))) (node (node (lf 46731190542357) (lf 83572547584016) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 8855355976573503766558) (lf 12282405043) (lf 12282405043)) (node (lf 15101206673) (lf 1130538756467507222) (lf 15101206673) (lf 15101206673)) (node (lf 132507192107217) (lf 7674674279463350894614) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1677910025) (lf 7084369458605781860368) (lf 1677910025) (lf 1677910025)) (node (lf 1405154423445291032) (lf 7822230229749414133804) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 1549291054145536024) (lf 140754333728838) (lf 1549291054145536024) (lf 1549291054145536024)) (node (lf 16443580601) (lf 9076861023945032040484) (lf 16443580601) (lf 16443580601))))) (node (node (node (node (lf 1204359) (lf 9445881521099734106302) (lf 8707746005082144538672) (lf 1204359)) (node (lf 84122707067016) (lf 7822338300747308433424) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564851) (lf 98967723868206) (lf 1564851) (lf 1564851)) (node (lf 1810525) (lf 1108016358136594459) (lf 1810525) (lf 1810525))) (node (node (lf 1138699) (lf 3195173) (lf 1153056753127964742) (lf 1138699)) (node (lf 125356406513796) (lf 117657945423896) (lf 125356406513796) (lf 125356406513796)) (node (lf 117111478853765) (lf 8855392024062220468288) (lf 117111478853765) (lf 117111478853765)) (node (lf 6778560549) (lf 9445669789237164769288) (lf 6778560549) (lf 6778560549))) (node (node (lf 26939175854093) (lf 3162467) (lf 26939175854093) (lf 26939175854093)) (node (lf 96218744414351) (lf 9371846795140289593372) (lf 96218744414351) (lf 96218744414351)) (node (lf 130306960629957) (lf 1130500272888872972) (lf 130306960629957) (lf 130306960629957)) (node (lf 8855504637150434525356) (lf 6051207677487115059220) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 117108525670533) (lf 9371648630159615164432) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025317) (lf 100067235512366) (lf 134702591025317) (lf 134702591025317)) (node (lf 1089988771796639890) (lf 1130504672680280102) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 9445818464106941382832) (lf 8560036937906308562980) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 11074084997) (lf 17248952513) (lf 9076861030542101807152) (lf 11074084997)) (node (lf 990878240020267148) (lf 7379400274593406222360) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12953559221) (lf 123156980039726) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 6789068426640514777096) (lf 6510338079) (lf 6510338079))) (node (node (lf 86321394720907) (lf 3178801) (lf 86321394720907) (lf 86321394720907)) (node (lf 7181033515) (lf 95667980976156) (lf 7181033515) (lf 7181033515)) (node (lf 40136939708425) (lf 8855392028460266979400) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274535) (lf 6125057699778824273932) (lf 7047274535) (lf 7047274535))) (node (node (lf 44533509398537) (lf 3342703) (lf 44533509398537) (lf 44533509398537)) (node (lf 62125695688749) (lf 105563719991326) (lf 62125695688749) (lf 62125695688749)) (node (lf 130855844003982) (lf 1130511268139532302) (lf 130855844003982) (lf 130855844003982)) (node (lf 17114718443) (lf 828743699994705940) (lf 17114718443) (lf 17114718443))) (node (node (lf 84023517546408279848181766) (lf 105562780467216) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93696104703966975552176150) (lf 116561118134336) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098995421161226388) (lf 1130534360165761072) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662517) (lf 7674674287159932289060) (lf 16443662517) (lf 16443662517)))) (node (node (node (lf 4764852231) (lf 3547567) (lf 9445669815625443835960) (lf 4764852231)) (node (lf 6509813789) (lf 105563317338136) (lf 6509813789) (lf 6509813789)) (node (lf 12953575599) (lf 7896161325630509187124) (lf 12953575599) (lf 12953575599)) (node (lf 8657838161) (lf 7231916385199915925512) (lf 8657838161) (lf 8657838161))) (node (node (lf 7526974222789667537028) (lf 3473729) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 7047028745) (lf 117661971955796) (lf 7047028745) (lf 7047028745)) (node (lf 1621357445551800420) (lf 9445561705045130936332) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 936845489248239752) (lf 3219847) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 132503030849681) (lf 7527136360068471586846) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226405969936) (lf 1130537656821645332) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 62129722695761) (lf 7674584207470803320854) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 118209782145159) (lf 94567664025616) (lf 118209782145159) (lf 118209782145159)) (node (lf 7010591510958326464662) (lf 123159664394326) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510272597) (lf 1130534361507938372) (lf 6510272597) (lf 6510272597)) (node (lf 16577781975) (lf 1107975676206039076) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 9740205143286557491204) (lf 3178773) (lf 9076861041537218084932) (lf 9740205143286557491204)) (node (lf 6510092305) (lf 7822230218754297856024) (lf 6510092305) (lf 6510092305)) (node (lf 141300197695665) (lf 116560447045686) (lf 141300197695665) (lf 141300197695665)) (node (lf 1925349) (lf 882780298453483528) (lf 1925349) (lf 1925349))) (node (node (lf 96216999387271) (lf 3490125) (lf 96216999387271) (lf 96216999387271)) (node (lf 8707709976289488437388) (lf 7527091322972686172188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15772246155) (lf 1130500272620437512) (lf 15772246155) (lf 15772246155)) (node (lf 16040943819) (lf 8560027918612425900046) (lf 16040943819) (lf 16040943819))) (node (node (lf 83418980840616371656237074) (lf 7895891089861657165840) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 16308953267) (lf 117658348077086) (lf 16308953267) (lf 16308953267)) (node (lf 114912724066449) (lf 1130500274499485732) (lf 114912724066449) (lf 114912724066449)) (node (lf 141303419363537) (lf 882787995034877974) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1677910025) (lf 8855256889685120040976) (lf 1677910025) (lf 1677910025)) (node (lf 101717107974297) (lf 7379517379178834346028) (lf 101717107974297) (lf 101717107974297)) (node (lf 1007691) (lf 1130537660848177232) (lf 1007691) (lf 1007691)) (node (lf 140753999134904) (lf 9445561719338782097446) (lf 140753999134904) (lf 140753999134904))))) (node (node (node (node (lf 872488965) (lf 2105473) (lf 1044931877553094704) (lf 872488965)) (node (lf 237595) (lf 9371864802941729341456) (lf 237595) (lf 237595)) (node (lf 1466523) (lf 7379562416274619760686) (lf 1466523) (lf 1466523)) (node (lf 6241820749) (lf 1153059509691744372) (lf 6241820749) (lf 6241820749))) (node (node (lf 13624254603) (lf 3326245) (lf 9445831958406169002064) (lf 13624254603)) (node (lf 1324114368627269638) (lf 6346391615862070296604) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1026932878649892996) (lf 8855401031261475225664) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 15638241445) (lf 9445777875628221857800) (lf 15638241445) (lf 15638241445))) (node (node (lf 44531361898505) (lf 3228009) (lf 44531361898505) (lf 44531361898505)) (node (lf 131404458746023) (lf 116558702215196) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707800064226900869260) (lf 1130517865075179532) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1957999) (lf 6789140490831622602772) (lf 1957999) (lf 1957999))) (node (node (lf 7822230220957885309074) (lf 7084261372214724771856) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 6936804533563976614036) (lf 1425454) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5704818709) (lf 1130531060959739942) (lf 5704818709) (lf 5704818709)) (node (lf 16577896691) (lf 6789194542823244169252) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 13221601413) (lf 3162371) (lf 7674728341350577111096) (lf 13221601413)) (node (lf 1302559) (lf 85772107743256) (lf 1302559) (lf 1302559)) (node (lf 12685058205) (lf 7379562419573154644020) (lf 12685058205) (lf 12685058205)) (node (lf 1843423) (lf 6789077433839769534472) (lf 1843423) (lf 1843423))) (node (node (lf 112710479093899) (lf 3408183) (lf 112710479093899) (lf 112710479093899)) (node (lf 11745452171) (lf 112160655638556) (lf 11745452171) (lf 11745452171)) (node (lf 7047028807) (lf 8855446071655795523656) (lf 7047028807) (lf 7047028807)) (node (lf 7986798663) (lf 738667309400621068) (lf 7986798663) (lf 7986798663))) (node (node (lf 114908697059469) (lf 3482023) (lf 114908697059469) (lf 114908697059469)) (node (lf 35737416605713) (lf 1294366) (lf 35737416605713) (lf 35737416605713)) (node (lf 1712209) (lf 1130538755930636302) (lf 1712209) (lf 1712209)) (node (lf 17114718383) (lf 882786895523250196) (lf 17114718383) (lf 17114718383))) (node (node (lf 87421443301511) (lf 117657408552976) (lf 87421443301511) (lf 87421443301511)) (node (lf 135802102669491) (lf 112163608428616) (lf 135802102669491) (lf 135802102669491)) (node (lf 7986667591) (lf 1130511270958104632) (lf 7986667591) (lf 7986667591)) (node (lf 1103514964915290292) (lf 9002839860469435924516) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 9597689991) (lf 3260681) (lf 9445831945212029468728) (lf 9597689991)) (node (lf 4362330129) (lf 117657945423896) (lf 4362330129) (lf 4362330129)) (node (lf 12819292319) (lf 117659824472116) (lf 12819292319) (lf 12819292319)) (node (lf 123709958095056) (lf 8707655911099364409352) (lf 123709958095056) (lf 123709958095056))) (node (node (lf 7527046286980976582788) (lf 3195205) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 130304007577765) (lf 94568469331996) (lf 130304007577765) (lf 130304007577765)) (node (lf 128107132035209) (lf 139652339056726) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621357445551784008) (lf 1044912086343794700) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 12013707411) (lf 3408255) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 105563719991326) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027432137) (lf 1130494776001740822) (lf 14027432137) (lf 14027432137)) (node (lf 62129722499121) (lf 9002749780780306956310) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7896026202252887867526) (lf 7822203192758487072784) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651826838) (lf 1966192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272537) (lf 1153059506470518852) (lf 6510272537) (lf 6510272537)) (node (lf 17249001717) (lf 8781587017975575740452) (lf 17249001717) (lf 17249001717)))) (node (node (node (lf 110510650499207) (lf 3162391) (lf 1044949469739221062) (lf 110510650499207)) (node (lf 10625756967207180632080) (lf 7822284261949826400280) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 1153027620231151792) (lf 131953610063926) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1990891) (lf 9002893888271801679880) (lf 1990891) (lf 1990891))) (node (node (lf 11745239183) (lf 3293521) (lf 11745239183) (lf 11745239183)) (node (lf 61026184060943) (lf 7379562406379015110684) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710733) (lf 137997836664840) (lf 59928551710733) (lf 59928551710733)) (node (lf 59930564993069) (lf 9076536752677232869390) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 99516071190675) (lf 85771570872336) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339638464533) (lf 95669054717996) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 90170355925028) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507057856721) (lf 1098960780235685910) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 31337759285257) (lf 7822284257551779889168) (lf 31337759285257) (lf 31337759285257)) (node (lf 12416639129) (lf 8855301941074556616748) (lf 12416639129) (lf 12416639129)) (node (lf 1810635) (lf 1130533264412213352) (lf 1810635) (lf 1810635)) (node (lf 2056315) (lf 1153012772662460454) (lf 2056315) (lf 2056315)))))))
set_option maxRecDepth 524288 in
private def p34213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcc09d91c0a42f014c12081b0a42b0ebc15091850db9484e4a58870a423004c00781d8a41f003c0ed520d853e464403b520b8d6e0164150520982b607ac1d682a1036a481e4539205926622021d4c56f22b90e961d484110749480e32285caa40318948ffc63d0cbd47f60e186490b9d47ee0c6862d0b6947e62b686638c7e198a4a4c6730f8e24644ab8948a3ef192c39988148e7f119439f51f5989210ac2168bf4a3e72f744128be083c300cc045801501b107760f0801703b947c601e8290a3df13b429a51ed82ba066a8f5c57f23d320d4332493f8c4a197a38ec019017e431a38cc71d0cee1c62458c93f1161479e35a86daa3cb1f7c7f251e3859a2fba8f0c5a70c29477e04d80d4878b040c00d43bf878a0efc21351dd88be118c15851db88ba0f5a8ecc15d03b5475e33a86770e81475641c8664a3a71a8c28c871ca3a3181c29a50bf860a200485f4f39841207f479c51cf844a453c12551bb91aa2492457d1bb115d473636d91cb9082246a7fdc6b50d6e3fea8e4c029059a0a1a8e3c15d0341471604d810ea387191430a51c1813603628dfc09b003546ee4ac895ea19f08948678614830b06148dd51bd8d9e0ac24b3c5fb12cd452631f865f12cf17fc29948db84ee09cc542424b8c9a092a333d1492379199633385fb0cc9234e4b3840d11b6234a4a9c3b512c223064a988c0a37b46f451e8253149946f612c8265155946ee31690aca37346e48dd827704c229128ddd1b9149a097c54151b984b209cc1388b5aa36f0bbc17b82bb01ad43c623190f0a36b16fc35986db1236255447484ac8477088c11d41a5834a09dc139826d146946ce321865ea36346c4138825f04d628ba8d8d1b1146a094c52251b184b2099455151af8136035a8d6c8eb2357255c4a151a98576006a8d3c4a922fa01e28c0c051230146961d782a0a347115c23c51a180a2008c8c0519f90b2210642088e90951467636184a890270c4c4098740a3370c540a08368a33301742555197913625164998944a32b010c0ce51938d9a1a02427c8a9109e23c4256519191b221628c7c6cd00c60ab28c6c05f22a1225e03a88972317255c42d48bb929622ea8c4c6d9230f0a7c8c2c8d9123523fe48988fe916f255445b5183a2e623e28c0c4a922ff01d48bec8e912aa21628bdc97f04ae26628bcc4d5097633fa8bbcdc906fe355a8bac039094111ce4dc8abd04da2f12223c44708e545ce4aa88e8a2e30ebc5d74aa595fe2a9412d8a36a2df0184046516d845a25fa8b5c127026a04cc766516983f607bc1028f18a2cf017c29a5165848226623d0c8050f41458e34484c7091928ee1168a3aa2c307f42cf8a90a2bf13b428e515d8c7e197a3d0c7a10c29456e1bf868b005a0a228acc68909961b6a8abc059075a0a7c8aac3ef22a722844aa88c2a2a30ae4050810ea29f05740ce40df8c9e119c40d40db81b6004406f50c388be430a8a6c2250495452e139826d147d4526139826d04c228ba8a3cca519c2208c67141a5834a28f41358a82834b09941388b04833f067c00981a4a28b00dc3548483872e0a5a240c483081e120204ac095001e024a8a1c06101252116021849c9087003442288428a1b027c28680d8a1b30d3486c51418d3a126a89fc69f0dd944f63a886b10db944ee345828690fb0f1c15745ab909e21f22d2c5a50b56185289cc6c9055d44de36482ac928f1ac43a686dc9097230c46388411096251c49087c90cd61b6a884c001221144d61bb8426a26718ac29051318f7a1fe2897c36f07b144b602181a0a257010c2d781a0a253443c462512792aa246a892c84b121217b2891c2c506cd44161119104a24305740ef481d9006207288fc933118d4476022801aa237162c30a51198946157c25045178d46145c25151178c56185288ad1130db5436e004800121b521e64ab8878a227443c48e51118d56011424f48e59226239286dc17921b617b2887c957112d44361f28a52a217167c543489f82be109a429c853113d028e11480a286170c2c1838426a2131a2436d8b6d091d441e4998908a20b185420a823ca20700640f151018d9e0aba87fc15d03b143f62b9865ea15f18a485750fb888208e287cc4f10145065e0cb8185003543de0c08191003543d608682b9065508e63168238a1e7438c51850f18c9a0894086824ca1df088c871473f9006192c39f881aa1db10e423e50eb91c221a64a58868a1c3088c870487b926621ea494c94b125143a63148b1aa1b7436c43c50e792ae237a872c48d1252252c47050e38c5e438621d823aa1bf2394489889ca1bb237c86dc957120942c631790b0902f200c40b4b6d91be255c48e495b8de61c5249cc9390ed124f615c83269273256c4ae893890ab215449e4a15942a094c5b650d9887211e286bc4012169435620e832ea1a7033c11d50d185720bca443c959110d433e0b2824aa19b0dbc15c843d084d432e21f818b21594326864826704e22622864c97304d628da863c23b046e10fc0d050c583260872861c2250382092a860c6a7094123664aa88a090af259c239885711b1245e42089170ce542fe4078963116b24fc45a50bd82ba006a85dc225049942e62c585b4a16f2594446c915111942d621b8478a16719cc48d8955122d42c611180d3215f110411d42398446063411c50ad844608e2855c4f30a65) (ReplayFast.packedGroup 6 0x3f8c7f085bf0f3a2a247ab821124ce3e5402e925b11d6255c46f89432572024426e8fc70d2616743d652b9803a00e491a8fc695131afc02d921f11e2244c4a787c9075629de1d9913883d73f447db81eb15121b9426e92b91f2a08247e392c71f6e16e401a808b259e3edc3f287e11fca3f842ce866508e219542f88a83120a12044ab814711be3b0401592348b733f1c7db8f250b3e4b147f187e11fc20e941c18a770b6f16dc2fe85b8a58b1b0c2df83af12154ae67db82092589242e2cf802f0bda241448589571226237c4a7848f0cd61f22544cfd103d64b1c7db8a891f2a024401a8f2504064ae43f092cfa5963f8a966c7cf0d014a5e02e929695133f4436482af01220f5401c80351fc63f1c79285bf0b3e080c5438a890b1616cc2fd85caa58f3edc0f2820d1e4a4b1c7ca92cb1fc61f943f092c91fca19947f083a5011219541c189e8a5971b0c02e85bf075e4b0c92d52c99e4a3edc3f287e11fca19947f083a50caa0e0c62752c783ca1b24962c2af07560f547f186bf0b7e1294961c8f111d2244c4aa894f12061f24945879d258907ae7db8fd11eae016c2e081eb1f2a488636183ad244107ae9618fd11eae07ac2e08fb703f21b9415792b514bd4b0e7e88f5703d617047db81f909ba3f1c02d92c31f2a1b0c25588e912aa240c2f685ef0b3a1954962cfe10fd63f92961c1eb01123f447ab85c10dca0abc95a89bea583056c2cf81b50bda220c642c8d5121907ae7ab8fb7190a07940f58f25257f00d40484c859eae3f446428f95257b3edc94cc3ad0d86016c2e09221a53212aa642cf571fa21b241578c85256a488295ccf251f6e3f841d2838314e9321636482af1eae3f442e092b5141a3d5c2e086c9055e0ab422e8fb70106086495c929d01e23e9400d846d02be32141ed92bb8fca120295ccf571b0a3bd412392b784822d9295ac7db0ba143e634e849f0942060400d82bf017603c487c52b383fa3c9291dc5bb0b7e48ec0ef52b18056056c2cf822d02e9039602b85c1048212ac0d888ed0016252c43880e4a49b493425552af8c5a08da956c60b0c0a172a93ec8df12ae017493e52aba38a3bd2954c29f069222de45b88a0a4bf104c192487f92aa21fa339cfdb0ce6497a953c669253f0eb41504673840e19ca947c60b0b9519ce7e8805124563f443398ec1244e4a7a339cfb71fa2014433992a71eae04cc91c928ea54f1a0c33485c1252612ac7f188e90fc225547f089030d1a1a4c2f68fdd1f8e166401f92a58a32128a94fc129251f4a3c7d25295807e4a52949c66b0cd2171490f83b124ff23c493f87c887130e4c1c48426a51f014403b928f10c63e5446a88f325254a5e92d924d00f54a3e0289261a4c201da915c7e91fc61fc47f2925b0b7e23a44aa89032515246627685388ce74a3c94b922b1f6e1fc43f487ef1fca3f8c7f0879d1fa2496c2df86bf11d623c44ab8913123222a44a787c71012202c7ef86c5239a1dd47ca829f0ce60be43778740a52f013c025929f1f2948ae7e8928f00a248ac7f192971f2a0ebc93488ab11aa23cc941522b84164a943638051055e0eac1ea92931eae23a447785c112aa24cc42c888124554a967ca804f24c246744788913115249a41d68f57041648e403b52a391be167c4ab89050be14a8637887068497092c8e2529f9dea4a761869136a5370ecc90f9299a4d2493692688f0a52f4a3c89b830d02363bd294ac519093d4a4e8e68fdf25231aec254528f82663e92946c207251719542f752898392086a943d17d00f11f2e3e58680a50b0eac157528380a2496a93dc1f70d7e49ea940c957123219ca93fc913129d49ee02885c1095623a4477895512662164440927aa4fb23ac8ce527b80e600140da51a5809e01ee36091a480f301e4000807aa4f30f2415752778b7617047ab9121841e448293ac46d07e149ce3619180a4e30b04213518ba316237a937c231034549b60129234a4d7090477a525fa4be3f6a934c6c30541499e364887ca27344e47ca526385f60a7a92fcfd124be3e54028820724c54996478924d053d498e03c926190c62354479919ca4bf3f44364925f10fa0abc7ab83c90b8207dc2e883ff14bd497e3648fd100a23edc105807910c62354479925b1fc6497c7ab83d5055d497e7e8925d8b82129a92dc6bf0b7e12aa8e6c30f226d3fee7fd84bf1fa13fee02491cd1c9a018c7fd52578eaa495c23b8fe4a39b012408d8ef500ce3fee7fd91cd1fa14966233864f2299495e3a1875506d23f9417c82a324ab0ecc929c7e71fc549468aa920a85c31adc1d6920b230a4912169c2e105a6109a927d0e711d5493648988a8a47f23c491f86d4a497181428d52498cfe1d02923c00f002a1a147ee868905ca3f1c28c80d8a48b1a1436d524380d23e547e886c300c2393426080651dea0124103811b234d490691e86daa47f244c491523da2e6246a91dc3cb1fc548e60108f2502ba489c00e811b237e3bd291bc2fd053d48d6349859d091d174e2ce8fe08ba3174430185d2a467162c2e752318f3e1a9c340522f8016039a916c59f091d489690f9225036948ae02681b5000a01da914c3b32415489e011801f1d8106c625581b1244b4814477522383ee48862e08a88a43f1afc2e284aaa43b479c0288923243701dc430c91310c10f7e030809087bb0f7420b83dea433)) (q (ReplayFast.packedGroup 6 0x1f8c7f04ffb81261b4c7e884e90b822f0a616c2e523a5251e0b086148b5b16b48f0490d81261b6c92286871fba3f8491886f31fbe251c8f248839c9a3edc1058fd100a2220c7ab92bf00ee01e491c811b00ca3bd2441ce4d1fa2014404986d309d2082c4868fa5110617047ca8ffb185a0c3496352278d6e4a7a7fdc2f901261ad47268051095623a44aa885900f201dc0888005244e06c47fd823f01c64aaa952c03f25494b26948830324c94b1e1878536a33f1ad48cf5247822601d28dec06907aa46f27fdc111121a3e9404992471ff54a9604986b523ce491434192a51fb94afe43188d511e6024c492c6b50951243672689250b763f4404984d70d6a01442558207121949de010927ea4571fb47f249258126393426b86d31fa213a435a8051124a48ac04984d7178616fc7f185c11eae0f2c9219276a4573c94100922aa37f170425549259c9a3f4402880930d6a1b4c27484d71f6e082c5e185c10b7e3d5c7f191bf1e4a008490e80770d0e218c7f088d50fbe249495f52c58ec61b728dfce4d0126135c198815d026626e40aa815700ca00ec8df52c38d6e498a04fc09f0c294b0634486b10ea21b6295fc6dd0ec63f9295ec68723cd49e63679278a5731bd430a527f83f601da915c90d095148965b691e6a4131bcc38951bb90c646ec36c4fdba376218a486c093098623a44aa88591219361e0ad81ed036931e610992be988b46440384a7784123eda4a8c059241124de31585b4926316bc25045c988de0fc2049cfdb1fa2172402489311c9a01840318f571f2a1b0c0498fb70fd21fbc7f18fe10b820ecc49b484f8eea1bb2049cfd10b9224c472680631f2a1b0c02f8ef500c23d5c0248fdb075a024c36286c71fbe3f8c18185c5109d024e2e489311c9a018c7ca80611eae0eb47e886c300be3bd40248093095e3f6c25985c114ee3f1c7d2869d0dda1dd47ef8303109d24de3ce87c924fe2532498cfd10982024a452c2fb0d86254449889371296235447688a510ea12b415181ad01d529de2e480631f2a01847ab922b1fa12546378874b0e49249e4ab89268b933f4404984af1fb617243f887e91fca3f8c26084b30b7e39347e38039012208441ff8f570ba2199432a8a7718f117267e88093095e3f6c7db84c1096639347e380390d3a172404781411dea015c4a886ed0d5e1b2436286c71f2a3f7c7f183030b7e0ebc427c84f054525463ba85368b933f6c04984b31f8e12bc2608e4d00723edc7d285c90d921b1c7ca8fe3012201741d7807b03ca48922e4cfa5012612cc7e38fdb0d3a12bc2608e4d007212847db8d850a763e5402e86c30b923f8c2df83af00f622ac45088d512aa254446187c90f3a3f843f585af1fca3c94237820307e117267db8fdb012612cc7e3869d095e13047268039093e12847d28d850a763e549158f570c561f943f08c450b4e1304726820d02ba3e947f2846f1b0e361495c83ab03be17242768614a573017493488a112aa230c87cc20907e131167d28fb71fca11bc7f08f250b6a0e941c186030cba120432a8c448a771a7401c84a1093e18ac15682af0122023c37690f90a764ae43fb85b50efa182c2c785210176006a95cc7eb0f6a1a0439587090f2914ee1ea82188a6f14dc302853aa56b08fc0ed528d875e455403d527f926623bc256527b81d221be4aa886ea45f0b2c3478507254122de45b8346a45701741d681f90b7248964508955118649d289cc24101d5232e4ae88cb0819174e1d2838314a5024e04980491fb63f442e9913900c2018c7ab8f950d861fa43f78fe31fc2170492d879d076649fa910c1f301c944e67ed80930ba63f4472687f10fd23f947f192830b7e23a44aa8903251932160d584aa921b04cc03c45d39fa201247db85d300c2018c02f8f571f2a3bd41d686c303f2170425588ef1266220412081b68ba73edc7e880490ba63e5444192431ead220e2e092208ba73edc726804900d2019c7ab8ef502363f442e08e4d0416174c7f187e51fca243400292170caa220c64285ee921b1704105807310c62354486928a993b19a42544c5990c6235447984a6951317141d8922491bf48bc0d74673831603722e9c3b124f516e61d6926883d700d4046409383d604443398e4d1fb63f4404985b90116004c2e9926724763e5402e86c3095623ac4ab88df25721fbc7f045d38ce639347ed81eb012604442dc808b006a3c947e88f5700b607b491545b99fa219cc7268fdb03d6024c1088f5700b6079491540939fa204447db85d315123d5c049808b09ba00d47e38f25040632742dc8f949513044402d8093011644e426e80351f8e3c940fc85c12581174e7db8fd103ca2a2426e8fc70ba60834792859f193a3e549658fe30fca1f847f286651fc20e942db86550706316264ec6c9055e0eac1ea8fe30d7e16fc48545d39fa22a2426e8fc703ca3edc7ab805b0b8244e437285d30d7e1aec7f18fdf0fca32743618f94993b3f9432a86651fa23d5c2e08fb7055e4ad48e684811f4a11bc64e45d3895623a496189551fc6240c3f085d30bd944e61d583ad22712a260f28fb702222a247ab820d011e00cc760812d022a3e9477a929d1f2a4b249674a8983ca044402d808f007200d47e38f25257a3e542e086c9055e0eac96049438fb60f723d6c20d012107ae3398e4d1fb63f440f587e90fde) (q (ReplayFast.packedGroup 6 0x23a464282a091a3117486648ab80720242445c88b081a2454468424d9f2a03944558f25131e220c03181e5006a022c6c281f3049a3d5a548c24101cd29de031918f0d9a0c6418f8a90931f29dc07248c786f60682455c1fd01c9220603192789097090452045d391aa22aa072c5d301263f4435a8883097e0394109820d1f6e3d5c2e084ab11e2244c454884b244e3e52425c8830ba603947e8820d1eae170404984bf0d6a12ac4748955120617bc32a8fe511e2244c49182131f6e22044258fa49103220c03180931fa21ad425f85d301ca08347ab85c1095623bc4998881118e1b3c15782ad07560c3493581b6918f220c03180931fa212fc2e980e5041a3d5c2e086b5095623a44aa89030bda16642f788ef1266220447889131246084c7db80350da636147f185d107624a4c0db86d5047e090413082570e863bd41868141055a0da48e2808f131e19d487184a309c1212e04984bf08da4af44258fe10fbe3f8a072c0e501263f4425f88830ba600d435a86d31b0a231c8c38f570b8212ac47888e911de244c4aa89331152248c48188810bda17bc2cc91d31f4a48ec04a808b09c2005c0d0819d0732100c7f086870daa1d0c92b836b1fba0b9428b90c6a477220c0a08ef5048219540db92551fc9474e04992c52452494c7f25187918e024c7e884bf1106174c01a86b500c2057491d84ab11e223a448989551246240c2f6859903420e6495e8fe0985b17f42e548c781ca024c7e884bf0d6a3edc4638f570b82493491348c79fa2024c25f80e51106174c01a86b51b0a01840ae88c71f4a24344aa891b22b24af492286dd1f8e3f847ee8743185a16bc28b90c7229d243645088e9230e0a82463c5d302ba220c0308fb71fa2024c25f80e5252e3f8c01a86b50da623247ef80910d961384463890ca30f12ac1d585bb03bd03964418f9500c63f442e980351b0a039493c808b1fc616fc12685d114bd3b0636682ae849b0f1c0ae912121fe0aa400d864901de118c12640e59106018c0498fd1097e174c01a86b51f6e3b047ab85c1095623bc4998881230e3e94045811102823bd4072824105f206dc1d582a8a30f024c35a84bf0b8212ac4788913124644f48ac91e71fbe3f1c94986cd121a3f8a760c88300c600d47e880930da636140ae8ec111e2244c49191871f4a0244880808b09c21fe40a386a70b5e453c251862f218d461e04984bf0d6a45648f392bd248a44f47e386831fc23f747ef85af0de644b43db91929d83220c0318093097e1ad4255925b0b763f8c1ea81de95230abc484c3bb084d21c6476894b10e2039a463c91b1242255449988e9118e12ac2dd81df075649d2464d13d05fa461a2e9c8c91f2a174c7928fd111062a447ab821112112a4604984bf0d6a170425588e911de25544998903110217b46c385a10766474a484c0931fa212fc2e98f2511061b4c6c28061250a3f8c3f387e31fca3f842d089091f4a4a9401c808b028e19947608655045a2a449578a3ca54b13842db8a869213024c25f86b5258a248449989090caa17c2942c093097e16fc92d88e912aa240c2f685a11fc21fb49458fe4a45713b429051e585fa1d448c451cb8de642aa464c5d31e4a024c7e886b51106018c93c8fe3097e16fc92d88f111d223bc48989551266248c4a78903110217b42d08fe111920eac1e38d871ead2326441806324f23f8c04982af0d9a3f7c915874d10161b5433587c68ba73f444648f9501263edc25f92971fc61ad42e984ab11e223a448989551246240c95e85ef23ca3f822e9c5d31106024c7db84bf1e4a472c7f083a5257a0e0c2d08921174a24cc04488c712124a144d951cb812612fc94b8fe323964a9495f893312124b42952c093097e1ad49228fdd11063c948798fc7007236142cc85d7254a145c7608237045a2b143ef8664a397472c049528587e609dc2f851cb897e2a2635a91ca91933f440498fb7097e3c9435a888300c623247ab815b0b822a242558fe311de1b3c94248c99fa2220c0318093097e1ad48808fe30b7e496c47888e912262554491894f12061b6c36e92450bde4a2c33586830e863f743288fe50f8e1f2440483ab107a0abc15484570cf6436438a45d3812612fc7db88c91f2a4a5c7f185d30fbe3f94332865514c1174e7db8f250ba63f82968c5f123cb19548f248c981263edc25f8f250d6a220c03188c91fc61b3c9688f570b8212ac4779285926622049428d86a5a33c947db88c91fc6220c0319100a1e700bc8ac8b6d1261232604984bf110616fc92d88eb11e223a44ab891312aa219c49188c9120617b42cc85a10b3e3f847e386a70072128c27c88830072018c045811121e63e940a381411d823bd4013822d013202ca879c5991b0a11b495283f314ae05cc87952cf80c60242965c07b258f461436d510187aa4402425c6b50762171442583f0a3bb477412352bf81261ad447784a8a55719142e75243879248e636782aaa46313b42994e4d855e0ab41dd830a8e3b18bc38e48839c9a024c26b888292631a249164883910616ec72680930da63f4427486b500a212ac47888e9122625544918859257a49dc7f08f2523ce45643418fc7008624c2441c09311063f8c3698fd109d23fee2df8bc291073fec44183cb24623c949219120a46339347e88051257e49da7fdcffb1ead478634391d39fc6) (ReplayFast.packedGroup 6 0x4b6e3298092a5973214965923b01254b667a68f930ca6170465d50c18b5e4302965c09325964b5e25c8ef2a5974b64031803925961a74250849f0c5613e404992db02324b5c29b86c50dda1dac290860b0dee1a043da85b5042619b496952db89723afa96cd2d70072054c04752d7a5961a7496ac84f0a6d4b4e25c8fb4a5a312e47aa52cba3ba024a278c4f101454b266bf8d830c294b1e1208f58a58b193412451f784823d32588c3ad075e3d82426c84d1151283e281848c9417283c8fb8b11006a00cc01c8a0b012547de5888039243a024a507c0611622283600991f69417020c9178a0d1e4a1c1464285b3141e175c50552c39d6e140c7c852bf96da4aa2656d18525512c46656806101262c4404881e5042208346428fb51e3e194c25c8cbb0b7e3f0479c8f8f1fbe23bc88387e10be216847df52b3a5363f7a958c05525854abe35b829e91ff23fc49152a98d121b62588ccad00c2024c8ee8b11011e024408882111dde3ee47da8f9f254f015c952c653253b1ad43b284a92537460c2ad52958ca6283a588cc85012647747928cad00c2023c04881470422083475d8f1f046e08b43298b10a2c7140c8b152938ffa1e7c3fd5291a4ca3f7a946c6a3093d4a2e3b2875f1fcd249e0ae91f68e0b180c30585348cdb12e47d18f931de63f5423682fb00aa1d7c95483490cda19a445c89270e094a1605b801aa50720e4240527982ba47640ef845f24d7190c85d5269905a199292bc629046d48be091812f1d5532b60308093011e02441068cad02a648bc29b8c850d9a0abc0dd9257243a48ea933c5bf1f5d495e792801b017613d424f849d0a6a1a9c92ac6030b6948be0498537190a48bc91d525380ae49367ef86c305f6499291dc653178948be90e865323ba12e4362869d1f463e4c77986ed05f61cd45ce50e3a2ba18fc87152238a6e48561878cb58d9a0ab2656c061011e051c048820d07c6024c29b8c851e4a08dc90a884f0d3a1a6434d8525074a16dc90e8653162232b46278cb502e63ab42818f20a43b131425c8fc4a42b194c8ee8bc4a41b3c6c1168eb6a41718a455e520787560772541c64d08ce42ea006c87b001928f65418a4d04aa28f28fbc1db03be117c8f2c64d2175477626884b91fa5472609181391dd932168ae863f1909039603480e4914b015445241b180b606c28dec6b724294676027920ca287130c90e50c78446431a869c6b723c9232635b88c89fbb1adc965495d844a47724acc6bb2591255e027928c92ab07f4958494d8982488a4a5c033240d24ce02f8fdc922b12fc95e484f8d8a213a489c74b245d24460279262921f016495345b980ba16e2409c779102523de31790d2845f087c11742438442090a408c80110212036400880c901f2004407424d89960932466c9151199235648a88f690a32354428487591aa21d2436c8d510d9218e46a8862909b244c42648f1922623c2435c91310d521264ac884891eb256447a45f992ba17e247ec9331299233e4a588fc9127252c449486792ae219a41fc955107d17e648785f8919b24442fc440d919e1032424c8cd08190036424800c908f211c006483f907e0032426c84d00192146428800ca27f088c957510180ae4a42874c6292365436602e9268a15f13049414fe58d2247227f1c80323ed3f7e02e919c9fa3115c86c487d80d221f27d2c6c9227d3e5611190ae9eaf189c8744167844e059a3d4c8050f51205640188149033200c40c481b9006206a11ac223046908de1118236847b088c11e46fb900e1bea124c2250491093e112824e848f08941234f3980d2440277ac06924cd253e033929c81bf200c06f488380ae017477545178a26127a18ec41d08320f62072c1dd01f60aa2049c31d1fa2039402e8f9500ae3bd44418f5700c23ce4049808b01e603fc15481cf839e006a049c093129e220c36985169e73253c18e8fd101ca01747ca80571dea220c7ab806101261b4c27080392202022c7f180fd0b7e47640ee8a5f078e3ce24a7c94f0c8a3e927e3c6b5248212927d2c5bb11063d5c7e880e500ae3bd402e8f95063a23a47d280930d6a12fc25288f11226248c8f39159227a1a0c7e38fdf00720c8425091bd1fc3162c2e5494f863a3f4407280571dea220c7ab80612286024407e801303b523a60a091428f8f06e400d431d9fa2039402e8f951eae220c04984bf03ca015c77a86b500c244047f185bf094a23c4474891312aa248c4a7890323ce4af436e928b0bda17bc33586831fc21d0c7f285990ca21f243e383ab10120abc154883d0cfa0c7418690d70f7d481e0a3808aa3c303bc00d48ab8422018445550f3899643ca8e9c061042202428c3c2112285459635b92c70541449e031830d05590bde27a861485e30bc420982f6a1c717fc29c4f579eae039402d8fd0a19b48d486e85f09fbb05040454fb78e8a1b526c2c0591b0e481c9054931899624c2175c2eb084d22860909164849b00bc49840e581ca0934959451780721382126c88311423d5c04980e503ca361401a815d049a1a0c34386850d123f847ee8fc70b5e067425185170a32431a126c8a11eae0574441806101263f4425f824d01ca07944864f258bf632162ff8534921b1ad4486912723cd22860498fd1097e093407281f911424a6c8f08fb6931f1a8c94a48a18d6a479c48d89551142)))) (q (q (ReplayFast.packedGroup 6 0x4bf2548c53b0c4613747e284af01263afc28180990232194c77e8a91006a022c512c0611eaa07cc1208a2495233afc281802b00aa2a4277ecebf00563c8c96f859f016643ac2454a919d7e026408c886d0aaa4b7c47c820d10de2a447aa4a0d88ee1de41b4487588ee0daa311c53b09c2188c7758ef71de621d4441853b095e024c3298a0d1dce07cc2e093009df3441c4774a0d812600e429d84af00c22834088808b04223bf47774a0d80c2024c01c853b095e2832761d25b143316fc97f4a0d8ca612a447688ef22e6233c883891b0aaa223c27c8ef90d46128c2cc85f10bd608240fe85bf1dde3b945068efe8c4714ec27084af0126188c7cb8f9300ae1ad425488ed11de45cc46791071236223c7cc86a30072048c329855509f2128c2cc85f10bd608240f981fd0b7e3e3c7a68f1b1f360184506c3cb2241188e29d84e1095e024c02a862314323f4c7ef88ed11de23cc90988cf220e048c3298a0d1d863cbc7ac4ec380c2252c761809901ce08fc0ed91d902b23c9c7b1c02710a13ca635187129433024c0918a18944b25e4970896c9433024c29d84af1432289401c92db1e2e3f7c47688ef119e441c2ad85550ec21d5c27c8f291e5f07cc2e085ee9e533d8c7ad86a30946166496885ea9e2f3d5412081f3258a32145264a25807201844a5922f144a3f7c47688ef119e441c329855b0aaa1d843ab84f9124e3c5c2f885eb03fa16fc79787e71e593c5e2cc84a30d461a9c79485a11fd92896917892714493aee209823a944b3afc04c865300aa4b7c79181fd004e21b495a84f90a0a240c7ea85f10d4616642514a198a76022410882130126048c0f284af01264bb47aa8f171fbe194c47688ef119e441c2ad85ef0be21d8497385a125a9188e29d84e1095e024c3118fb91fa63f7c47688ef119e441c50c80390246194c10485550bde17c427c85c10b323d6425180610d46252c7f385051d8528667ef88ef220e23b44678a0d83ca00e409186530aaa17bc2f884f90b8216647ac84a3041a1a9c79385a11fd1188e29d84e10b36188a447c6850eae1b5238bca250a8a2862311c0930a7612bc329812300aa00e431185f91f6a3f7c47688ef2426233c883855b0aaa1d0c3a7875709f23ef47dd86a30de61c5c25182e50b323aec2f8809903e6039c7a8823f00c247622fcc2090bf1188e04986530ab217e66428a608b3714ec04480930246166a2dec0930b37194c64289c089f747544cf442f80b2489a13dc65303e6223c47c890304fa09ec2aa85f10bde10bc311822f09f6166c2de85f89203194c2aa4885941a022a436c555016621b448045f98bf2221297ec2e50e314a8e951824ca3bb194c8ee52f38bae179452f52b590de20fc073815925694bb612092ec9b0b0ecc2e18d84a5db4b144cc52eb8c7e24fa656d2b10eca32b236fd2b10eca236436f52dd89521d3c91f4efd9dfa4b6648d92d7a2e63f7a77ed2971dfe1b7448a87611dfa1f7c78052d59ebe1f7c7b152418d6a12a43449240a577246c8f3524d8d12459247fc55b11fe1b722acc1fd04123c7a29dc55900c614ec04a809100664b728b1c6870db52ce60159162957b1d9436e4a0b8d26123a2acc5590a76282c55e8b391dcd2af65058559157a493429d81f325752af6505853b0ab22ce455e52bb84824aea55ec53b012a051c088855914163d547a68eb100ae3f7c04c88ed24262af407352d18fce4b9a55eca5904a2096c7928abd21c22ed2965c5570db213e498152bba58a291a59cd2bb25fa29645e181a916714aee52c8bc303562eba90ec0390d3a127a8eeca4125c2298243ac6b70d863f4a2acc53b012621d42ac92d690eb487401c92ce8ab314ec0498a0b23ba0254088921d00721a7424f84f925a24aec9798153131e12e4120805301263e4c3298fd505f61d7c075855910ea240295dc09325aa477295bc463048d4a56123845f08c60aa265fc7350559321e9628b388cdb1164123453b8cda3bcc5058ee70b8214ec976466d997e14ec9658a0b252a01f40a392d90d9219b415783ff25d6321c2e092b6990f3d447a7846d0126194c6428cbb190e4aec97352eb81263d547da8fa316ce0904236866510722d5265fc53b03ca282c0498cbf1dce4bac77b53038d06127a973c5bf1ec132fe9738a0b0a76018c94a92cb028e024c29b8c85258a1b341568735197e090459c4cbf9eb23d3c3298765197d4b9e29d81e51416024c96c8ee71dee3bac77986b700ba1704973530189564bfe47791070bdd4b6629d92cb14164a540a392d8a49b49347a652d98126321496292d916ce493602a8f55249a3d3a94ac093190a048c94a52fd88be091a97dc37102cd4be6019808e8a77024c90e80930a764b5a979c4b91f454b4e031808e8a77024c9798213024614ea336c0630d92257229dd2cb0066024c8ee869d093e13e4969898f0a6e47bc362884f0c1214ec33652f78d9a0abc00d92f586ea059a979d2cb0066282c049821923ba1a74250849f0c561c143f785b4a5e321bc07352ef8c0a197a965c09325964874642923a9faf17042e18fd6a31f0c3c8c74b678482194c5b352ed8126194c6428cbaa5d73bcc974c05b0b821ad4973c4ab11de441c972c6530bdd14ee031853aa5c7127c24e86a70b691b7e48d86dd8dbe19a436e52e18c86092296fcebf045a3c8a96ed22302a5) (ReplayFast.packedGroup 6 0x82438b8f2d041a249a175c05724b63b0c47681e5041207f490988fa81d7024c09180930a760bac329827b05b2015c03184af01d622042ac86c909ba3bd41568fcd1ea60be435f92208ab33fac76181f303fa3d6479383c7224103ae29d827b05b2024c175805700c612bc32985590d9213741568fb305f208247618fcd1e7235f47a980eb0b821b7e439910714491566049865300ae3ee410485591d863fac79c8f59258e25742e08c8516e9156635786cf095228647f542eb85b2015c049827b0a7612bc36986b509c212a447688ef119e441c1758123012614ec2578ead04f6220429d8063095e024c3b285370d9a48541579267078e28947a742eb8072048c02b86b5095223b446782eb0eca3ab2175c6b500ae12a447688cf05d61d3c75644fb8cf61c4a175c057095223bc88388ed2426018c17582ad05f203ac074823f012e026400d84fb1d5648549108f4e89f7018c17582af1e7206ec8ec855909f6499c97244fb80c648544a58ec485d71b343678fbd1fe2082432985bf0bdd0b6613d88ff1fa60b6427d82eb1f6913ee36480631dea220475e42eb85b209ec03188ff0126194c7e986c9055a0be410482eb1eaa25741208a4b149a3f5c3f2866485d723fc29d820905b209ec7e986c900c60ab417c84dd14dd0b6613d88ff0dbe024c29d86531fa61b2403182af055a117426e8fc5024a022416c846d1f6a3bd444142d98112018c257809305b23d544ae824109f50b660f28d831afe08341e68f230b3e00bc2f888df120e13e4281850111263afc7ea827f0456036c16c82ea89f713ec4d34ebd9eaa257412081f31fae292a75bc089138647ac4e04eb19fae3d5247fc0930dbe1d94092853b095e194c47f48fb9e3e23e44938f5091f3014c89c46df9f4609ec334c0632445166e5b686d484f7024c13d91c90b3517e622c847e8b37024c29d84af0b363bac13d8eed1de617e4311c653256517e63b287671dee3c043f887e51dde4a5c77f459b8dbe015c049859b04f614ec25781230bf23e343118f9709ba3e443298eb10ab623ec47c90e710de45cc25484a724b619a47cd85c11e9a018402b8eb7047e039c001848f0b3e249c78d4eb783ba47641e58f1b0ab21c5a758c0930ca61d9c7ce87f10fca3e3c7cd82090b7e321454a462380ae12bc95245f9812609ec36f859b0a7612bc2fc84dd24a6188a756c6530ab53aae1208f5c9afb09047a946239f42194c6be8f4f0b8207cc12086229afb015c03089271e3a07f438b45f98a7612bc36f925304f63e9c29d84af0dbe024c7ef88ef220e23b446781230b36194c2fc84e1110a156c7cf803909f21d5c3b08fa91f621a8c25185990bd61f9c9334c9d8d1e026401582cb016a43ac24646df8dbe3e4a537c0930ca6327493c91d921e229ba64ecfc50126194c7918c85193a458236fc27b0b361b7c7558fa305f6024c3298d7d1eaa07cc1208a4d0fe21992526ca4d256e29ba6bec53b04f6166c36f8fa305f6024c329812300c213747e284af1afa07f47564d7d9afa3ab64938f229afb01546be4eab8126194c2fc8fb49b0311648f24d7d8b3e00bc2f889051206439c43788d9091e03ac334823f240e0a8a441c09302463d5432988828b7b14ec04485bc999b1d9447f46df84f614ec25780931f461b7c7e94c9d9e4a1c142d94a9182b6485a441c24110db4b1464289a68caf195c2ad4623a58a292a13dc62304f63bac77988830d8621b2547c59f03da17b2436c53b1de612bc049886d1dce17045128ef9095521b6049853b0ca613747788ef3095e0184436894b1d5600ac2818a8f041207f47778ee522420f0c8ec9279079642ec77f85fb0c0a16fc28e8ccc951f018469688df0b32167c772803524f205740ce8a8f0e3a006a46fc5f121ba122a442cfdf23061552436c1e5041a1c5c772427b8a7609ec7c98057012612bc4368f4d0b82129c77c8a2490db14ec13d86231f2613747c880930246194c44284af00c2252c75b92c3013200ac493920d10d9221602b84af03ca022438b8f1b041a3d348fb85c1258a269238bc02f0b3e17c4482890321ce45cc64e848e84f7188c13d80930a7601542578fdf11e623b490988cf11de441c46f8d7d02461c5c03f8147110a36042e08a258ca607cc2f748859fbe23bc88388ed119e194c2aa8503110a07f44938eac910b249c5484717812614ec02a84af1fbe23cc4769213119e23bc88388df1afa4b6c2aa84f90a02221429d84dd0e2e07841728a251eb51c5e25780931b0207cc38b4d7d895e3f7c477910703ca35f41068eb10b824b92758c6530be217bc2ce92e70fc23d7a38bc4af012636042e085ef1e4a1bac8af87169b033ac432985030aa935f632985f10bde16742cf85bf1e561f847964a918ca615542f885030b3e3ab246fc4dd095e048c32988df152201fc0a38ebd0132039c11f82411ea647640ed8f2102b23d8a548c8851ea628960f985c112ed2216030888491bf07942f885ef0b8216fc7a98fcd041a3c842d087e11f9509ee29d862309ba12bc0498fc504f60444044807f028e194c75f80990a063bf44938f1684f714ec31184dd1f8a12bc0498a910ca6048c13d8a25129509ee0528d811afa01540f28f2f02d2084c1068fb51eaa0eb4120812304f621bc43f88de9e5f3c8c017859f0be22414873848f09161a3c27c8fd50f02)) (q (ReplayFast.packedGroup 6 0x18c0538f15211a015c88088ed2426233c41f8ee30132002c84d811901d20be489b90a10e9e048a005c301200a018c0a6885120ee002c7a4883f1dc6009c0538f15231e428c846910111d6439c2cf8931091e428434186c910e3137c3c686ec90a300e426d808e907f029c78a8301200a463c851908d220223ac873806300163d240198147011e12b426f84db2142093483b46698d560a52091c1231d5912b605383010cd24012180c0a71e2a12b41808111029a426c0a38ee300163d240fe822d0ca6009c846809900aa3f7c47588ed2566219c90988930e8602c4074827f058a0be42358362860312b40058f490602428441f8061092641dc017859f10a2137c84d908d1fbe23ac873848f09161a0c34b85031fde3b8c01b886d85ba0a52428c83f00c212b40538f15011e00cc7718115137120fe7c4908d00163d240f6815b095a029c78a86c30b8209040d84761872617042ded12511dd0df6030821101150c0635b84ad014e3c540058f4906023fbc01b90f320ee1aac14a82dd05b63b8c7a48235022a45b2180c6b700aa0cc47068e11005a1a2c2de913b05120b14218837d0db6246c46c82a1053e112c17c830306020d9485188cb0ef21dec45690a90cca426c1678655025e27022dec6b7222912b625690a10b5712fc84644ad895a156e1259076895b03b484d878d029a12bc0538f1500aa002c7a480390d3a124c28b86ed00c23b8c357908d1f120264013815b0b82214447984ac81db12e484640e780c6022a005c03500163e24030820d0116029c78a800b1f12423402b8061022205340a3909b1dc6194c25c809901ce40148c790a3220223b490988cf01d2156c17c874f226e4282073c0990972015c0ae820d00c21b0c7ef88ed11e6484c2e980e7047e07641d582a08017069c01a80a71e2a09042d5909b029a42342e885c10016428426f92d3012a4014109905907ba0eb49628b4e801742342e081a70ba216ac84d814d014e3c5412081f300a600d425f86b5072606c447688ef11e205640059213220e248c2de84db20ee1a243b0883f258a03b45258b7505f202041b2801b01ce0454771826d017a2aaa41fc6510bdd1d863a186d48b7b4b145b245ab814e3c5429d80a71e2a048c12081471dc6026484680530972170443884a68a77194c091853f0482069c43644758b3e0c5693e848e849712cc84640a78282017c23a8f49049642844a79005092641dc017859f062a00dc0198fef1dc61a5c29d809503ca029c82c837f0512226c43d822d02f5029e34b859f005e461c7c4815b00b2255443b85ab10f620fc44e88e3050e029c248453b895e123c93e908c862b050402f808f095e0c52249c03909ba023a125c24b1dc6124c23a8f490282017c87990770072023c26d909b025e08b4329897f24ae270223ac14100be00d4047808b095e079410683151f1241dc26d84dd2136423497490a0862b050402f8933062a42844a79005011e137c846853b25ae23742de8f49041a3e242e885c108ea0f8c1ee83ad176116f6017859f0916123c27c869724320b747f7453ba1361214771851f0a062932249c6af0d6e449c8024315a11a24cc35a876122e60e4c7c4820d0629092e2de909b0496026c019814100be023c25784931fde1a2c84686b50db2246c8b992d7072640147c4830d0a760aa2249c05f0066050404784af0b7a426c04d82dd01b20a5433a8493224e41dc506900494ef062c21f862f215916f60a0805f0066023c0a0805f0066383c25784db211a41dc3b092d7200a0c342de47618d124aea23ac21320b10c568798f4884971d9481b805f0e9e428c18a813b238a1d848548743013600cc707808b233611d43e3824a941b1adc506848514de04ec047853f0da61382537c53f090a3b8c28f850304f61d9481b8141149b04bc4dd4a0d806e00d40198fef1e923b8c59c827b11ce1d3c3b0876510a6428c854903722b60c540a08a0d20b1231e018848f051216644634a258d6e32b2292c04f24ed147e28f85ff0a492866361805d05fa4a422dec2a9013614ec2de494b8e221e4a493c6b5097612a44769173119e246c965490b82ba47848ec4321864232d247fc5c125cd16f615491c508be092a29dc01b0396043a13dd2bf167103ae075827b012614dc8c791c88727016c8df40eb81d609ec29d84af1de616f447f8ee700b6170448588811dfe487c47792050a6e34bc69680630d9a463c53b82af0756361c77280350726022c0a981f3046206d40ac819a921703ac77988ff1dce17042de8eef03f2297a47fc5bd01d63bcc13d853b01263ce477f86bf00c612bc32985bf11fe3bdc36484dd1dea0abc7788eef0756082454a890b24f23b9247fcf391dfe16fc32986bf00c623fc36682af078e3bbc1048a5e91ff3bec3a7929b094923ee1fd847891bf0dbc1cf48838d9e0ab2439c2c10d011c5e0b3801a8dbf247436a4613a47e12a2304c6090c2614d2175c69924110b662d784a281d709ec16c853b01d61214270871705d63bd4440806301261b2415682f900ae12bc32986df1ec24b9c92d88ef220e17ac2ce87ef1ebd1c5e091809285d709ec031853b05b2024c075848509c21b2415682f9055e12bc32986df05d614dc39c86e925990bae17587171ec11b7e2e086df11f11c5e02b86bf1d8648842acc2091ea10bae02b82eb1f82) (q (ReplayFast.packedGroup 6 0x8ac11691ed1e910a06771907700a63fbc005843d05e6106429d9145072a42947a485b7046a168c140453ba06e416423c820908da295a23ad08d04fa41dc0d8808900fe12bc0298fef006e002c81b8e131c1e14fc27088470d3e401414b847520b2494c78a813b1dc6147c104850314b511d613e9077095e014c7f79145072a42947a48693005e11d2140c1fd147509f60d8811109b6426c13e8f1500ae194c29d427d89ba428435a800b206e136c84d876500a63fbc01b81b10d560a5414b843d00fe12bc088813b1dc60bcc8d481758dba0564329891d1236247c43c9173119e0e4c2ae8f8909f205742518f490b3207f4116802702e9014e0d8800b206e09f402981430276426c7718029058e423425c828109ba4284345876522761ad4141d10f0dbd0a060d880530286426c09d800b05020bc481b8ee3058e423425c8b8680a7423478a81b11122426c0a48ee30132002c81b82c7005209f426d80531f12018401c811111ce428490e84f9016a21ac44e8283137a0242473c68b227612fc887891d23cd224678a827d0ca6224402b908c912306c4088853b11ce224485048e783620444005903709a2333244cc9230db9224601c81b10d3a4874250862b0752423425c8bc487db162c8e140539e2a09f401c81b10222014c1f6909b0ca614ec44890a10d3a4874250862b01da069c96283a916cd22460d8811104fa3c5402983ed2136194c29d8241034e1344643453b801640dc25784dd211a4a7485043ed834e3c5413e82810362044400590370292136c77182f1058e07cc12081231e920fb4109905908da2cc43368b8487db290c533824925c2192453685dd14d5048e04c82c70052014c0ad822d024509f683b824b20ee0fb47a4859f036209f40448031001640dc43d82c71dc6052484d853b24750fb613e821307d914ee83b8f490b3e2f0431285b304ff180c32f427d84fa3e2429d909b03e609fa29dc27d1f120a040d8800b206e052477182f1058e07cc52843ed84fa3e2483b80310d2e06c4088800b206e0fb484d814302923c54771805301320904163828725e222521f6c27d1f1241640fc90770362002c81b84c504fe02242368653176a4a0c5e2427f84fa3e240d8800b04fe04ec78a824123b909fe29f9077050240dc77182f10a3e0b1c2818a6884fb41dc0d88111001640dc030853b11323b8c09d81491e2a426c262865312624164236820912662244462827f04fa08ac11f88e71e9208341f648e780621a5c916837f11ce214c14443eda3da43fc1bd83ab07d924ce018869721ce443c916848f05123d242cc837b137a471a498c21120ee426c26280611262401477a84e1012124c6005903724a6423213fc46d041209fa44cc00b206e14ec01886970362044416382871132227443488e5049648b4247848d1e921664281820d229e426c11581430162026478a453b850206c40059037006a00cc0418f491dc60bc416381fd14a106c60059037211a24cc7f781b1003a00e401a803320ee3d2477184b30b3e0b1c43d41b183624234499893121423fbc030800b206e14ec25784b90966023484d9077041a1a742508f490a2e3b8c178913f058e04b411689808a7706c48468933126242847f7853b0d2e292a29dc93121423fbc030853b137e283483b815d00623d24526922c8a773fbc005903706f62a440f2820d04223d2482c802d08da14ec1444a9180c2022a506c061137e41dc0188a0d149b239c4298289011626f610682111379292e4df9076941b00c424785990b3e3d2410681a0937f018424949bda0b20dfc7a449319fde1ad425f868b12620df482c86db123a246c873910f22e6456c7a4820d02ba231c83b89bd06f60e040d085af214926f61448001095124c60059037003a00e401a803320ee3d24771859f058e24c24aad2d90db124ce84681b11266428435a803700c2002c81b808f011608347a490f320ee136c84d87650ca604e475b4933806e06c4030800b206e124c34f808f011641dc14b84df041a426c7a481390b3e26f43de85b69263132c43d48f9841a022a43bc061011d174e1bf915b0a7744a41f941b18362423218bc2e7052106c67c481b11e2a21dc7718033062e14ec96990048a7717040298033001640dc17d86c30a76428447c88ef11e648142e985b920b202540f2821315223d2247cc5c109562284259883fa13641dc34e85168a771b0c25f926509550c5e7c485c11e2a014c0059037095e0c5c85086b5095623cc2e9853b24c6401229dcf891e2a018c94a883e862f3e2478a84df0a76426a0d8c8771dc600cc7c4805f011e022c25781e5062e401402c908d0b821b0c25588f30ba616e482c82131e92056c0d8823f238a0be414f4317a11a017c19090a310ee3b8c019808f095e026c7c4800b1c26383c02d85c10d7612ac2e888eb11e2439c49188f92142137442386c920ee3fbc15686970062123418b84f901b246bc22082ee91f3428c02f800b206e1b4c3a88bd925521e4c42890769143170425c84aa90f71a5c14390df091d21de8468f8910ee17042e889be90ef002c0969036908f1b2434f82af055a0a5c4688294907f002c45090368ab71aac14b44ad887211e4180c41905e5048e0588869108d002e180900500c6002c256814d10a2156a08cc2411341029e47c8f8880170c04802918f2146) (ReplayFast.packedGroup 6 0xa541c886770586109a41fc6f905851dd605386cd1e2a21b485091cd0eea01a48468f89141a20fc42c9173211a002c7518f1500964972506c00b1d4612bc25b8b310dd921b678a800b1d4621b441f84c3211920fe0058ea30096184c7718a0d1fde008c41f4a0d814e0c3c366800b1d46384c70782dd007a0ab414a8a0d00d21aac82c8f8920ee07d4012807690db002c7518f150096002c751885922e6423426189248c27007c0259246814f21b4053861290db002c6568ea28c2721b43098ee300163a8c0938911840e01e2254c0450941029e42c917310da428c05390a10d6212a48464875a37601d2436c00b1d46029c26b90a08c27029c850800b1d46135c309908c907f046c03a474d85aa109a309d0a3014e4284358800b1d460144309811109524604478801d004a248c83b886d21361d3c27489268c27002c75180512146029c85086b1107e007401f803d007641dc7f78f490d12184c0058ea300a21d34430927e8e9b029c85090a30e9a42a43a890370e861a2444e886b227641641628874907f428c0058ea300a2029c85086b1095220fc84d800b1d46014447988f110c6248c6be886d814e42840058ea3004600940108fef20ee3d243558513094616bc48a90a4907f002c75180512146029c85086b10e9e11d441f813509521a0c3448687004223b483b90a51e92233c2d7855709f2128a41fc00b1d46014485180a721421ac423a91810d061a2c09b8fef10da40da23ac6b125b9029e0058ea308ea40dc09980a68a2f1a7426c8516814f002c751908d0982428c8468475206e029c50c9004814f20fc83b90a3211a1aec0058ea3014e384c707806710de46847f7486f808a211a432c0432181145e01f8516907f428c84686bb00163a8c01291808d7b211c7f7424b8d7a48da053c475206e428c0058ea31e2a0bfc08e883f20b2092c46c886f1222401477a80a6849720fc82c8ead00163a8c23a9037023a012c42c886500ea01c41258ee301323aac537ca6f1e913aae1258ee3095e002c7518a951d5a1a740218e4d093e3fbc27c82c70169092e257800b1d4629bc7a4803b049641dc269869d1d553ab60058ea3003a008c0108fef1e92393634f8a6b872a0a5a41fc00b1d4611d481b811d214629ac771883f003a000c01180251fde41dc34f820b1c9a216403c84af09a63aae28b909a9c9b002c751811d05fe012c93d483f94d63b8c0058ea308ea40dc08e90a30096384442c9173211a20fc88049118d7a24426bfc3811afd29ae0058ea308ea40dc08e90a305fe012c00f809914d638460058ea3041601c2706c697091935fe34a82889afb081c03b4a0f8d2e283a23aca6700163a8c23a8ee3211a049c85186bb00163a8c23a8ee31a5f007c8c04cb58d7632d2696c78d09b21bb265ac01f02564602643c4ef0df52d961b783da862b1a4c2d1831488eb002c7518b65003a008c23a8fee96cb321c65a800b1d462d948028d2f10b234b403b4d2fa1461af465a9173211a20fc2544b65990e32d4851800b1d46253c78a8d2d16ca01da696c83f2119333689483ee996b002c751804f009640144a78f14995b01448464c878016081c7514b75a5ae216241fc00b1d4620fc25b803f20ed2d9e00582051d452d9642c917322024232598c69d20ed2c3e03a9191053d2aae0a5878d06d52a56266907694df002c1008ea294d749ec42c4a6984164162533c00b1d4613048464a5b80d2211a528c39504023d22526c00b1d4607d40f49059072a3d22525c2d1084d20fe0058ea3095e12f425b883e9477002c0f78ea288eb0b7423a4a0d862e0b7414a91f10cea19dc1c38e4d0616005415582c30782109a18bc391062d26f62818bbe9267166c2464931a5ae4012473c029058e0a1a435c02f06fe0a2236fc059253d0a06354829684fb444c36e41b18bf6173a0bac0cb0a3d014e0de81668017014c84686df214212fc0d88111001640dc09d81491e2a4a9c84d40538502014c7f780371dc609f414b843d02e909f684686df214212fc35a827d00a63fbc01b86ab0d5241dc85287f9005648d446e91730726474c7c441758502002c86882f31dc6423436f90a1097e1ad413e80531fde00dc0d88111206e0a34473900510d63c5402f81432352426c537876502ea41da473c419083a018c154809107ee0f6c0dd91a890d70bec5cd46df84fa42340298fef03621b7c25984b920ee426c2b291108dbf014c7f78281006e1a7c14b843d04fa06c400590370dbe3c5402f813b01220bcc20c90d710d64164448c46d176921ae7718281087a09f484680531fde0e541088f49046a3e242e8822d0b822c3a36fce0f1c26014c7f7853b200a0a0401b869f052e10f413e81b1001640dc17d86df213605248688b9a8dbf383c70980531fde14ec802869f04fa42340d88111001640dc32992b30e861d4c37686c5214514ee01b8063108d11d634f8294850309f484680531fde00dc14882950d3e1aa41408091080a1fe2140c0531fde1a7c85086b50d5641dc25981b10222002c81b806300c2017c8028f891e2a0bec910427da11a014c7f78037036212bc044827d20ee11d484d81430292137c78a8ee3214200ac04c868905020a5435490a5244a48d2140c6b520ee3b8c01580531fde00dc0d88111058a0a0414b86a9214a48d446e88e122e621a41c980b11f12))))) (q (q (q (ReplayFast.packedGroup 6 0x145c84d811f01da047208dc00b1d463c5426b811b023b047400589111d45047608e900500163a8c78a804b10b2218446c892304f2428435b84d705ce0a8418f829920b109e642c917302263b8c08e90050a2e426c076827885cf2184491811d200a002c75186b709ae1b6a14cc11d200a1adc1738043075a3e2436d815d0d061a2c3438fef214a0e742d782990cae42c40d141139e2a002c7518113003e0474802908d0d8613048c044a98ee61bb21e9c03d05290e6e354829285cf0b9c7a4416b82d63c5218fc6830d161a1c7f790a5008a120a18cc6ab09510b9e0058ea30402002c75180211e2a012c1738a6700ed0b9e53382b190b245cc08e900504f33f7c846416b8016046c751411d85ce428408e90591dea0c640b541f5808239320b5cf8900163a8c0fb8348823b0c6417390a100163a8c78a8775206e0474025816b1fde008c708885b10ba439c44982b11f1207d42d5839b20ee0dec1bf86971e920f4c13c819e8563002c751820502d63fbc78a80a70d9a1dd481b82e721420e6c1bf8f4902ba01a40058ea30046012c08e8e1110b6443c6bf90a510be447c18c87eb215217241d582b121fe077c18f82c38c9242ea0b5c00b1d461dd481b831905ce42841618f15023a029c366804b1c26383c2789077004a384442d885f10ce447c309806914b60abc01e804107563b8c7a4809903fe298c1f883ef10860d040b580b08c27002c75183191f1207d41a4d08d1f1217441a444f18d3e384c707886f008a01a414b908d0ba23e2452683498b82297a18cc2e721420b0c0058ea31e2a1dd481b811d0096079418c8f8909e241dc1a490590b563fbc7d284af00f2423442c85c122e6129a2d5c00b1d461a7408e804b00460e6c1bf8e1107023d2442c90a50b5e010c8b984a1095e497484643498d3a002c751811d014e1b3402586ed0fe21364854908d21361d9c1a444f183ca002c7518f150eea40dc08e804b004a13c4852807110b6439c266923489e30c6417384f1214109e6115824108da09e2278c00b0fde086a1e9c00b1d4600942cc84cd091d0c6605386cd00d20c6415743cd8f460de21cdc00b1d46008c08e804b00e2216c8878d7f214a217c88f87eb215211bc1f9431980163a8c3ba903705ce428477a905900d2079478a811d0096384c70783ab06320f347f78847003a0e6a1e6c00b1d46012c011839b80e2217c88f83ee86330f341e98069014e1b347098e0f0736109c18c82ac873706ec1d5800b1d461dd481b82e72142079478a811d00960e6c83b802500e2217c88f8ef520b2079493a439b88260dec17390a11dea41640348e131c1e1a744378fef07020dfc8528f49008616bc1cd801b09e2128a1cdc03b24dd0b9e2d5800b1d461dd481b8f15023a0b9c0f2807910b245cc025892521190b9e0058ea30eea029c3668e131c1e0e6c7a486131fde1d8c034887d055a0abc82c831f06320f340ff842700163a8c78a9037023a25bc0a7846d007a0b9c52b843705211d8e2d5800b1d463c543ba9037023a0e6c7a482c31f1207a4531896f14b21d942b5909a8c2716ac0058ea31e2a012c3ba9037023a0e6c7a4802100ea216c88782c3014e1b34345915b051241641c290a510fa3e240f48a630ec61fb4854439b8b56002c7518775206e3c5408e80a70d9a012c7098e0f109601a40ae82ad055e0c7c18c83c7079a109c82c839b1fde008c345861300ea216c873910f118e35fc1449077214a0dec895439b80820e6c148844123d9212e2d5800b1d463c543ba9037023a012c7c4894d12ba212c00e8023004a3fbc2ad90769097002c7518f1500961dd481b811d058616ac7c4894d12ba01d442d885d221e224c44c8fef0c2644ec42581ef0482005c531819b068208ac13c48998b56002c7518f1500961dd481b811d00ea216c8738f89129a2574852868700820a5c3559077091e166444c81a092bb429434386d306f6257442d910f16620a245064b3180163a8c3698023141b3fbc1ca87f892bb002c751807500f2008c5268fee929b3e240058ea30eea40dc78a811d009622f47f780230d1625341bd83990512416444e81f510c201c24a6cf150eea40dc45e8fef0c2622647c486d300163a8c0d085af211a1744273894c8c27002c751803b00863b8c83b86bd099e22744308612917b0104354839d052d226600b884b9f12002c75180a70d9a3c544ae81ef109521b601f849c8d7b1a2c47346578d56011425143178cee01d2161c7431e2a1dd481b80a7058642843b98771213642a418b905900163a8c08e804b211a0d260058ea3097a3ab41a48074862f002c751811d009611bc18b8069211a3e2425e81f500f20d2642e88cf0cad0c5e0058ea3014e1b347098e0f055a0be41a488bd10c2384400e80230d790b0e0058ea3023a029c36682c3062e32fa33bc86111310c5e0058ea3009601a48468f8909861ad40fa91a68587002c7518743023a029c366804b1c26383c82c82c305560abc18f8319211a005c00783bb1fde0c5c213838706f219e414b42c3a0b2002c7518743023a029c39a82c2862f002c751804b07763fbc18b86771dc50eee35a84c310d90b0e1dd83c1014e1b340058ea300960ab400a800f211a130c35a82c31fde21b6011868b10e90b0e7098e0f058619dc77183170e9919de35a800b1d46130c69742c38522) (ReplayFast.packedGroup 6 0x273c1298ad3087618a44198c0910720fec4a68bf708ae2f9407187210c76211c602463b8c76114c3e28810906718a44198f269ea710dc200847c9ea3019c15442cf866e0ad438080af059d3d36390880f88a618ec4074769903e14fc2b087690e0232c2793c6410cc12a563318b6b095a3c8c7938a95080e10ec1a98c2e9e9313d4051435388ae0d4c23c4f279e9220bc7934f49880e3d2422d847d08762a527a4c40709020d4c7938b9a9e5f062c11a4f27952a3bf4664844f0c763c9c6034f2d8a8a24e2793ccc1196220843808f269e571a9414a4f278a8a2a2a791c83914b53bee22b8efa9e4323d441c814b0cc93c7e33e92489e2b18a41d44113856a044a5e2c3c700d243fa545c337141920460d68811216e090a331cb6b0cc620e4545825d1981198e78a8b6b1516096412e8a13178a18a43314f1b880611f278bc06905513c565458b6b04a22c52780c625108d3bfe21d847c9dfb03248774efb86a6435a77bc2b5066e0b3a779c641105a1982778c6291c253bbe2b881549d7b13d475e4eed854a476a385c70f0e161a02775c835127715b433248fb88aa23ea47ac407250512b62568b6a8beb24e43b485f511ea24ea5aac441018e08d40be81890ece17fc03e801b23522d540a080a29dcf15ec313865e9d8b030c7624ee584aa2c52771c721101d3b1605c801a9d7f20b452d4ebd81e6028a75bc6a309413ab61318cc0895b12b41318cc1095a097c12a8a131afa2c52256c4ad1911383e41a8e0e9d57064c2da4ea38c523e54856803b017a05f400d4e4d8d4e127a709c63f0ada197a6bec4411af938462bd865e8b1f163c0b34e0f8b0a19926bec6290ecd32fe203847896ab031c11a8cbf05e5285641c8a15162e2946314895c929b101c23e44ad929a29445aa84ad06b229be6608261142512b65b38cc104ae2c5421c84790832284c53780c7046a12b465fc2ed031232b6352829696cf09846604b55880e2532449c439069a224a598c58b0b992a9641b8cc4952b330412b8b1494df33045098257162a062c534c0c70469299e1ad8a63906e297e203848094b715bc33246638ade198a528c94d1072282c526840709020d645094a4d84a62c52523c193074528ee31283a8941b1c8449c42338b2e08ca309c6790c25282e314883912bb18fc330494d95160794128825d129a2574660920b0ece2c5249cc939101d257612c8a1291eb23d4284494d88721104552894d04ce0954523494d94fa09445aa49318c86430a44cc8010f8a0db444c491188aa0ff423e47a388c61e8a465c3a7118f107417748b58b1616c2456c1992159226646988109127115c23f486f8f8a2032425c8390ee9211e31e86608c3f10c430f80af108705cc11747a381f649aa3bac6250cc11d9e063823a8ec70bb415e87128df3010c94646138cfe1c4a2e4c04105210a4e34f82928b5718a487045a38c5208ea1fdc45507f611f2278c45d12120cba206c04f09821b0c03b917d09550e462cf85f1220e00bc471922c86931a7c190c03705290c7e6bf838119990c560188d7f21be48d2119c03b0346088c1198614860b019485e42b18d860a7a14cc15f06f107be324914c81db049c03c40a78d6e013c95782a106da112c18288b50819002e05380ed0a5a002c84641d98c822062005d09b03b23fbc05380ed04f240143618a6700163a8c011813523010766053800b1d460764257908d098612f4850909b0d8a1a7c25441d9a11a07bc05380ed04f240147098e0f0532428434f82b11e920c8418f83491f1213c41c383970722429418a82952352109c12283c3080a076218ac00b1d460084022831520ed13c6190800b1d460ac47a480210532428434f80a701da09e48028297008a41dc3f7831521490d260058ea305623d2401080a701da09e4802804f03d2498218fc32100163a8c1588f4900420a64850869f014e1b140768279200a1b0c0f7804f1c26383c0098297070e0e5c1c8831f1f1207a403b8859064745cc1c9431f803205943d486810df2109c1918245063e043a190c00b1d460ac47a48021014e03b413c9005009e41640ff926085cf168c50542b18532428405381ef00163a8c0768279200a013c0208e4d20b20ac40ae82e710b22d9c278807685cf029c076827912610a660058ea305320d241908f49008222f41ca90a5052e1a1c17343218532029c0768279200a002c751804f06410d2614c80a701da09e4802800b1d46013c158834903de03b40058ea3117a05748528687228613c6012801f20ee3b8c04d911c8533002c7518a6900163a8c5288298863f04448c0429983ca28ec7c48a6f03de002c75180a701da09e4802804f0082057414b8683121907be0058ea301da01947c481ef01da0194846800b1d460a6485084c30562029c13c9005063e002c75184c3009e0e541a4cf4906430084930431f80163a8c84682992142003c14b868305cf1aac83b802522850ac605380ed04f240147c4929920b10a6605380ed04f2401484680651f12003c34f829706f6293414c90590b720eb48aa4299801e1a7c07680651f120a5c52680ed00ca10141a4427980ce0c820b5c6b70db5047635b915882370eb41208b3481db05ac0058ea302363c5402580ed20ee009415880748237002c75180ed1529044e46588ad059d03b60898ee31e2a002c751811b2142)) (q (ReplayFast.packedGroup 6 0xba41d3529b90564732948d26f074d4a0e213927f857a1a02525c43d070e292a93ec03f094549ee00c81de973b0ce45ce527980c60aa293ac64f08ce2072939c1990479489e3169226915b10fc45647cf832616da395c7cf0e550a9e3409267054e0f62937c41d05e949b617882f505720da2933c7cf0fb21a028f3c7290e5e1a02398c43f21591cae39587310d012a2e2288a8a96ab487c5aa51a79046479a1dcc4b50771166e26b859aa217137c8d34475897611d2802c4cd2215049609290049f7313047dc4a25898e2892932c4cb25454936265924ca48312d4920471d80221c72771c4511dc5488e31692229f6f1ac47db519b84b2466a916c6871f1d464634a91909f770ce47dd4a4d8b162932381c2770e0501c60108070993b045c64e452589ae1492696c69d1a59228602d88a0941f00a4507487b806221ea017c02f2459498e02a926290df113443752158c7e48523e5c64b0f9538360188e0c85630174158525d899a49b2173c02f05cd2f161078bc48ecf11043b348ad8c5a22b2929c69f052d492622c926a8e4b1d2c35d82ff0de21c9247bc22311ed491e21d8238871f1934912415f871e057a16cc6a705b119a60228668a43b137490e523f88b23ab291bc6430cc148be888898f05d9489e856823b0136065a437c63910dd15e631385790cb916ae38085aaa44b118c086824ea4470664910c7bd0b693a8e2208ea2a43f031c54a521b8c0208f290bc7d507b5485631385610cb9483629c85ff0cb9003604c80270019482e07e8150a40f19348fbc0fd2175479e2248721067624e28f2c64f08ce2062755c7bd1d5547760e0845f07ad473639980dea38742ec1fd47d1887a231c1d047cb8e761f4440a47378c5e08ea396c7370d01176e3e887ca8817119c32780df10321cb43e543b9804a1a248a186b50d12479c012891d1236439c8b9848f0bb63e621dbc3b908160eda1e6c0230d16450a0afc15f079946fe02792ae8b371a242cd926c85b3010c16c4fb78d0a3eda8ddc0310d2e123a8d3c6c925a615f437651a180c2057410681dea337094412e8990a3230e14144447580ba11d28c1c55f23dd45fe1d69164a2c3144438950df8d2e00c486f495980ba25628afc77f0e2544e634c8712a1bf123486f82869f2313647c841ff90d607fc90d889ca25709bc1318a2e946b095c51a510b8402442a435c69710d544a63b283baa24f007c939512589f24456344848ca1df144488850c1807a4302875c59d18b542a602090a8a1c3011485450d381fe0542868c03b02a13fb63c086c91fd9430635282e9052942f61ff82aea16f050429a50b3806e42a616f8f2a8103020400d50a585f6090459950a3909e14f2850c32f06c9426e0a492f8912f225c143508d809e01d213dc4c704f541de1e382a88907120c14b9059872a16d281bc9a704a2264246bc8b111ad401625d929c996b12f465a48b785fa22dc1254ff18766306a7f7c25512fd05e61eb83ad172d00360068178934b173412085c113493fb634c86ec969f2d3c0718c1a9f131a8c01c84db1f113fae13c85349fd300d410c49cf9412262405789ce9fcf25fc4dd80af135d3f4e1c08b80816b219c05a4fcd85da1c627e5c1ff06fe29d2622c04f188a092a7e0c76b0e253ef634c84fb0dd927264e48fbb139a0cdc5014fbb86660cec4ea49c9939227841a089da9f7301448bf90ae9f6b14b419243bb80a20eea7d8c05d21a53e7623c846d045a2aea7cdc04323d93e6602884aa9f2f1bcc8c94f938ad6055a7c8c6a31f113e3e35986da9f13144424f4f63824e01ca659c80b19653d8633d871a9ebf1b243764f5d875e2e82206c5bf081907a63a286d6824704b40914071809a07a40384f5b8132045c05a487580a21d6434284c30d6a21d264ec507193924d647889349eb30f1c9084f5585fe045c1a34f2f85fa2dfa420c4af10810a0e141913a9e4f44ec5f2d10f123a1b5a2dec5bf0b7a496a386c27717c91c26384870d0d013c8635186a10b611bde40386f70c291c0e137827512d51bfe0e681d3003516ae38186ff0b55075622f864903aa453277fc45f0382091a772c64903860922756c64903864532604c45f03a2091a48cc56312312fde4c38257133d2f96136826115452d9e27685228b5742cc36c43fb87f62dac2d58ead19112c4e0c583a4865b1f4c323881886530cb420c8328954b063489f4a95887e3cba537c22f014a0542526c18d0b6524ee0e3821a8cc719044168465103518ee31490ca8b570fec5b5863b191218a41d485aa8c773b9464445ab84be284a1fdcb6b0cc618ec52683fb095a10ec49d43fb87f62dac331863b0b5624ee5268b131072094c332856f142116ae5b586630c762934256c83b12750fee2568b6b0cc618ec5268629215a05f40c485ab080e23d441c8811108e3c8433283fb08ae0d942bc80d9002a023c0f1821a949b101c5268aa5090129365b38cc506be284a50ac59302cd18ee5b58a950c7629ba419c45706c918ee54a8b6b0c7620cc526463b952a18ec50a4ad3806a023a526ca4d1425258e41c884690ab115c42a463b8c761c845b58663152a284c617825308ae2c5442ac43b1023101c4084769880e3bfa31dc4ad16d6198c54a863b101e284c129920b0c7e1da2408c83908f9203e19888f48ed3198432f881f101e258c42a87688c77) (q (ReplayFast.packedGroup 6 0x10f401f804325213b368db82f105de00ec9874bf79d9a141c809470d8e1a2fdc137826312f94f6e4d793daa7e344441cb85b6a7cf4ad421353db97324f9c5c249afa7b626ba4ccc999166e0ce4599473781921cda9f6d3ed136e4fbe1308b36a7db098c9f5c277133131160948c44a7d3151c5df53e7866a26da9f0c571018e055a9efc65123724f849ef53e5847a006c9f1c5fd02cd4f8612e8275133d4f7e4b6826312e14f76305853c935f26bc4d853db867e0ce45bf5369a6d21bfa93dc01524f526be19989aea7b303f477253d7802e003c0d1538b81fa3bfa3dac7b5271544ce27680cb0aca44ca457cef7115e3b8a9eac45f240d4f4e07e8a82968343dc10e4a6d9682094453642d385a617e28fbc64d08b247da9e8c36d10912ee60e282a507b90f3e5bc8bb886170f3c1854a4d8c5a29320ffc02503fd4c8e21d932296f3097c5bc416382c6109a9e7c03304394f365d98ba907ca2ee29e5c0cd2243062411a416387a2058a169d1e508764d44233864f229a0f2c99c8a8301be088c4018163084e02841698235065a44829e4d16b1c5604b472d53c7842245329e2d38d26494f0e01b808a9653006400b810e82c7058c3d24843965209ac65247a58f4a0de2310c4330c42210a9e0c2a924f201a410a53bf8d421efa067c62f0312033a42bc85710dd4e763de8a4692a70ad49ce41ad835a254a9dec1c700be086a959c44125654eee8788364929b11644a6491188722442419c83308f9033e0678236a77343c45bc53b7807e47022c8c7cd0b22172a9dace5d097e3962915c645044618bc276922b019e02fc37f81ef083618542c983c523dd4ece3e687d70e154d561e293550035212615a8431109117e621d85f8a763256c37993a4a75f1f6c3fb48f78c9a18bc47b84ed219e4aba9d6c6a50e254eae3e9923283a307441ed493d8076066a3d3c7a70b260de22cac45d127906de2ca87a88367006400980d6801306dc00481b28f231e642968790a7531f6c3fd50ed88b243b265fc459197d4e9e01980d6a74b19d43a053a386ea0f6a9d0c4c10d8646729cfc71f065d213602e884d05610c6e417881881430c6c050539d88961c8431c889892a711343e2895310dd4e6e17686a527350c76177803d24a50c1e183831ca73700dc14b53998fb607242e853978d3e0bc29cac7b90ff94e4e2c591fca7231b1c3ee455b808a156a9c7c457069a11ea9c6c013002e022a9c5c7b90d014e2617982ef050300f414047b38082453a3d7c03d00760e7a335c7b30cd61eba990d381264203629c3c6f50a794e16007819ca7070e8c02083a0a703005400780d8a6ff00cc969537d887e4dea9bad375006e0e7a9bdc18b07a62a52989c64526254aa601d92a8a6f31a8438a5377857e3d22279c4f307d94dd61cf936b05294dce3528714a6e30dbc3dd87b7054d49c64039270a6df1ce439e868083a307440e5801aa6db04341c79353a61601a4192530ba6a60caa88dc62b223520fe2ff84f525490286050883ea55f1934985471d915a10fc111862f14ee23dc38e92af0e610f4e9b583d3073d4dae1cf86a907454da627a853ca61b19349865367887e06541d2803d0469235601a819c8a1323542845365903e47322fac45b0be94d8e4178f52a6c31bac3fe535f88b242ea9aec7bb0f6e479a85ac45921694d6e32690c2a60b15a49825359a67a220c1ed5357906e0d92418c60d0c0216ca2fac83125b915262a4833d08a21c842fa531d80664c729aac1bf25894d4e39e82af06493bb60e28eec871b10741c682ee973b2e745dc42e985d208f216bc43d070e0b5a9a8c45908f94d3e3668740a69b18149a5c0bd01454d263de9118a68f0f1496253458b221f343db92bea6871c2c9a0d2b70d014cfe06f87e724e94cf61b783d685af0b5c213533b8c9a4ce68a6806521754cde21e8195019a08d299ac08b266600d411a53338066022a998c5fb0bfe14f290dc0330119292e21e8a4b05ba0e5490d532f92be21ba996c05f011e00440874a91a4222a42994c5970c29206e32587cb0e5a206a8eec1c126524772995c64d229a4c0c85d532987b61b3c1568067048d4c9e1b787d507b14c9603081de876f23041db532388b611f2990c01303bd4c7e03182aea63b005406b531b895e1b6a98cc59d208d4c5e31c8ee2a4e718b493953158b16488a989c7050b994c460ef837102ba0e7a987c41d074d4c3620b837126170f1485d53098f7a064c1d253078d961f72937c43d24de0e7a982c6eb09d14c0e0dc83c48e4f1b14340440b81be1c9c205530185824ada97fc41905e94b7639992dca5fb017c032821682f7071c2e8417782f600140bb52f183860e3a976c507207d4ba630b90caa5cf201c15e8426a5cb10f414687bb07411f1e0df87c6a5bf017c04752b381a64aca2c7c1b90b1d0f1608483c4a5bb192c40d487790ee0862963c58b23f5041e08392c6a5b70a2c0c783a49163400c7c183ad20ad222645888888aeb15d44a552d5a38a003c8e052d180d20ab2966c183032a006a965c6690b6d4b1e080801aa58705fc00d52bf86e61ea295dc3a10746010414a52b789e61bea95ac37100351fd63dd87f4a56718bc11e52af8306006a5c7c33f171d4aa601e83a6a54f00fc27552a5a15a4a9411d487390e6109a952c03b01b14a8e21f929f847642b401d91c0a53b) (ReplayFast.packedGroup 6 0x4c143b687770ee219342b491ef236e25c48f39345149515a60ce82ab03324c143b687290e5e1ddc3b8864d0fda1f9c8f7870512da4afc4b88680833306742b4819d05564c143268919087a1b044bb85370f7a1e0c3e891cf0516064c0cc90bb258a106422f936905e649ec46349778d820aac0ce864d12ee4c1448c91b70a6e1e0c4b8853d0c16292c9a285cb0fae0af2525ca4b1782175c5e14a4b8bc617745e749718f7625c24bbc7890dc21b9c3f287eb0a72182c95f82bc91970664465496d92da1272360c405106e1b024b8c28d0d590af634082bd26851b0646d8531936e0e7613a896e85d310f41ca82e885574c14298864d033a1ef45258777055647bc792870512ed0aae52587790e5e1cd43bb87710eda14c43de8837033a193498283f90fce0aac9ed91ef12e240b4819902b1cb640c47f986c10f3a135c1ce4a4b8a621ef441b93050c9a067448c8a4b0a7a182c2ff8977a80a25da525c64d080a14f430592230e0520fe30585ff0b6914c60ce85310eda1e0c29b4531a81a067429887770ac610fc326883f0a7914c641b94030a620674326843f2176105c9bd8cd7245620fc29a4977a1761d3620b840f07411cc61b991e68b57013c8de45318a620674326935f080a1c0a298c19d0a621de42b4c78f0a6d14c620287e70fe21fb441b864d033a1d0c87885310eee13a48f793db2336194c819902b2062396c80986b30b3514c63c9856911b62fdc13a89750bc625ca1cecbbf0b562e1a06cc019002603621c6d3f10a61067641b9403033a1cc41c6935d27da040c084839c8e630e340ce87790e521cbc3b684050fce1fb438193df087a1d3420c82ef051a0e5439885fd257e1a023a6d33704461d344658183255d14c621e8ecc871b06743bc8a810a620e3485a8a4a8a6320dc298870d28164f7a298c837020604242989273280514c641b9403106e2a040ce8531281625dc0ce87770ee213a2540c837150222b4a014a81950220dc20293de950306742988103021220dc20287e7260a2a0493987029f8f16fc7e35273887e18bc99451cf8fa244442db51a38c0e1844299438d906e0e320e8c437234506760ce81d1106e292e45690c50e0525ae21f9272918f035c14588c70f5d14ae328896a871b22b438641d1880a067445688370e05067641b838d033a4b949ef419d871a20dc0e8819c873b4cdca04419d833a0424081838d0a5620dc381843d266e502495a9341087a0b741ce438d906e10149ef852b033a1fb420288370212040c381843d266e4ad41c692cd074d0e361128a4b048a473a0cec19d070f101441b81d1843a062ca01419d906e4f7c41b87030a564cdc1c3819d0f124c142b191b70f060424081883728121edc3dd87df071a040c086822503a24a0c9b393fca5074a8c36893c9250506760848103070e20dc295819d0f264a7438141d19ea2117c0e853678bd2178c52e529d887a4cdca0492b5253a4d06966839ea53b43041cec39d0469067608481030dc21f943f5877d0fa20a2ca04819c870f20dc9ef87f10fda1f9c1fc88370a560434081810905524a743c18703087a4cdc1c3839503060bbc20c92ae870f1b4421e8731046a232c2fe82d5051a0e1c3d49340a53b1e4c3819337256a4b3421e929d0469473e16e91ce8e9b10f41c383950e6208d4300874ca6534b3485652f383160872951cdaf19ee36cc1dc8dac8a5714ac41b92a3080a4b9610e818b0e194a8e20289bb04393cc6352871a8a5720dc9ef852b021220dc38e870297ef2a142f489fa8a5720dc9828f3117ee14ac9ef89778206042438192a30bfa4b943ef8976a5cb4b943814bf7906e4f7c9828f31236e20dc086810302120d849ed8bf712e2396c815900b202608142678a5897ef20dc3f58bf725cb4d9ca044f31906e4c143f38f310a562a0638192a30bfa25de2e58a8104ea09dc4b985dd12ed3cc641b93df0fe220dc982810d020604241b093db0f26500c9fa92cd12e23cc28e7c43f259a4ad49f240538b26014a8bdd1cf22f52fde3be914101b645ac4c492e50a822fdc81652e5931609bc4fe497192e24fa44dc51b7a222126c42286a70749401634d869f07413cc67988e5b200a404a8cdd32909392a065408a7f0bbe324a540c5e50bae2a0266bd2f31526177c66b496d808a46da4b5c66712d61944333896d04d225f24b5d19b04ae25aa713ce271caa04c4736438d887a0e328e7c26d04c22a720dbce2b1d2a141c73c419d887a040c95a92e5074606740db91cea81b20dca0151cfa39e4f2620c9342a65310fc0ca803f046945ae9e4916b025e04e4712437186e210841b99328a817062c202821ca81310fc95a92cd0745501e3d780dc818b031400d43218d4a0c82029c37100a53d8633a8f60a80b4444a0253f1872a4fc2a02c5b3073a16c24c4c98913f609b457f498984ee09bc4c45403a7fe50064db826d15754ffe13b826f12fd4ff64dc8b9b06722ed2941c43d25054fde9fb826327f709bc54e53f98c3a186458f52eda5da41529fbd12b166d4b0e01d92c2a51f098c895c2571575232e21e88ca948b4a3c2994a35a25628d48958a4504d22a8a895c275225528d612e8a34a7eb1a8c24d527d8d4649f29f9c03525860242987c21304221c5a948c03725bd26ee0c7817f078925c62a6854113751c0e3288703034a261c1348970a36f)))) (q (q (ReplayFast.packedGroup 6 0x2aac3ae814d06d20dac94e82f9058a1d6c2598e7e8eb741ac83e8381050a225444d88d9223e0ac41f7875b1ff12aae26284b920d51d7683884b321011d6e1d5931e8dbf1c343f287e10fd21a0c374869f0d321a742f493411f7e2aac462910f1c921b7c7e7875b096600c48298d7f21291d6e823907d20360e0416482848dbf1d6c3ae90070dbe40647d0901307022c4a724ce711c9e12cc8268fd51c92422a727d0652086405c7e49075097211bc473838120de3b741428149068626da555cfbf0d3a1a6434f87e90fc21f947278e711556410c80b8fc920ea11bc1c0820907e52aae259904d1faa2aac8454e71a0f212cc8474e4f8e1a3efc9a0869d0d3e1a0c3f487e10d8e1f947278fcf1ce212cc8298e7f95564252738d06b208e41f480d838105920a1444a88d904120fcc1f7833b07560ac498f8ff89c9f1c347df93410d3a1a7c37486830fd21f843ad875d200e1b7c8098fa120320e045898e4f11352c4e7d08fe5050a3b241628b128dbf12cc7d18aab204919be3d8866f0dbd2c4e0a480d5012a2c4c5d54e49806235fa3a6c47117791c367df869d0d3e1a0c3f487e10fca1d3438684b31d1a4a0c9808aab806216741c0924b1afd1c363f287e10fd21a0c34f869d0bd24d047df86990e1a1d347418e691c9239fc3ae875b0702395c73c8aab1136447c727c9450cd6179c2ec83f317b6208c3e98be095573f941428e29058a2aaa3a6c4c1099a3f14833903d0416008c1c082891136447c1f9847120d51c3638684c1099a4192386ce711d42393c73e859d070200c4335851fa32e0a220bacfbf268217a434e86990dce1fa40ba836b029a051c98c851f191d05d67df93410bd21a7434c87e90e9a323c3868175140a153c804470d8bd21d3464786e70fca05341b4921521621c34652474d9f7e4d042f4869d0dce1a7c37487e90fc21f9427c9045263205341b485870572180c3a68c9918923ecc24383851e6a294495f53198a86402681f84b32091401e80384b3201148ae1358b2e8e9b1ba404a86990d3e1fa43f083a5087a2c4c0c7820d05ea023c3a6931ca01b07cc71f4fe9a01a16748034fbf8dd22f227d9cfbf0b3a3eca3a6c7e90fc21a7c3a6869d0d321ba433c86c70fca189c9158ef3108e3fa499e87dca09f4c6482f5045a08a12cc827534384d62caa412c82519c94d063738bdea65309545bd4fe99e723fa410d53279ffe12cc7fc53099cae12cc72c53019cd212cc73552e59982208466452cb84ae2b7a941ce490966392a84cc26d155d32be9a8848108720d92508d0990b3a41ba2a6c54d1422150450d454d8a9a151c65750a7a506429a95fd3d715a5035606a92f88923239424852b9a6a20fea915c57b245528262a5855114114aa6049909f0702415a866c59d21993fa67f492d2a547005c9c2529d83ca025494e820b099a411a94ece8309663a42941c59d20f117a63f087e50d3a1ba45e485e9250629948ea860317aa17645ed923f108e2cfc3148ac904a615bc4e252838bce17845ea8bdb116b189445a46038c4a180a2f4cbc917ba17742f485e317b629945ea923f248e49f659f927384ae2b225c9c7011725492e8cb866aa457189c925865c8c0716c430186609f9f3f642598fcea26f189485c50b58022003c0438b409ddf3c8438988072571291e2b3915c92330dbc1fb8a468e1b43c4386481788ca205a339c801056a234c77142e980ce44da0ccc1990ae2246477786730fe222b427490b485af088c16b860105d104961fc932680af015c092458f828e4dfa0c0c1810b1d488e3129236a32300b48c851cf820a4dda8cdc7392601243602e890c9133113444c490b80ca242a818c43f259a4ad41d34919923206642b88673206124660cc88370ce6246407e8a34923306642b8919b0ef23bbc41b86730fda054451a85710c9a24649038539082e103c27a92a901b929fe53f8c830bca29f253fc5e90bc629fa60cc44d18313bbe0cc8eef06ba4f840cc85710ce63bbc818c35d106e28d407e81549ddf3bbc3bc8673033215c40ab815501fa03e40798a9d01822a749ae9408953b40c45208269153940ce3ed85ca9ddf0664819835f0ce63bbc07e80f901e604f451a843f259a08d2522c645148940ce0cc857102aa03cc07c8157233610fc06080c9256a40cc1e9519b906e06642b8815501fa19cc51a49198c9a03f448c50b594b217a42f28bc094b329742f18a58a0674b34a03503184ae0974518502b874221941cf4673880a0664979867301fa20dc9fb419d83261ef40ce4ecd83261ef49658a808ce719cc3bc8ecc8ce7066441b86731dde03f409e8a9527ed3bbe0cc85710a6d19ce339883703323b3407e8a7727ed3b3677781988ce70664339921f106e15c40aa80fd27ed2fde0c7828b073d19ce20281990ae2055c0aa809b043a063c3394a81880a4c22525c015001e0372029c17f00a525de35384a292e318d431b89ac919701a48ec48c78c0e184429c43878c8a17320ccc38703311cc630193dc81ab005400780d48e5f30cc2eb8c348e53175c65046c196ee175c5b94199833220dc9ef4569807e127a1c6c51924f90aae79c85ca833b10f43e883a3051a1cc20ccc1990ef20aac3b687770c9a067498285690f7a0e343e891ef1e4a1c14a02438d8f7a1de43b687770c9a47bc1c693f1119515a60ce82ab0332) (ReplayFast.packedGroup 6 0x56c0cec19d052b133483541b5895e05d43f286c70fc201cc0ad819d09a605d424f86c70dda1f942b19080833b1f94748415b895e1bb43a180d50942127c2cc84f9097213047548e970a2e3e4469687731c5e3a947338ea705961a343788707125624bc4a2885311ce3944929829506f610f43d882f30f3649fa06ac4b309823a0a039c1750d8e12bc37680030fd21f843f2807301aa045c3bf877310e212cc80d907b090211b410484b3203637746ef907d1ce2056c929853b06f64c9c1f9805d22a6092a0adcfcf05920e045c287d11745045e25c875c81ab01cc0ba86c70fca035425786ed20d613143ae88710ee6426c0a4902900be018c78883291ffe0bec09089b081ab01cc0ba86c7095e1bb43f087e520d642547708693098a1674015875d10e21dfc3b99029211e42444898507092224b2039c1750d8e12bc37684a1093e01cc06a811702b61c44899415b8fca1f8484a81750d8e1bb424f81170afa128400183491fb20e0434a8ee1005218ac2cc8d7f113625143d8879b0d021c242778520822f05d425087e525a6124c04a92df1ffe3c4402480611f02000c1d687e51dc205d43f081e5212a045c14b8fd900520c7a08bc1e50b320dec0c98f4702b6003206ac073095e05d424f84a10d8e1bb43f487e50a2e146406a8fd90692494c36f80cb0f2a067404a40d5895e01cc0ba849f0a32000c3f087e501aa0b1406592d3092602547ff9095211e01840f2868d07023e0414283ad1999035625780730a2e05d425087e1022e025496f80d50e0a47ea08bc175093e146400187e90fca051c24090290aaa423a039c4af02ea127c00187e90fc21f9403985170972427c08b855d01260d2406581b48abb145c28c909d036a051c0659035090215561648554836b4b4c249809500c207947c188b10b8206d22aac46d170901ce25784b900e605d424f84a10c561b1c37687e100c2124c048857d041a24dc41f858d0e121482039c0030fd21b1c3f280731f0607e42e0855507564c7c45845558fca1f843f48175022e3e0c84f8003036b016c6fd8dfd07de2314461910f11b221fc2dc81b52006001429d8d7f0125045e1bd8297255101ce0ba849f0d8e158c376400382ea1fa436387e50aaa000c25786ed0aba127c0398e7520a612e482b88711f12145c88587730afa403c82d8ed71fee417424992df00c23c247ba81171149157601c8e7500e7130482940038aaa1fa43f087e520be05d436380031cea13743a680730bd23dd4030921d09f2137401c86ed092602443a1857d03ca415c32985f10aba233c48345e980e61f943f48555000639d482981750fc2417c26e874d243a13e401c86c70b821bb43a185e900c63fdc36186710ec223b40f288cf012a15f42ab90568bd302440f287610d861aec7fb905d263e1cac44140738fca1fa42aa80031cea414c0ba87e120be13743a6803902224b4c7fb86c300e63dd43b080e983ca0252039c1110aaa1f943f48003137e39d2001c5550fca1fa436386031eea07dc02680031dae007c0748073025604a482b8d2d201d03a63f287e90c063dd482985c1009a3162001c7e50fd2180c7ba90530b8201340fb875b0bd23c2425388ed11de23cc909920510c601cc001800501d206d443d82f9075648e47fb45e98fca1fa42aa851720ae180c7ba90530b821f8482f8175110a1d342f4890322e619c44508ff70d7609e482e48858eb61f943f485550a2e415c3018f7520a617040fb86c70dd621ec7fb894f00ce0abc13c900f0fb641743a98bd890f74a1c338475b8fca1fa42aa8517026a415a3a6c5990b4212840218f3c8c071fa43f290530aaa1fa43f087e520be05d479c8ff70c0616642d08f3d0086128c25084f909b2415c09a86531109180e3f287e91e723fdc30192d71205180e3f287e91e723fdc2aa87e90fca2dd402886028e4b008c03a46df85ba19a2301c2070be2194c82b85171dae007c7b145e983ee17042f645558fca1fa482387e120be155473a925d11c6441c46e91730bd2413c82986030ce217b47fb81f71e723dd2301ce7524ba23748b985c11eea3ce47ef8ff68aab17a43f287e10fd2413c823905f02ea1b1c2aa900f0c0621c482b46038d26180c82985c11eea3ce47fb86df11d6439c2449235005e14040188f3d20b642a47e146df9fbe414a301c6030ca617aa301c693120a439c24492350a02140c018905b1dae43047e145558fd21f9430190570ca61552338c6c3233115563f287e10fd2413c82f90470d2617a430190570ce23b5c281848911c2233c09885548ce31f943f4860320ae17a43f09047006619c482d905f21823f0c018923511ba1b7c7fb92d720a51b7e79c8f750ca607cc86646718fca1fa430190570bd21f8482f90470d26413c3af8501091223844718929128a1b7c38386710f620dec39292531f851c963f287e10fd2413c82385e910f61b7e16282c906923f0a301c5e90fd21f843f2905f208e1a4c0ba86c709be1bb43bf877320b641743418ed70292180a341c50700564394489460380664b7c8298f09220224d439245e98fd21f9430141758fd21f9434e8fbf0bd205d4301d0530966411a0bac5e90dbe1c347df93410d3a1f843f281751046209c5f08bdd0fa62f6c2ec860317a917a636f870d1f7e17a434e86e70d3e1ba434187e90fc21b1c3f2874d1f9e)) (q (ReplayFast.packedGroup 6 0xb06403915e801b1eb4160868d0d8e1b242ad837b095e0c64006860708361084306886303ea064c1ec85cb12ae26642608d0c9333130467c8cf50b7e08241d78a7a92af33fc6f68d9b1b82081c4ab44a98d8a12a24c8c6110c021474860851a92f325e467f84d31bc125e626084b91a01218e300860d24411eb63d6800d109b34142608de48f5b0034333c4d70b8b12fc67f44c390c633fc25a8cfa8583003441f42a38cce14ac81b8978834b4f7c8dc89791402096c4d34179834a1c0c4bc8a0104ce264208cd1791a02130c6f0400d806e05e4929855b001a1d746f2409982920534179400d82f2156c20d800d00be181c030824f00c6026425982c11ac902660bc855b006e494c04c82970d4a0a4420d800d00be181c030824f0c2218040a682dd0a460a8c25a8dff1a7635ac08c8d2085471d746e94179801a017c303861102f214d2146c9412221026625d809882f3003402f806100c612bc1468095029a0a8c25f81788583106c21183251b3234dc8528dac82f3003402f806300c20a342578095029205344038611100a181c0bc82c11ad505e630388070c2220140bc82c11b3d05e6151841b08460c9440388050c0e108430681791a7634cc34f86810d8e1b141f085d51a7e1eb469e4179900e2014120817905f60c0c6d98db70d3e1c9a0bcc41b08460c9420d8607049e180420a823b154217146908179045a0e546a945c58c0e201c308880505810a8e20d8423064a181c1278d391b36359c8528dae851b003402f8607100e1844402828d05463794160c69f13321a02151c00d00c2359c0318d9b00be34e403e81e506f6181c20d84210e560a8c12783e3075a0f5c4da8b3501c6455a146c4bf05190a8e25786010c1a1d743e48319228a4162146c00d00fa017c030806300920a344268d3b1b3e35ac2e282f9054610146e242a38d8607941d682a3114e481412082c08b8b35ac6cf8d3b0836181c12788071006108430689c10ef61d041b486cb08020f8470285d51b8a17141d78b4f13e9270630386110a792136006805f095e1844303869f21450a36006807d00be181c03080630c220a3442689998d8a14f2426c41b08460c94303824f1a7636cc6cf8d6b05f605e42008241133105e66b58d9f083610840bc8dc4851b106c211800d00be018c192807d100e2014340869f051a36cc86b93da82b3379404ccdd3096237c2006c4af006e023c2118611001a2704013d09b0286028a006c037095e02440f2808f0846105420d84210c1a006c0ac8a3d1382426c0a189bf06f64fcc0b3821103764dd498582f327823e240138d9b1a3a34e46e78d4f00aa0032013c4b31a3634dc6cc8dad1a9a009c04c82fb1099270625780370122180430689c10ab63aac18c4a8989a212e46f24a3d895e184430090b3029a051c29091111383270426284b31bc127066e784b91ba126fe211841505220a5c35282f2928b13446d849418c22180487086df0a4124d63ce87b1122e2502497c20307dd04662838115023124b62628df0801b167c006434b923e22ec236834a925716fc2524913900e491436e8743121e244c89e8df522c23822489c8071b6a45846d8490f8eca1d3c6db43d5900a200c36783d50fb9241e17e8c2e920b201c3a187650eb234048b08d0691e7378426a86d90eca36ba292c8f3009e36bc95e8db9233e1aac40283970f7e16bc2928d4891e7013c48d9173124a36ba473c91b25ae36ba462c6d91fb6423243dc9591a76019434686af02ba447404d8d21003e049c8c0403d807a0b7409e91c08f0f1e1c43d48c3803e008468848b180ca2432452c01f025601d2442c4c3009e2a2243fc507091921ee40382df26e5218e26184cf1b9d07a634281e88f5b0ecc2e287ac90a71f146e58da7075a35ba41fc83f19f613046e7483f8966133467f47c9897e37023d6c2fd18351e6e51a8a3d0f36096c1288b048f372d6c1338aac8ee71f5c2e544bb8ee612ec2638dce8ee7378425a8dd08ebb12fc2658dce8eb73f7c6f6474d9b3a01746f0468d900e2014355868089131a342ce850109111cae35a86b71b351c266f38f891bc112de6f28dd3096e3412383c6890d0e376237dc05d0a7519be02a82fb0a75180e5158701143917a621d82348ac7167434987b08abb16fc35f87c88aab1b143b886ec8a771adc8c444ef806a4342249c62723f1124621c835b08fd0f3e8a683fa8693119c9b1431b88b60c6a194c64308b2453218fc4ed222d0b062e08008855b4fb41e789c085030e5c140429580c200d43d640d581aa0a5474841b58ea622da0adc3ad07de230c0ad88d9121d056e46288c3235623643374117a2aa4362039c4af02ea1f8436387e50dda01cc0078117008600e40ad82ad055e06d4933877f0ee60b0464386fb107e45020adc7e5000601cc08b8043007206743f087e9008a0e9401f801d02ea1b1c25786ed036a34b43bf877305e2056c18f8ea91d4a399c1c082c917010c7e26090291ffe3b846229090836b06d426084d3210106d674b84b91d21067610582031c79056e72884c11fb1045e3f2815b022e4204262906a82b701cc0ad803302ea1b1c25786ed0f1a1dfc01b82f10fc21fa401a83a50b6e000c3f28fcf033a06d41bf83811e9506d65d38b810592429a0ced0290966406a0adc7e501aa0672039c1750d8e1f9403981b50fc2) (q (ReplayFast.packedGroup 6 0x36bc13d8d1d05be366c5128d3900be07d216fc04d0a7e468c026853f052109ee3ab86890d06327413d8de904f234e2140c02f1b9e1a24026853f1322003486082df106221fc68e8daf0e860b140158503167223848738869123a3d6c69c827b04f237a435886d484f71cac13d40b1816212220fac13b013646bc045801b02fa42b209fc12f0aad02c6873891d111d0136058892b009a00bc0068807100a373c6f2868f0d3e04fc0fa82811a9e37ac17388dd0d020b0635786c50d8e37a46f686f10f3a245a09fc02f14021a7c0068807100a1a04076cdc10836108436386c91bda2a846cd40b1805e373c076892b027e013405887590eaa1d0c342802f001a1804401860d19fe37a46f78daf006e05341878d9b0e560b046e0828108ee0df42d8883d1ace0e5432881f30722353a160c2e121e6359c6a7824d80c223e2058c02f001a180430680b11bd21b7448e90e7049a353c45e8deb0b6216745e98bc1082a106c401877b0eee15fc6f7847b16b502c60268685005e003467f80b121ce247436a86b30e5622046f6413f81da1b4c495802f001a01b46f4813f05820a046f586010c1a139c2d888e2858300bc6f4806d0da6003420a841b1b82139c5e3877b0eee36bc23d8aab1bdd04fe012804d0d0a00bc006880710061d0c3ac8daf061e366c395804f027e37047ee8ded0d961d0417c820b233904fe017800d05022d3c6f540ed925603b409f4281900a26fa09fc04d0d0a00bc0068dcf1b5e3edc48e90e7235611c41268d1d1a9e0b7445e91f11bd60dec2ce866a81db24ac358804d0e8a1a14017800d1b9e1a0c68e92c1123a248c873886101da33fc01282810582044409f8075009634e2140c2810b3637aa160c331082a106c6e0847908da04cc4db40ed805e373c05880ed049a22f46a740ed9b82373c1988415083618043068deb0b6211e42ce846d176d02c60178dcf001a180430691451bd60b9c6a785b1072901360178dcf1bce430468e802b058237943c38daf016237a43a8804d19fe0c8416286a5006e0a5c00684150836200c960891d123e439c45d91151eaa13e469c883100be050c3c19291011637bc2bf8b5b080211ea058c04d19fe0c8416290c11a3a00ac1608de50d121e1c6d7800d0ede20c427c911511c2439c434891d1eb634e413c816b1b3501368608d1d00560b046f287871b5e1a940068805025201349608de90ede20c47cb84f91b3644548c5908c809b1a248608d1d0056003448e892321ce219c4308b13091e03b403a82c50b320794003804d0162359c115816f0f66353a160c7871b5e430468e86a5001a201c160877f09f24dcc16289a719fe2db46cd855f1f492db6094804f211a216c42c886711b23d6c1258d390a5a37a24d3c00d0846106c401803709be442c25489a71bd12c3e094804f161d2d3e91a8b6d22b12c4e0068f2b10fe00748924a5d923a05aa495c02f1bc121fe4038f3090c7201c7e042918c22181c7f541e185ba07840a382912196036a418c80727591c1e30891d085bf201c35282df0e3502661168ac8805f00345e48099005e1aa634f8807100a1a0432ac6c5234517268c991a283c30b740a381e08b0711b45de4471805621fa1dcca191c110c8e14a83ce81331384017c00d005e1ad419188bd01324564879891b22e60e4c6a183b91ab23ce47ef8d4687731ad4495409986461aa440288bd10621efc1cb802f0d6a00344038d4d1b7e02646b2805b0b820e4c94c88ef1b321a0490286cf1b0e0ec46ed409986461aa440288bd10621efc1cb8421082a00346a683b926ea00dc6df820306f600bc35a86010b92026485685831baa4914490911f220e0fcc23893ff1bbe17bc3ef85bf1bb5160e6df8415083643043c38d1b1f3a36b204cc8070b0615dc38980988b930184303841b10c6023a1dcccfb00a249dc42c9173169e42bc6ed4323805e1ad451e800d0c0218342d887070646376436d891b22e60e4c6b283b90b4235342e484e717910ee66ec860d0c0216c4006841508422f0427385c91a9a0ee45898dbe877308440fe8a5c864700bc1dc860d0c0216c435a800d0caa16742cf8d0b1aae17248ac8d6d0646246a32ac02f001a1ad48849240805f28f400686070c0218346e986550b62380c2ce8bc109ce00bc5cd85c90b9a35ac2e08bce9737371470184150842354c589c3a307062e9a32aca3d001a201435488bd10621efc1bd83970ca92a3e4718e02937f1aa445e839710621efa471c59d197119564188dd31aa637142cf86931c0a1f7c32a4693840616fc86d85bc8cab371420a860708361804703847d0cc219542388c948b93018401b84150c0208349e1914f029208ea017c693001a0e546a9802f11ba238c8b991070b9235ac2e08a8e8b9300dc0068423082a181c20d860100c22dd4108837d1b3e02440a18149029a19c42c090bb047626fc2dd81dd07ea1e6a1caca6b072a2c4c35280990b912dd6031837d078e050c0a6930b24f11d860fc876096b747cc5de430f8ef60c3a5a7d173100e201434086cf1fbe3662589c037072a084c582d38d03412ab6303841b079d2aae2378bb495430f648b8430f900e200c187934e94d701045354a7b829a025251ec9c114031a7c40388050f5927060068bc8934f0c9c4cccbcb178e1c845cd48638286470a04cc423082a02623d6c6e50d01) (ReplayFast.packedGroup 6 0x1b2c20a855b08420e8c357800d1a0a37947008d9f0ec221ec6b54071804a270426c81e0805f34342df8cfe80170094346800b0a7e0b02005c02f001601c4369802503c344c42ad402f801600bc01286ab0c0218348a281e0801714fc01286ab100e20142e4800a84f7197c41e413f9bd216fc70c410f9b5e16fc6dd400b8a7e468c30380250d56183434686cb0b9614fc32b894100e21b4c0878669027e002c14088bd14d61fe209fc0250d5600bc34686cb0a7e195c4a08071021e1abc2ad837b0cd20034402827b228a0b5c8f3813e8017181c012802f0c1a172c29f8657128201c40878669001a1684149914505ae0a8c3888de71b8e368494b800a85af36bc6d58d95252e36ea151c76517bd0a066a78d491aaa0a046ac42939bd6382c6dc8e1d05031c443b2832084f709ec7058db90e2204fa13dc68704f61d9409f86d50e22246c6f38da1001645cc02e925a84f736bc6ca8dbb00ba06d63ce925b235a1ec209fc76517a501c6017810f004a1a342ad86ab0cd2181c20d86010c1a01c426e8dff1bca43048708d21027e451453582d71c0616d46a986570b421c440da827b0d9638142e585bf045a2c7213dcd9f1b66108c20d83271c021d4c17e8c30836b14fc40388050b9104fe017802500e213740878dff21c236cc6f2853f0d1a1aac0068807100a37140da85c91b3d01c601780250ab6011418c813f0a7e1844303827b032601c213dc41508421ef41d141b5a52e286470286cb1c0104fe0128319222200bc355860d228a0a4a038d167012100be08780250d5604fc0da8a6b04f601c4012868d0d5e00346f38de51a9e430487086c50d92008468e8daf1bd200bc6cd407184f6009435581b514d6156c1cb813f021e14fc34686af0cd20b140068807100a379c6f58d4f2182438434380211a3a0b7c6d78765009a23cc6cd891f1246464c45d88611bd20d1c7aa807105f234e46b383c71ea109ee09f8cfe836b04fc67f827b027e009433482c50d1a1aac0068807100a0b7c0da86c9232637946d78dc11bd2243c1a5913c836b09ec16f813f004a19a4162868d050237946d78d9b0d8a013c0da8de8850309ec09f810f004a1a34357800d1bce430468e8daf1b82366c00f8765161e013c8de82fd1bda1b2c6f4427b827e043c01290e11bcd04fe087853f004a1a3409f828d0dbe43846838d2304f632d4704427b8d8a13a209fc53f100e009440286ab0b92009434686ab027e09ec67b89050ea634143628d0884f704fc087800d05be09ec3b28753050238246d190c1224e0a8a140c0250d1a00343628dff1b3e43048938d2084f70b7c08780250d1a1abc0068db5218234bc68b413f821e0094346813f05ce09ec6da8db321821b1468b8cb51b6d09ee00680250d1a04fc17382df021e1abc14086c50d9637fc860827b23010a06140810f004a1aac334800d100e201450c8e091c021eb48888711178d0b9e29f86551a0904fe006813f05ce33dc67a8a191a110b9e087800d00a20a0433b82df00ea007c15190c1077236d216fc10f026e04ac6da90c11a2d0a8e68b8a191a490a060878da11b46430465a8d14827f1b4c08780250d1a0034365813f00a20a046d08d95218204dc13d831685030094028868d0d96043c00682a3050236ec8de85251b550a06028800d026e0a0484642a38da60094355800d004209ec860800b1aaa46f45358dc6850300348cf427b804a1aac006801f118629ac16f413f804a1a34365855b001a33d4686805d237a33e41cb8d0b25b248b2087c53f004a1a34357800d0c22181c14082a3021e34143ab868519fe14cc366895519e9043e01286690dfa108c20a827b05e614fc09f80250d1a156c02286110c0e108430685350e7a017c09d809b021e022c88e89bb05c31f1c0b342a3804a14fc32a868c84f714fc012868d0caa009429f828d0c22181c13d90b709d109ee29f86070c02197c012855b0dbe14fc4a0865712d60a3434684150c0e106c210827b09d24e7489887d90fae4f0c9e2805f049e0a8a160c6cb23450a0637e853f004a1a34036828105820a3437184e885bf348468a8d270b563462160c0250a7e1a3432a80250a7e1aac40291e70f250a06036853f004a1a3414082df05ce0b8427482c0864316fc5ec42e78ebe1d246d986c51b6d0b7e012853f051a1a3416f82e18d8a04fa16fc06d09d10a063ab8281058300345e3429394d624da140c6d300da14fc274427b804a1aac02286010c1a120a0f0ca6b0b6904fe29f91a2809b1adc09b8765118900be17e8b0e804b04fc036804d0a7e2644017800d1b9e009427281e11bce43044de8d1c83c300bc6e78025009a14fc09f806d09ca26440068501177d009609f802f1b9e0094026800d100e201434f827b1bce1a3c280848d11c224a414082c503c21d249504281805e373c026827b1bce140409f8025001a1a3c24688dd11b21a7c403880505261a0436386c9058237b46cd8deb234a0e5c6e0413f809a14fc354813e84f700bc6e7869f009a14fc4c8800d100e201440190c11062218c68e877d1bd2140c6f786810d8e1b8c6598dec83c31c9c6f4413f809a00bc0068dcf19fe37941408de70a021d5c0f08d1d16722384467813e83eb1844303916683c307d401b804d0a7e264430081e083eb01340178dcf1bca0a046f380370a7e264400684150c02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c6c58031169d16e63f8811a8b570b2c689447b970e11ec16489071b4111ee30686010b62002c6b985ab05fa30aa206cb9717060bf411e43c9840e33d2125c00b08461054177860d0c0e172c6db8d09027e08f42608c04847b002c6c682c91c11046e1258e071bde046c303860d17921fa41e485cb047a13042598d0f1156377a11ecd711c42106c210823d08190f263f485bf1c410e4e17c86110c0e200c4cc878d0a65092e6f7800b1b261a2c25f824b1f8e3882125c24b1c3637bc08d84bf0d6a002c6c9868b0fc61b6c70f891d1236443c8b99191072644046ad8d711a82083c0ae83cb00ca24340ef8da90b7622047cc8d0e849737bc25f86b502362014401824b1b521b3423d83c911021f8c3ee8d0f1c3e16ec7cc923d122911ee6f784bf0c0e183471085cb1ff5092e25f800b1b261a2c02e824b236a3882125c05d0016364c25f86b50d1605ac8b2891b075645cc125440d9b520f841d98bb087ab052490d411b9b9a046c687840d1c0e37bc00583d51b25103623d87f708f6388408d8d0f1b9a082c0058d930046201c402869b0d021b246f7840d1b5111ee40388050d8e05d434043d5840a0f3208dc11b1b52181c3068def047a2ab41558def047a2ab41ea8ffb1c4108f64038805097e12cc7038ddf0d921a74340411b9b9a046c6b88def0b724a64451910f0dc5046e6e6811b1b7a08f445488f1114e447c451910f0536105420d847b084637bc36c86231c360c9c17e86e308da307a371c00b1b2612e425f84b31bfa381c6ef85171f1234a47f28e148db30a6c6e6800b1b26181c20d84210c1a38841ec85cb075e46846ad837f125d188e02e86c31b7a092c1d5846d21f1092e365880510061f742dd84ab097e01cc703423d900e200c6f786c300ba0ac4931824b00f60be46a08e1b1c421b2c3a087430a5a37f425c81390c45046e3718da91b9a181c20d8421047a017c0308d411ae20f5c127811a847b1b640a68dcd0016364c20a86010842426c11e808e8dc71b640a68dcd0016364c20a86010842163c969823d9a5200d46ad839f047a0dfc1168ab88dbf00d4030820d01191b6636c8bc88dbb106c21087c115411b666fe84b91bdd1aae0b090cf081e42b2354c6c70e1a1bb2062c7190d46147205dc0bb018913be060928483c345a471b81e71c7d066e277801b016e066a08fc1e1023d1a565208a5704aa28c2349c013241d1a362b584ea8d131a2454f826914851a2612b825d14651a1607d8efe865703ec23182b9069e0caa341c33d08a22832335c4550cd519de1fa912e8ce71164248466b87ea2d92334c8330901195622886728b931bac3cb45bd8e022a2a2d5c00b1af616746c7459b8016024c1648db08abf108c2af45758d1200c4499456381f64c2a2afc00b05dd130e0448154896f130c25b454d887611e228fc45b0a3d14962a685451411147e417876889cb1ef43e7448f890e406a246c7ef0b6d11be21b846e8913119c756448386de118490b447181120872237c36f07ea0e8a1f9c36f07ea11541eb43c188b23c6a1dcc6eb0f3104962308124872f189c2b0915c872b1efc3fe43918c7a1732161c4590585074620081d086970d7c53143218c860c6e3148660863317ec85643178982135c266906285cf191c30a42df896612fc73d42d78c960c6a160c4cb1d0d0a8e31f8614852700cc953428d87822422140c6950062147c2b141e182e205b4560411f974e2ae40b78a5280eb018c63c404b8096047c26a8074836b03f41fd419380a2008c44b41878d161b620bbc2112649011609d82110112018c02240718b6639342da4045a52a0fea012c4dd0d3a213a006c6f3274a1c4a005c60d0c0e2014403800d004a19a4355868d001601140c38dc300e2166418c8657128236c451e8df102ee464c3678de11bea15d46fc85cb0ea20c820bbcd9d1bc21d3494b88c91bf21b2c6fa4071808a002c0c38dc3004a1a34357855b06f60034303841b084218340388df10d8e1b246f08df90b960f643a687610b7a1a4c6b4820b1aa246846804071808a002c0c38dc3004a1a340068071117a354410181771bea1b343658de10e9a16f46fc4177801601140c38dc300e222f46a882030da6009434686af0ab60dec3558669001a200c38f81771b62244c490911f220e0fcc2f8846b08de19446fe883d0f7a252c32b4177801601140c38dc300e222f46a88203004a156c1bd800d0dbe438468f8df31f6e247443c822d02ed01c6022800b004a1a34357800d1bee458c0058045001a0094346855b06f637dc34380711bea10540c3842107461b4c6e186af123a246c8d591730f621e746fc86cf1bc236743a6876122ca3ec43388d69075636c42dd91a109d20a320c3c00b008a00942ad837b0d1a1aac334800d0c0218341cb8a6b1bee16d46a886570b4225046d88a3d1be21a1c0388df50ea2252c66c40718d9a1b2c6f0874d036a37e2022c0250ab601c43558045269101c601280710d5629ac300860d0b6a011488c4071804a01c402286ab223101c6012868d0ab60dec00685991382136c26c807119f237146e48dc10d0e01440da8dcb0d9e365c442891480e300944e084d909b610542ad84210746061c0c985990d1a1abc00680710d961b3c0f082811a1633fc6848cf50d0e1d844ac8cf1116233b2140c20b14c90786012868d0d9e) (ReplayFast.packedGroup 6 0x470c1e78067061a41da025cec31b05001e08d8291000e00a63f68158800f00a408d8007017616e40c9811905220154062804f07c6002c3ff804b02d6247448d8923221e236443091bf08961f9c6c88ce900460a2489d807706da212445f81f70769012e148811b000e02ec2dc8193023200a40628a5d014e0a4408d8007017616e40c981190052031435b910f00964a02053c11900aa200c3e18cc88097046c00380bb0b72064c08c8291005203144018cc90d6e002c3ff86db1236248c46c8861237e1c8c15b8df51b1a339c01182892276012c21880a6818b002c4018d731b3a368c6ca868b00461d3c3588477030e247448f910f119e1f9c89d8da7058a031494086f11b421e1438c883d09f219442a940c58f3a1fb46d2405580520a4408c811b0b72001c05d8193001601546c68da30d16013c8b2405580520a4408c811b0016031402781b500aa1f9c6c840c585221ac401481190176001c08d800b100e18443008d731b3a3654011874f030e2474491910f10c244ec02582c5054234547f280c51b410a8605d8d31000e36546ce8029023204f409a89b8836b1ac4005804f0542236448d922d00aa1fb46c740558d164592014c1b50522046408d85b9000e02ec0c9800b19ee340467a8d0919e61d3c345805519da002c67986b7030e247488780290136246c46c87e71a1a48a467887ed1a1646440268cee8053002c67988070c22180467580291fca44ec68382c5018b1e140628714836b046408d85b9000e064c3088607036a14e202ac30300aa14ea0dac60708360f3c0da9186852316e408c8df10c0e180432f923a823316e408c8a891be1046608d85b9000e25140c984770c0e106c08c84bb052200e48e9914d055a050446342918c0e180432f4193832636cc6d8827b89a22f220c9c6070c02200c23b877904f50566005868b0d0e363a098c16b0db61acc6d340bb8522468a05ac4bb02b101164a28db2800f16e408d88070c02183419880450162064c01c80bb0d46263c75b928d0e2a13e43a1876d0776001c03a87ed0b69001e0038d2109a2347a003c3310846106c193800b098e001c04984d11b11001e01482c7099237c46cf813105fa22dc1a38007016a22e2264c475058e3cba263c00b1c0236346d1868b0d7a1adc5f243bb808a064c01c83ba8177064c308860722ce011405d8192897b11d46cf427d951209f205dc0390c221804210860d23a631e40478167096202ec29044b18c021834971447589a236721ddc6070836474c1e74193808a16e408d800b077611d40c98093251636246c58cf31b0604dc0288875003a249a0c9c193023212c448e891b221e45cc89d80010046249467f44b1957a37cc6f087590d6a061a0c9cdf11bfe34146f281370d2212f40c94475866202c440386a30e2a1db48d143bb866202c4005880708ea1a8c4c787150e861db41dd809319e6360c6898cb51b190eee1638d211a3e33ac68e8137077511d6198800b04fa0a0c09b84751b1637fc8948de688eb0a0c09b81f5007e002c164875f1b12360c02889268507002c67982c91a0d09f62cd8df283eb002c0fa85ab1b1507d616482c71a4502c60058423082a0bb44c7855e808b16e400580451b1237c46e9869701620b140fa8d05099204dc0c98de483eb108c198841500160bb41628d890d2e00c43478d9f050e22546f284b125ad02c62dc80451ba637c426285b9008a374c0058d891be202c408d88070c02183413e8e010ea60a0c0fa871b09f2437c70688e1119e1fb470185b10b3a1d4c41b8c83067e155a0fac5b90c02183435081f48507201c300860d0e2a4de47908e030b3a32da13ec8070c0218343b6895b26f207d67908a8e808b02c4198811b0016201c02280931ba200c40fa8df50d621d4413e84bb0aea13e438d86a1169e37da13ec00b0126374401882c52276443c48e84bb258107d66e8800b0126201c3b681f51a02133c13e82c50e324de427c8df71c1a439c48e922d0fce37e213ec4cf0eda002c0498031100e437c89d84f9113a1c4c47286a124ba37da0fac1f50016108c30884150c0214747e641f583ea1c1c01984210c1a04ec04d930f0119011608d80b1008a131c5e4404d80760c12022c765001635ec345827d058a0b1c68d80451b320a0c67d84d500460132141cd99001635ec34584150c0200cc25d866f1a6e017c09d808d23be084c8564045801635ec13e82c71a360a0c67d803300c64b4c04884bb00890a0e0058d7b0eca04dc1dd8dce84fb002c6bd8765050633ec26a802304fa44ea141c42306621054005828305da35ec34587650c46375c3478d9908ea373a347c0330842183403a806325a6474c0b38ec48c47108c198841500160bb4019860d0eda1a3c31186cd10fa01d403192d301724bda347c0330c0e106c401800d23de032c02f808d278e4712311cd99001635ec34582f91b9e12ec37d428389762e1a058c5b90162374c25d800b1af637541648423066210541778b8681631804308851b066216e408d800b0c461a3c36c86ad0d5e1b8c3ac80b10126166c0188f2681631b8c00584c7050602c46c746e38016108c198841505de36246f882c90a02300c2588de48d5f201c40286ae8db31fb408d42838eb21a3c01882c90505188e6f98dff098e1fb46ff800b100e20143568e0b0c461abe35786808c47)) (q (ReplayFast.packedGroup 6 0x50c63d8c6b068a27d208cc60d0c0e173c1c08d6d1b4a387423683ad0b8631aa062c00b1b5635dc1c08db88177181c30887710f1214ca05ac3b10b8630f2053c00b014e35e46c783831a89029e8bb8381070a352a03dc699009501d600581f51aee345c1668db480cf1b2498f404f8762369a025c77d0e29009e0058d9106fe3562003c42308360c946e58d351b56365c2e182fb1fe100160008007004e002c6c48dc50c0e106c0028dd30096013c5d2837f0646354a027c0051ba6012c013800b082a181c20d842106460e7a002c00b1b8a1054210804f20560012027c00b1b120e041bf8e0310ca354a025c4b31bc900b61ec8f5c800b36cc0058d8901622e0416482c70009009e6e28db3082a106c42684791121001e003884d0002371408d8007004e367c0058d891a0a013c0118de5040a4982013c6070836009c42683ce804f01a40058d891a0a008c6e28de500a2213401381e500ee216c42c910f22e635fc70187df24b63812013cdc5109a3414013800b1b12371420a8421005a21941d08e030702082c53a402d801636246e2841508420e7c7e58d52804f34146f2805100163624303841b1ba612dc0ff8d5302ba009c690803b0036026c8e1402780163624013802d1be20514102812712e500b6507918b1149001e00086070836001c016804b11d24b3c53d8039016a470a025c00b1b1237146cf83df002600d401c8d531ba621ac44a88d922e6012c99285bb1bca12cc338404b9b3e0eac86c8de4805b001c0058d890002371408d8415084235ac016837b07420e7c43280351ba64b3c34b80311b3e0164144889511b201ec3ef8e04805b35ac003800b1b1200046e2802d07020dfc7018d5310ca00d46e992cf1b3e37942599298805b001c000802d231e29ec8d1402d9ad6371420d842107ae367c1d681f114e5001e00080071be2002c6c48dc5082a181c3008421005a08341cf8d530cbe0dfc3298a89189d00b608d8001000e37c40058d891b8a184420a86010842012c3c287791bfe231c0168035007200cc1cf8d53215a374c28d8d2106fe08b42808aee8097106c30383cf229a35ac00080071be2002c6c48dc5082a1804210892d1ba6197c10c865310ca0e8470183811692318c120854f1a7605044f4402d82824b7a003cde5029a002c6c48dc5082a1804210860d000e08341cf8d53215a0dfc0168dd30b6612cc2cf8c4c805b354c0058d890846105401c8f89096237fc2898d2105ea08b41668acc800f37940058d891b8a1054303841b084218346b585cd04320f3c2e0803509664b4c6e983d71b3e21941d683a11c060e0461e40018236002c30386010c1a16e400380011b12012c6828de5005a29ec0a69187042635ac2e687ed080a354c2e08e030b6a0e142d08c56805b37940258d050c0e106c016805f0286019c9e383fb096621446e9406782860252016cdb3009634140058d8908461054303841b0c0234ec03381491a420bb411d90bb058e01d42b7802c80eb002c6c48211042635ac0918d5280cf36cc0338d3b1bca012c68286070836183403a8211278e26946b54075809602546824067824234ea025c803009636cc23b878f107a1f9c3288e05040e379402ac05109823b0a025c7e71c0a37940058d89004604cc7dc40059a42263c6ff4001800a135c00080050c0e106c09991c307f603f44dc402d8d1229b456d40298ea21d6470484cb1f12375a002c001000a0cc4003811b005200b43f681590b8a1d74395800b00723e2425f8d831b36379c3ac86d7123a246c88788d90d7a4ac468e8d390292144c8e0402d81621d72014c001000a001c08d87ed0fce0564098891b22e600a43ad8da68053183430385cb0052183430385cb001604c448e891b221e23647fd8d831b361af495892291a3a34e46b381490066017c108808c80533fec67f40058002046c00380050c0e106c01483c70cce0f3a014c607083600a409984d723860fec4dc80fb1ea100a667f84bf0fce181c20d860d23860fec7a880fb0b96200c5d78bcb178626e43e281331a19001619886070836012c002875d079d009e303841b238500160318423083600b2000c0070236108c20d8001000a36540148cf700c6009c016c3c70422474c7ac92790ac60252013c04b0c02183430380632136184403a91051a9210840b38027012a1d7401640279ac2018c84d8d17084618440a180271a664a5400d8241045a079c0418a2e809701d403184230c22106c210860d007221445ba80270e2d00a63f380291b76135c7c7891b22e642bc6d7402d8c0e106c10883ce800b00a435b800511ce1b6a002c4bf1b5d000608d8007009600a423b878f0fda1f9c02a86b700ce135c2e28a7b029a0794108821306d20dac17c82c5014e228c453910f240a0a1c000801d000a00b496f8d591a8634ac12083b3035d029e158829f00b2359a033c6b70c0e106c36d891d1236248c88788d910c2019c8e183cf028a01948c38d0b232233bc0ae820f121a33fa033c04f004646fc392913b05f2044489140558236001c0258055097e135c6cd8cff00c60534428875c80ab181c20d91c3079e01540a2918719ea0f241e68d9a8097002c4018d7708ee1e3c41e87e70ca2019c02a804b1ae5019e00584bf1b05012e0058d910c0e106c8e183cf028a461c6798207009e012a02ac6070836) (q (ReplayFast.packedGroup 6 0x2474235803909621b6c41e856108e9013e00482950fbe012c35b804f1b96023401c86a707be12840f287c90b321a2c0b58921220e17b42df8dc0809f108420d8009052a1f7c1ec804b009e016403d803907be02d425f8d4e816b106c99583fa80f735342658c7280b30ebc3ef8d58809f1a2c8ad820306fe226c887911f123a0fbc0b583af097e1f7c6f640098836012c30380091b2e357c0fc804f1a8e219403d8d98809f456c1bf889b223e0fbc3ef804e8013106c21083d7009600246b180591a961f7c6c28dca811b352c8798dbe80b3181c20d886500f636fa004c6070836002402c8d4310ca359403dc4cb079d01668ad820306fe226c88f83ef0fbe0ebc6b740098d16181c401860d03f20eb402c842f249a45fc45188a709a2443c902911f22b60fc4235883d0fbe173c004803910ca12c42b08d508013376c25d85c3029a002412f89f48097002c6b986b71af2184430386011006183403d8d5d052a351410190f31af600e425887df1b220ebc02588a721b24b22025d11f00960fc203dc6b700160eb402c924d1af621946a289510fbe170c6c84025800a000400586110c0e18043068159004a35e46b9808d014e0a546ae805900f645fa046c00b1af235cc0468d5d03f20eb4928408d8016363c21084150742184430386010c1a0a542da8d450b42313403dc4bf259100960008025052a029c0028001004a002c2108415074231440058421082a0e8421186010c1a1d7426884bf007237846f583df1f1208346f385b50962353c28985a11a3a0bd48f1404b88d60e5c41e402580020014303841b079e008e303860d0b9a106c21083d7001610541d087c9000e12fc1048deb1b36359c0ad83ad0bb230f2003c4bf01d90016000811b0c0e106c00280070f16008c3f587e5011a012c0538295017603b41e784b9096601ec01280b481db37ac1c08dc08177002c303841b1b060f3c25c84b3012635ec012cf890049012e0008005000e046c3c580230fd61f94046800b084210541d086010c1a02ec34e8039243a12842da8295009603b4012c039004a002c21184150836053428b92df05ea4282076c6070836453430886011006148432f8147107a025492380ec8097181c20d86010f161fac306869d007212842da8295229a4874210800b082a0e84403880300963e4432f90b1107a0d64076d17b175102ee002811b000e1e2c01187e500021fac04680bb0c1a18042d8800b084210541d08c5a8177108420d83d9001610541d080bb0b3a37246d28f5d1c3902ee210841b07b236fc6cc8f5d1bb502360058421082a0e8421186110c0e106c300860d0d92163c98f8fed0dda0bd41ed869d052a16c429180a7220a00b46ea8d23011a1674705408d97de2bc40578c52805b31545fa870118c9008e002811b000e1e2c000800b082a1804210860d004633e467986a90fd60e846858381005a1b24376869d0b6243ac67d402d9a1a33e420d8421005a33d2011c005000e046c000802280cf134c5e440238f161aa400580231af2364403384c11b05019e00586110c0e106c300860d2386253c6b992972591008e3c587eb0d52008c033869d0aaa1bb4364808d017613046e040bb898237ac1c08956811b108420d86c907b2183430385cb10062f2c0768bc3175e1f1409f8dcb1b4e0e4c10593a080cf1e2c3f5800b084210541d086a90c0e106c04680671bb2387426691c3129e1b746d2406787022eaa003c005000e019a05acdc3070237da03dcdbf07023762033c11b0002019c3f5800b08461054300860d00f61a7434c85b105de02d46dc80c519ee36b42ce84cd189902d600580b5011a02ec6bd810f899a2f22046c08d179102ee05d82c91baa382c266831481772e1c5c08381099a376205ac00b19f233cc1418fd31a1501ee40288070aaa1f9434086c90dc202d4058807b0162108c20d86c9064e1b8430686070b96200c05d89790a2e01d45ca8b7f17222e34390813e81771b84364842308360c9c40180ed1332092a05ac4230aaa019c3f5800b100e184420a8607107e02d4389804b05da145429940b58846106c193800b082a0bbc5d280c5170e11ec11e408d9b7e133467c4067801610542108066800f0014000811b00161054210800700cf1fac1d0400782360004002806700c21fac20a86010c1a001c34e8039243a12842da820d011a1cdc8f640078fca1fac003860d0c0216c405a80bb0232043c2368dc8823311b46df410f8b3a3134259846d1b8102ee0058d771b7236ec6d6879d050102d620d841508f22e8a033c11b0fd60004003841b082a11e43038601100618343f280bb0b9e20f432f80670b6202d40878c3f18861764620410f821e046205ac60d0c0e173c210841b07b636ac6b080b51b75046662e800b084610542b0834102320bbc5f8410f8c1a1fac30085b10016108c20a810f0ac20464177812300ea0d0419f814913d5048e5f685d917dd0466403913880cf145c058921d1f1201d42bd8bf117d62fcc4e58345021d001e1bd87eb014e00d420a86010c1a1f940038061041a05748f6808d03421cdc90e85b0800f1fac20d841508f2181c300880308420f6c05d883d0cbe019c30686070b9e108420d83db018a105423c800b000e04646ae8d731fae11b45888c6a800f183430385cf0842106c1ed8d631b2e372c00383b30b86) (ReplayFast.packedGroup 6 0x1d405b86fe8b1b4cdc1e2435b906e0d6c2fc41838b2607340c192fa838b06ec0e284ee80b301642bec0f523c115e677f856323c115d622c932a8abf118c08382468943158c22f862d048e42ec0e5860509de12842af456381ea30222afc197227d048e21d84590245155e41b83a28aa70e8c169454f8af646ca29dc63d246514ce37f92e08a43000430a451d88ce4caa28dc49f116902ee2208f95017a42b406680ba8a2b05f49aa44e5a4061f9427444d58c5211047ca804d2159133e2fe8386899318a432f44c78c4e43f225ec169043912ee0448150896f0dbc1fc936b24ce2d92258c50b128e44b2250c4ef1d76028a241c05d0966496c92791ba88f714449fa44778c9a13b431783c508ee106c20a914d060a42b223bc2230d5618520efc1df23a511d62e185bf1ed9111e15f80a2885f110411d441f882e43520b9c63f0ac248c20b7cf6d0b7e3dca0b6c16f02da28dc0b98a8682db05b40b88b0c82df2bb453a816f18991036379938687ab0524019805f235e3a8c1ea409181222f7a205c6c702ea21c21f8c6a10dea1a021f7c9fd131609544d043df846a08dc20783db8bf645321ebc5bf20510f3e22890be879b10fc39b40c9819218bc32680fd00e90f2687891f706c50f062c586450ee50eee3128e1287671e5c3798798876320d442343198632453218fc58d063d0ebe0ba939480b3092412385fb00b1077e009800f03bd0eb634a8b3f04a2096c55d432d87f20cb20ffc83503fd0e8e21b83c085bf130416f43a18c4a07c2126c03504990e4e21c938e8703115433b437f87f2120a1bbc00b1aed0a9e22e82a686e310c44a94347a4f64c82196c45d26e10ca631c8898864b4fd44b642bda3ce0af2191c41f06e10c56231936c861f10149ce430d9056102a181c3770f510bfe2c58386858f069c1c342b788b620bc19642b186ea06ec8ed42a1881e481a14fc6350d050a560e185d0852315bc8714289906a15e2143c30305fe3fca142c88b0c3d0a0e2b391d4850307f410382091c6d09f60fe820703e638ca125c20704124c02120c58123a908f63148a46840b18fc3ba41ff8afe17220fac8ff1d6107c631f85670cb907a632393aa83cf019479241b58c06275a0d7c2df1ced035e00a800f01ad064e3229182830f13948888a8082d70dbc1fb83a282b7212c3df415988c649aa09fc6410fa630b4779413d81fa4b12098c46301f6091a05dc4630175049e1998446823710ec31485a3023642b2091d0bb2672489a08dc329009a492208cc2b9017a04147a440ed950614b406f40c5880a086205dc64324d60c148a640b58c52211a058c73b0e59029e1e3927881232f84046c82317790206043808080f71c14901404d8136013203ad0bb00b3103c11d404f977a209c5ef404b8f4216943df40458c7a3f82014d2550ee9009e1fc912e804b2c541328a128047432453e89fb04ca2bfa004c13d0475001e01c849c800b220c1ed82a880032f24002875d02360004002800900461eac0058421082a0e8434384d7097e13446c1800719fe37847c48de7004a37a435881e9123a443c7f282851a3a0b242c78dae804b002c6c1830f0eee36bc05882c90eb22fca011c7c909ae171425f84d1004a008c384875c804b12fc40388050eba37ac6f486a72325008e25f800b0d621d746f58d8310ca353c0f4911322b5002600280090cce2f22004c009023600943c787850002001420a86070836180432f8023155a470c14a8141215a11ca011c4230c22180425d8039004e0a544328023011e02440a081470146148487b849c8047002c303860d00be173401180ea804f00e43088601096214840a3887701290096000800b000a046c0048bc9004a0a54030841b082a11e43a18029008a009c2368d771b2a352434586b717ca456a022c00b084210541cf841b175a2e8c1ec87df014d00a620a8001083611e4002811b177a0eac20a8601215a002c210839f083611e401383e5157220d413793cc804f36ac26884cb0232370c01c88510afa12c2012c41b082a11e4303842107ae453401287c9004e11b40148475075a13446b440298016108c20a841b0eee1e0c19382ef27b62e140a48074804f36541d68d60804b181c3008bad166a098c12f8bb3136a161432f4009800a000408d800b082a106c2108009004a012c0588027178e013c5c387df07422e94062834108f22ed2013c41b084200941eb86070c1a009c3ef85cd0016108420a83a1007202c420d83d7100e201440187dd0cea1b2c24f8715008a144c03a8b91170200a406240458846106c19387c908420f5c00586d3097a011420683ad00463572013c6d30ff2183430385cf007202c4369800b100e1054210886526f20e7c25887c9004e01d4289827c804f200c5c18b95171a2e043e28026809f200c5e5841b08420f5c5d786070c1a173c4298bc280972f243ae8004804b002c20a8421052a0e7c012804b014e1d745d2404b852a183430080250b66002c2108415073e108c30888050c0e1efc35082ef009600cc03a8523220a2e045c58b89170e2ad424381731a99012e20a860100c2181c20d8803011e11e441e856f0cbd009614a8061082a181c20d8601100600e4258808f08f2384441e4009800a000408d8803004a012c3458009052a1f7c0278da71b2e351c359915b040643cc88785d31b32)))) (q (q (ReplayFast.packedGroup 6 0x1c045a2475d81c24d7a17dd02f20020bec789474f96de152c5b146a588821a922aac7710aa91c7e8d4871e8ba7004c2e943d587aa486228ac1890a29077e10881de866b0cd4088874e830b11040c2468988021a223adc83526c10c7e402831e853f208414f47558e2a451a32ec4370cb9012e353804a8053189401447538c7e483208fc1e5023d163e2658b4e80eb192407e813d1e4a01d40e680c10b1d171630e861b15c914c63ed85c4850b0ad414241d38a6209d413181d3149d182638091a683a71824298827504ee25ec07e9207027a027c2078419039a074c2778f49046a1bfc01a81510ad62962304c53104ea09bc51f4127885a049a298c531150a09745af4531950a09cc29880fd240e04f42078419039a074c304809f09de3af411a86ff006a05442b58a7e8c132a141348b08832b15ac03dc6090fae01ea04fc62d0c92027c0608074830719240c18195018202dc2be86ff049106563248183032a016437f857d08ed0a1621a821f06da0a120cac43f032a08d23a8ca1b143e1c844ee4335866a309c1a18be2866b0cf419a8bfe88ef42ec20c847700e91d3e1a28fbb067e2f9a3a6c7e70ba11c163f392ac8def00e425145e58f4a1792279c80709e5182630486f685df444491782ee8def191429b8f250e0a1bda352d2b301a61a92391c1bd070d0b9e40182e68d331a649cb4185830a0b4a2dac7df0b690c76322914d039a0f12179c31d05e5173e21387230f4a173a3a4c5fd0bf61dca3a2c7d702ea1bb2396c03912ed06760ce872d1ce91d065ef882117c113ee33a84fa8c1f183c391473d8cf21cee33e86ec8aab475c2aa4737844e227a178c76305e11cb61008f3c872b4a4c1ca472b8a4e1852393c49509cd1bde37b87408e4b471403285d08d4b0bb453582f30d4a0bb2391c60d0f4e109a38fc01b05a6028a336c2bb0cd917162e287a525cd1c7626b84cb1cf11c6e2f18cc88e2b1c5441388248e2b32ac4108ca68dc31e5c3ca86e10e151c463dd86e70ff91c360e18ee513760312192c49b0d4e0c92384c34516f51c1e1a2833918710a7e2a8829e8df7125c27346f580724a32379c0370d591b8e02181a28dbb1a7425141d7908a21b411a41cf83ae073a36dc6db149906c62fe81b08db739349634523995a148a36cc3a70fc60e7a27bc4f70b891b5e22484511831163605e858c851f0a3c17846d38dca1ba434046c98fae1742357c00b05e9163606686fe88ef17fc05143198e620e1a0dec1c703790b4e05e83188083010416982570b1a2652169c58d0d91090e1368ab08203162c3158eaa8083040412186af008226ac121c0410c260406121847702020b4c08086c9808226aa080c24308ee04020bdc01b02f61f9c1a842d384c628120dec1bd0035090e02082430c260b1a121c24305a6299c36482b706b51b2602082d30486299c13082b70d8f2df44108b7a8d5f09744bd42438082163412182c792f609744d5424385a6491c2c68a210b1a278c16984070082163415b8a67135625c42278a2b048625947a68a2c84870b1c1698677008222342f183fb048602f41a842c7837a05f410c42438cee17a4217817d0bfa17fc1a882bb0146038416382428c2709841398a4e8bcb46a4213458d808212461308b3e86a3006c040893a85a701040808a050533098c4d5412384ee2d7a080c27727de0106112864903aa1abc22090b10246118c15c90bb229a040437f80cd266e08d421780410c020bb417a842706a2184c14c41238d5e1b1c169812286b728b44108a2a82471924091835b0bca28821add23f12f50b4e3638459247e1abc139835b103e12442c682d31536208454c435b84e61b1c1ad923f056e2a6a1adc2730d8e0d6c357458d8b1a0b0a1adc64908b245340e682c3247e0d6c31a80e108822a645388551053e1c8419e86fd079e0acc1e280cd0bd2010417a46c78d921b1c29846c98d8e236a2c6c1830b191b1e357862f0d633ab420b8ee50386040c9aa851514291abe35786b104da1af613b8b088d632654357826f14091abe91f914b0d5725fc134896e8abf00d45824319819a006a083c4630572110431783190abe041c3e3934d21750c660dc817d06311a8622c8697906e1da21dbc3b712c119ae3dc881b016219aa205c7f70ffa102c35446958c5218bc2208ea3215a005428a462f88824f2a23bc4071fa10b8665f840726ae4d420e8c0bd0bfa0b849aa40cf869a074205fc64d019e18bc23b92c5017e01d225bc43d044a0dbc0e0845f1dfe4b9c4dd84b68a47156c29142db880e20bc65742d185a20b6c213468f88b219dc99546898316086233bc189019a17a2338c839112515fe4029134817718a405d43b98afe0ee2337c86d108a495a336c4f5269519ae3ef92748ccf4cec38e465d88b620bc78d4553905e154a154cf51055201a433646478c523bca1c0c66b11960e02320c82f14bd0f6e99b90cb152a062c2fe80bd0f8e0f6c20b816726a9188e41a92368bf3118c87a40bf817e1f1a2f6c82d0e7d174e27791208b931a9c24d446f8f7a11ba181c3030d0117163eb87cd0d0107a60e181e8849f192437f824e85430a8411c45b98136085c97e80330035106e0c58053152a13bc0e3807d042d027e324858b0c5a088c12490bb00ea1bfc20d809e8b570ad41e74477820611da2cdc44114d1163e324857d0492) (ReplayFast.packedGroup 6 0x1600283f281a309d4068812503320aa48fb87cf184a10142ee85d7183e1d84611419984ea03440928c171852066413689e283330f6c574412584ea03440cc8124855347dc60a4199a3ee30a2092c76d01a303448fb832281a303444d981250332034413a82a9068e0acc16a4347903e0d241a3840721d90d2640f867318910aa6092819901a209d41548c49056710e4417894c8553034463381250082066413a80d107e20aa45ed8633080e0d2421c84590c9a15d499c90bb0022038463285510d061c8423086fd0f5242d45a082b3252200cc17a44618bae09b457843498332049413a80d100821a3c154cc4306920aa21f8c1250332034413a8a6718910d2687d85d718810496068812513d90d1e623882118950aa61368aea824b066419180d1068e0aa4203836502490d1e0cc832308b2034434b82a88647034416ac27518910aa61368af28333034442d412588b21532068c0d108ce481c0688125069204940688275280210140c58a95279e1472092c0d127a6034432e80d10c9e119c40182250e062a0c92c9339087e23dc08181d3259a08d40cc8125266e4c349f382d50c9640c436c87ed23c90666327834707f21f5423040d184ea00f406891f7080a1f3c0cc8ca310c63b342eb8c9a83330664328883d03321f3c202884d10c6214c15481990e290aa622882a90bae325c645824917f50aa62288c9f191a09245fe428b88a22c1c5688b011042092619b88608333101412480fd0c9a481c2b8813d10c6214c20b840f0f921ebc06e83d309ea083429c81990e224d7495d40d184ea00f406882a9051609b4516428b88b23d4c91f8bdb0c66207c86b83310aae1014228826d0ba615d40088013031e0a2c10e8081006649bc37e89c30e4224e42a58a12855309d401e80d104ea091e1368a0481a3091c1ed8b2f07b611647a9923f080210dc32885d3096e0aa406885750c9a00440c792db051642ec3db87bd0fbe1fac1cf821d0c624e9c191926f0a5e1b441f840d18aae10042ba818f0516034493786fd132a0a7c59545d38aae11641b290d687b710048658a7703162a541ed85fb10664d7a123cb0907b6062c54a8405048e4f3c9864247880a4df201ec5d3007a072c42b403d84ea174c01e8a85048e00f620181cb147e074c33384590a9a10dc326935f229a4ce408192cd0bd200f446f93108ccf116433345d38b3609d413491f71509166e11582690ec9028622180a084eb1c34432827504de2bcc0dfc0fd0c9a481c09e840f037206fc27785d308ee4d5202cc59b0ece18bc0be85ff00b11f269038419027a482c75e87c890cb09d442d48618c6a1c843808f2c90b7072c53c484d9d9a10f442645638666158a13ac85b0e1a2184137827510ae1c32431c43d240e1ed420b8bf690c310f490387b5082e063c1458405073d216e386826f10b609243e78ecd164a175c58f485381fa1934429485b84de09d442bca3f030622b454985d7152d09268658a95018202dc12447cf8f9e063c3e781c30106085a429c56523dd214601991de8e1b09dc38689ec906320cc85d470d906209dc38693ff087e08e4427cbdb0bae2882426c4050f7a0c3c48c87fd0fee0dcc9c8483f944621bc4f9483b817e3152419d219043920c613a827712f50286112880308ce037c8f28a830142496238bc08304261c5a3c2c1bb2745058e009800f03c5028605081628e3b20c438e87849063131426884d31cf5209674984bf1d092076021849e9037021403f801a8d971b2c3404787a7ea1e1a14bc8bd052e020c10e480581123e4a3ffc35911f51f3e77280530af909263e385fd0bf64534124841701ea15f496181668f93020c3e344bda6ea0852117c4bd045d1f0e17d895e8f770ffc94442cf886a0b3a089c3370225093e27a824e8f671f9c7f44127885a049a1a7c7b501061eca07dc34f057203ea02cc0c70afa01640df871e89ff03e400d44c38ad6130a27ec4fd09fe469a3dad207027a10640dc81bf0f8e3b1475e44498892215a0d6c36d07ca06b23d9c13d01fa06e40df8ec5029d1a16182821a81f71a1423180fa8f6301f400d47ad86de4df23b0c08921891186230912f16ca1d8440e417f82fe063c00d44bb8ad612ea15dc2bb1d791eae2b387a08f530cf41e747a78c52258a194c2b506511e864b391fe876318a41d8479981fa3c923cbc82d01bd049e77b88d7024d1e5641d86728f1f190c4254789a21a2952373c6e70e1e1e62370d1e70dc10afe20982bf254917ce0568701115e17cc2a447878cae0bd23c2d06d099a3a4a0d7c317035d1cce1698f948c97193c233925926724c422edd0f11875002696e840f1fc615c4399864b0a6e42ac4b385db0dce00243cb41ab835606a45a645df8ca22d6a1bfc33b067228aa092c7d506fe04943b09274866b0cd44e4456386762b72250c1ab03522672123c273140908de39b81a08397074c2ef8bda8263117c85d82470bf6072a07dc0fb26a604c20e5c5630942072c27790c7029e00d411b47838e02329a1e0c3c10f691df64d6882113511de607880f700351dce597882116551dc612e8b468edf15142de476d94e209cc4f141d394ca074c13989c48ed309cc4d541d383a647dc532825d167d1d9651f826d12f51d8e3808b2a85fb47dc52742fb88a220049e8428785f60a1c78282fd1e051d8636692d08ebf)) (q (ReplayFast.packedGroup 6 0x6fc029828508760b82142c2a9050a09dc64c42a9850a06fc51042858bae2f6c029825d9dca070c3588013031216e41ef41bf837e014a123cca102030c5c66740c588be0402029c053018a091c1368a20818b03142448053048e09b42eb8a26848f43c40628053024605a62fa82da818b014c01e8169018a2c7c10f826d04de279c4ff923f144e43c412e416980a6091c0b490f126b603441368285247e289c219821f13f2278c51683d3089a0db443782b51002234a142c26f04da00f409289cd13ca27f4400864d21e2430c4ed89ef0dae0a120b4c1690bae0aac584416982d2014e9e982a9065a09bc02991f727b2324a029c32d04de0aa419991f7043e00f462090f127aa308c6348053265d0cce8fb8c9a865b0aa459093d9163a0cb48fb8b02865b00f45788ad7086243c49ea8ae715f20c8e19982df87ca1122154c247055209bc8fb82de862f30d460784510696092466e42df807a175c16f8801062e43c490393d927aa11146468bfd184a0a14635431781a24bc462142df8bae4f6465142aba47e2c92154c5d7053f4f64561424790a62b24136824704de0a7c2fa8a04853f0704502425d93be4d6c51189f30f8620fa123cac904da087c4298247247e289c87880d107a628b44f1935b018227e2123c26f048d070687882da82d309dc4ca41238d7a2652080c1c10436477404183750af1030617d932e80a72fec17d8c68807b014c30e86190c360304091803d020222b41e6816904e609744d14169949209844ba4101818200f4328879b06f6040421b81690a55048e0e58a39115a2a3201ec37b007a0306766832d00a7014c0e583a5149e014c1bd803c80a70dec1f9812300a62a5406080b7031610fc202831725e509d65bd854516e1014e1d28053048503760b18a4b22060372121d3fb16bd048e02983a50486048c4d5424386f60fca0e2c18f010e0872092c125132e09bc503412584da09dc585405386f6014c08090f1024905ae1db886e824b0dec0298101086e04940b4c40306a5049602983a50645031656b826d13a5014e1bd83f300a629dc1d2837b168a2dc40628efb038a049413a8b5116f6112c32e83da818b014c53b83a516e22d1486585fb0bfa062c2f48401086e0dec4d585470cba0aa45be8b7b0c6a1d7c1a1829f024a115c0b582df26f62d4410e80c5083a113490c82ab273e24e2029c37b07e6197420083a506f6090c77d834b1d9a04940298b4516f62ac45be83f10c660ad419b843508a20924771872107f60f3c5b8895f08e202242bb80e1110e05a453743f3a1e203421e9cadf04da275a1d2c26304ba0e9454283d3115a0e941318c9907a60e941f9841b04c61ca21f9c26304c228121e9d28f074b0974130837b086e100c1d2810106a625ea1d2c3a5080608fc1bd818b07a63bec23880530bba0fea1ebc5bb05bd0f4e13089c4874b10dc11f837b08060e9408083530a550e9612b8ecd163e0dec1d28efb0bae014a196d2e927f10c5e03e92b526e905ae0c5843f04460dbc22e832d02d50b7e202818b0bd229dc9c080d90f5a078c34441c587ee0712160c26d13f106be0d7831705be0b021adc51902a50cb6938832c856f0cfc5c841d387ae40ea080c05301a2040412b81cb147e16ec4568cd68297072c4bd41018396293a07cc6790cea1f7203dcb7b104e2d7a029c05301f203445bb825d04ae0984513807b152e487c592407b96ee097412b8261144e2a5c5928401086e01ec20b937a80f72a5406080b72196062c20084370295014e07c819901a204040e9805300f60d2c020826104ae074c154899480f7074c1a580d108c2090a029c1d3080210dc1e9835b056e0fcc1ac8479082e0c3c0e9805304ae13e40e98b1f0bc601ea1f9c1d308020d6c02983d304ae2cac0e9840106b6014c1e98257056e2b7c0e9805304ae1dcc2278249165d0d6e1e98261056e28ac130835b008213e40da86370a8a275c5458a2c87a710dc27c81d308020f4c1f9835908f2105c22d830f07e201ee03d83fa87e7074c15b8b4507e6112c228939916a50fce3638b7b07b709245be43d380820fcc15b83d307b61df4410826d15650f6e1e9854507b609b44b8899b0b7a26b21f9c04103a6186c54a83f3014a0adc5bd8b7d13561d7c2a4446180820aa40e943f3903e100499186c687b72a7c5598aaf08a20922080c0f90202074c130825707b62c6c200805314390f6e53b9272874b098412b8994842b15941d241938e36336a029c05303162a5405b80c109de06f403e8214820303e406881d307b62dc4080819307f60fc62f18b7287b72dc453b824287a742644d44243848626aa1d2c3590196055c15d835f81061ec21a4c04d04350c8e3b48a4e81f3034419180d101f2098c0e993fb08364faa07cc0f916bd0d1e1fc93a886472ddc1318ca081f3074c12b8261140a106c584407b8c8a101402993450ad601ec044832309d203e427182d90da63b1432b91cb24dd0c8e2b5807b0112138c07c80f30cae05fc1d242d58e4216aa159c0cb1009066660b8125824a03440cc8b4704ae098457489e3248e106c39742a9886e10140c586970bd2105c1e941c586de10fc0c58a95038a12f213ac35f21ae105c200843726f5052e2a6814702964dec10a81e72569064e044840108e2064c0c780f30d0906665a382631851049653880d10ee1) (q (ReplayFast.packedGroup 6 0x10e465f80b9080e086c5a081c7021103d602c825701e906561ca873b0f7d03d607a803d00b2030c9ec856b04de32842ee8c8881eb03d45af414f887a0c3a07dc74f0a8215145b440f584de0162077c3590565030e3da80c30f91016601e805906ba2b245aa93e0818f0d741868a8324b203d4077870f03721f1c762828e80b3016401e843906b22b245aa80c7046a19dc0a7817d017213fa062c5930e4501665de805904c62cfa02cc03d00b22aec01e87b501fa030c25d834f06624f649ea93d300b2031407d8b2d16460a1463f40fb807a031402c80fb1586177457a8b1715c60cec142416b8f8a05aa0c9c86d0f0d002641580088017002c16840758ad601d20b4c4390ffd02e605c82ba824b07940e540f38a1e12c2062c0fb01a100f601e8257024900f60b4803d248e2b2201ec03d181a00f4062819301e60d2c0b440f381e600f4062819384c2275a079c03d0326178c6038169080e10ec1a985d70a3e0224238821b0312303c07981bc832700f496580c5818a00f601e89c504c204920c8c37910e500f60b4834b007904061a4821c808f02241a48470807b00f466c804702d2064428f803d080e3bf421d8353037e08bc66d403d97be175c0c88169080e064c238818902fa022477e843b06a6147c01e8199044218dc0ca845302021eec2188b9f0caa09241b68c74820306440b48efd0326175c21d840706a604040cac169080e11c40c4817d08760d4c28f819519bd06660b481911dfa147c21d840706a6011c0df403d82d2101c023803d005a06640df863703d2194c54541e998c206561a880f381e606520c9c04703d2336402381690322147c77e843b080e0d4c0f481bf032608be2298ccb049230ca0f4c5e307f506fe5b88b7d0c6a06fa0e9c40706a506fe27c8b7d04ea2dec2de8b46832349cc092416982d22ef20c0c3e516a1048e0c6858b024644fa0b4c263024b011c59f41138b862f6a084c5dd16ed03160238b448183187c44482ce80a70ffc5dc845d0f0a006a023c04721e203040628168808f030494d81130182119c0628053024a14fc2928047031a2a0c552932b243200fc149848d0439011e08980c501b6014c0928525007a03042338a830212040c87b932b010e011a092c0c50ca2014c060811321e20cd41b384670c9e04940c6822f15064ce4552932b206a040c90c803f0b6e1fb45a0412580a60314060811321e20d9c19a8124808f125c2db839b008d049638c81e917b6036c23386512656049481685dd036a2624043916a824b119c9958a830b0e14b499f90b48227014c06082250c9e0c7c233866b08ce044c99540c180a603045ed858b0c92070c2e64123831a18b48fd85b30f7215a2060c0c100a6048c0628aa5270208e42088181081e063492390f1255e004401f8033168216dc3f687e327b60d840e94123817e030606080e184da2b22060c0c1018a275a060c0c501c2048c4e38459018a101c531883706aa4d44068841123ba25fc10f89f90182278a091c0c5140a0314137812281c30314029865101c20494923883d032208bc38c81bf04ee329a0dfc2771802154484e8701037d08be11c840f031a161c9958497010e16dc10e87ef0df506fe13b8c8e8323049407080c5032228ac06289d7018a014c0da8aa5014a08e421492470c6622bc878935b01a20cd44ed82df13b106460628a2c824b04941368b2b165e038409290f101a2193486180c503220f4c21885f315d10646068863315aa2b9457b83430e420ad415583cf0eba2c02092c64d01c218cc06290f121860344092821f086628b40df819113aa278406089f6832303141e9854521e21c040c841bf93a21d444ee832913e104964cb89931302262c3b7898281c302fc09280e126b6031416041918c662a2c4f140e1824a18cc062819108b21934878935b2176261457e8acf18fe2b84070834305a906460628122824b43c4068819100a6031409284070aea42d432885dd08e50496137821f024a09b450189cd06e2276a0c8c0530c56031432690f101a2048c22c84070aea4ce4008849902262d040198b67195e4ec43ef8ab715960b6c5634113832212642db40c5a7a64e2c0898bf910a6044c0df80c5271609bc8788c75183a11441248c7f069631b2062c053054243c40628afa837f044c2ed82f9018a3202089c1bf02260aa4137805305424f6456c411390a606fc089863507e61134029822f043e09bc878828b05f6257c40687c12726091a145d3d9186908be0df805305420a7a089c1bf02264f64608411380a606fc117828b0bb6044c1a58caa8517014c0df826f045f0a849ec8b26837f014c15081bf15be09bc8fb8c00837f08bc437895f1002014c15081bf05f203441b6844b08622124191821f05160d2c584428b80a60a840df844b05f203441b6822f10de257c4008849043e10c4191885323ee0a2a117cc1300a60a840df822f02260d2c1378caa82270be4068843106da112c429826f23ee187410f8c91195202bc3808545059e044c45985f70a1108be1508b2e837f43c45f490f110a6171457485db10de0fcc137843121e20db44b088c112be221c3e2844d10a604f48fb81a7184206fc1da80af01120f8c11740c587fe031216dc7c50e42385c1b88ab4855710ac16f826f0ac50aa6607923f18010a1621582de837f177460f4053a1e2) (ReplayFast.packedGroup 6 0x121c070c36b202d012e005804117b6088c9638239154a293424b84150a1a012a06cc04117b6097407040cf89e60f02035c00919c501660048b8e80a73954805812b1d8d013e0048b3a801701045ed800b00331e9c006401580320312005c44100822f6c1118239216218bc00582b9020e013c006863d0c523a8c3308015002e071c40f883502f6127400085cf00a61b240a58739102627145de8059068a2f7a02cc7df04be2dcc5a581810f65014e08c80fa809f18bc22087db0392014c0d880bd0475002e02c804117b604243ed87d308d2053c1d8804117b604243ed87d308d2053c9d987cd0fae18bc85884410472088c15e804f16521e9403581c7277a036424e800a80d72ca48a880f4809f01045ed81090fb618bc220866d037a033c921804f215a17f4391404f809e084c03540cf801218bc0208bdb0cda06f4084814f0fb61f4c1c393cd26261cc406780c70eee2e745ad900e829f01045ed81090fa61104111800d0c523a8c00b853123ae052e0e386450cc20e1c3f3860b277a14f2084c04117b60a5408486450e4a30b4217410980822f6c317866d01f706f42e840f5a38a1abc2f240ef80123302005c1750fce1f8c3c8800b0d5903661c39305231a183a067c3190ef64c4a027c441044606240be804f0c221792027c18902fa1c7a020c04f0082062c050845714ee432c06784010bd217ec418804f0082028406783d68143010431d80ee8083013c00688550082028402780f521e2036207ac04113d9036612f8b4a81433124020c00d009e215400686291c260034528800d072e03d40068629009e03643f680a1057e0dac020818d04722a942db840f270200fc8e0930a8083003405080fb103e03d432381090332010400640d9801a207c07a804f0b7602840a790f101b2052c0b48199833206b412f80d1050903660c68aa5270203620a5c04f001a43c4323810881b3495c10c80d903c50286006881f01ea191c02780bb177a02840a541ad84be2d42050c0a1033327e40d689aa82d332242ec8c98829f08f400640f5801a03d4528414b945a097c5be4125994e30043808c8e82132df4655825f145903d6006881f07fe013c11e8397000203d4084818d21f608749c092f88213013c00683ff01ea0e5c314915d0c7e08f42dd8109024903d692b85a3239e06240be80f4824b0034314804f057e0ffc22e85bb044603649c092f9043a0624118850d0afe08ca084c63f08ba18a4111844105723a8c2bf8427002e0a9408585970e56107a07ac0f5003503ee878804e81eb104477640ef8012013c01e8a2904be4ee2027c00d0c76013c60b800d141603bc00686470c5218ec02780f5246e188c34a8c6723ea2fd440f8c650be620ea07ac0ef001a18ec0278b4b04be3122077c00d0c76013c4f640e180122de205fc40f253d013e02780bf01c224c408d8629246e191c3118695183a30a440f8c3b066a0a12070c009186e02fe070804f001a24c408d8629246e191c311881f21d214fc0778695017e0ce407a8639050a31fc5fc860918e903d66728c131902335405683e501c503be6558ca70c721a0c07780bf191d03be3c180591801038e380812680ef12bc03b40e193c6013c06386290c4603840638629009e24c491b864713f20dfc40f82851459038602780c702362812063c009145102e60048bb2809f013c4e280a184be2cfa027c04f14160032027c04f072e00f2027c04f00123bc4652404f807a2d7c5028c29191e329c071833d008243ec552871906ce4b5460087011e0d010664c823d0bb2322201ec009194900365ee8009801202e401e8277073a00f413b8009001a09bc4ca80c7007a09dc004800d053100f601e80410b36013c8fb803d04d20104542404f84562a72020c03d001209b400689c4807b013c564803d04e6299201ec111001200f487d8041018e0984360404f8012013c4ca8b09001a0282027c0e1009e052c0278009007a491c020884e81c3002405c8a0481a30cfc1a28b42818f002402c803c809f02e4004c04f00121d0202cc0c702fa145402c801505a5031e317932b082e110411a81d12159002602780090bbd0166326818902fa14541e28476801300241398a6500b21a84248800880b30384004c0091389013e0638059009d031e06385530012034407782730ec903be00486aa81a3031c02c80090381031e06380d10a3e184a068c00922f5031e004917b0a3e0b1a03dc06103b501662fa93650ca20ab4004c059001249f202cd1f700b2002406386510eaa095c9e9807a818f2c244138b2a80b301641a5800901432b2412b826905f901663288b5b00b2028411f80091469028602c881f024a4734527405980b2098c004912b00b3207c39f881f00120164004824280b30344063837b0141002602c80090e82147c027800980b20d2c00485de819706ec97a40b9801a01660928a64801b016412b803d01ea0d6421c800d01de32fc5b5803d01ea0d6421c8cbf07e200f407a800d0c560d6421c840708f2105c0a7841901960bb410a84ed0026148a006c03d01ea0d640068407008f130c0238804801b016412b803d01ea0d6421c8cbf07f60fc407a8407007a0d6421c834b02d2190465f81d308f2106405c80fb05de105c0a7810900fa49e487b85b70f720a5c9c482ed001a052409d82871665042607a803d06b2))))) (q (q (q (ReplayFast.packedGroup 6 0x7520bdc2810ff2010c02683690d320cd41214171801a008c324914d24d615b43d5920721e2040c007809f02e6299433a849b0e9205ec41c84fb005a02541b481af04861fc419a8281087a11040cf402d94ca092421f84d5066a0d9c01681eb02e2081c72f4171998a32c43808c06805b495c1ea81d9005a05f40b88cb882fb081c71a4103804610540068225030249ac294920081eb22d4021913680470034935800d02fa15b42b3856f03de073407a8423083a05cc04f8649044a040c1e2852902be06040118107012a2f2412e80430e8a06ba12eca6505021fa40d791110db2092e103811f038638e2011c225001a108c294818102e615bc081815f039a0f1404f80228493284c644826b1629008e41c85670ade008c2b3856f012908e613882651611008e20e802314ca08e40eac20703aa07f471c42398086067c0d787eb0fe24e0a0eac2810fe2070e0fe84bf1c75064e26084d72111060631283ec82fb1e8400640f581ea468c00685670002180411c40f5801a05cc324920724d645343d5810302be03d40c087a1001a481c0be87950c9245342fe86250cb6172c0c9847d230e1d140ddc1af179106060068173240e49ac324914d0206057c07a90f10302259c32d856d06ca11fa0c0c00d02e6481c9358649229a040c0af80f502fb20e40bdc00d0c9219820afc62909aa4a9207ac00d0f42003432480f50f564ce490381d5013e05cc532815f008a172c30791b7004605e40f5824a82f30254140415f844a0034324914d24d614a42b680f50f56481c0ea8427013e29942e386150cb60254140815f04e904c60fe82091e6e12fc79d40df801a089493a80df0b8e4524294865b05cd03d600687ab240e07548788225084e05cc04f8649004602542048389071644dc8a4856d06d203d43f887e9020d03d60d780f5047d041e616866081eb0c9419a40c984e22992062c8ad02f102e60e080c6813f3b9404f81c30436086401a8103018a4d5204fc2950fce070c04f84cf108d027e12e93d9018e48fc08340758dce1b82035d0f100d603f48fb824901ea0a7c01e87431012208c390883d20723c7c09880b927b247dc01e8743053e09244118809107a03d4390903923ae3c7c07e81310172060407e809f019201d40bd849b0376123c11e40b9817220240be93070f8a40ea098c29f23ee3bfc0988180853f03ec3a183c880d74f4c0354299811216040ab4297852e134c26884b91d0d0a5e41284d7098241fa0a2c1450b02470a13fc5fd04fd0a4e4118b2e851f11d4828428b8b7e17047c24287881e4bfa0e5c657074e1a8c0e54277a08641542818ed484eb1fdc35487fc84e707cc10382091c7d030e01e8267018509be52385fd0b02139433240fb801a0d645de826f1afa03ea137c109167d09b6312800c84d30ea40064263828200340a68c8484c317fc97741b18362457212bc63b14c908863148041044106862c585930341092601e833b01e9060601e80c304ce0602084c1090019091e051835e84874c2426684c1202108fe9da84c109ae407a11ec10901dd08e640f8846846720e41d1423182760402117c22705620c2c3c2404f8186094c0274221908e289a10fceaf04063b5210ac2150416080c71942159c7e080478c41fb8ebe2dc20f4cadd0ec62c620eccf3303f6397a08dc11b0019074e858817883a3030420441cb8086128a0e4c2110e2d06fe26e917480ab080c0df4009801201520e0c0091739015e0048056837f002493241bb801233420dcc009105106b600485ee833300242f5418d801217c20c5c00918dd06260048cba83030024530417d80122f5a0bdc00917a105a60048cc2819f033c85c414f9fea17047b2414b935a2acc1358b608257026c09d93a6824f035c84d40bf8c52432c05f41258c7a131a056c49d10da00e471540a9815202ae55a80ad157d02a605480ab1711048e23281d88233103c18041078012210a07ac009186d038e0048ce081c31e0438c40c380122b12060c00917ba02be75f80c31592038c07a80fb18ce2df49c587a301c2320461d8cd507ca0304057870119b6049c40f922281f7095456440f59c1e3392071c0c3159203d441180fb04aa317c5bb938b0f46038463e8c35199e0f9405780e281f7208c2168e0f0c72095431f856f072e0ea449f861701f6041c3d18b3e820f0d044118285020e4e2c63a8c770182307207dc2c5169603ec01687a3015e22bc60b40fb872e315207ace0f19ba10b4707825514b6207c5bd8c6527161e8c63f83231871030e56480f504aa303c0618b7681eb03d46098ac901ea030c12a8b7c81eb03d456480fb021315bc3cc83a881f70e5c07d8255169628ec1d48617020f2dc441186391002087c5a38b73262e16244af8965119a221c27e862081f715bc1d480ff1e4903d607a80c31c1e2e4207acac91c1e4ca2070c6270a9d030e2b780c281b301045ed80d9076202fc0058a2b06820e5c11e8a1d0c061c6450981230cde03d451040d9801228a405fc04b072e0362025c04117b6036431e862922ba02fc0258122817f01045ed80d90c52002c05f83b101a208f433783fb0e32323c64c8c01194e0494243834301c10366068803c817f01045ed8ee5017e3ab2068c04117b6002c06c863d0c52198441a8397047a0974091866f07f6097c068871916e22dcc5bd875f01eb) (ReplayFast.packedGroup 6 0x3c74010807710be441c1638fad0b420632163c00900da1f8407742c59df209f2004c1e500110b0625184f905290afe0f2800900da121427381e50fc23eb42ce925d21ba063215ec3cb1e9d00260048fae84eb45cc13a42bb9082216213cc6bb0d863eac13c8f8c851f0f0c1c442219e4600320b7c16f0b820a3a089c22102250ad628185071d290ace2808e28820f041c0b642b1895a0032156c6290082211c5ed42ab886e100433442a98f3e1b2a151c4070131046620c939b02310a662678a46838708440e189a28423094c14c419387de09ac0c940b78326097c55340af96062aa412f898c813302bc04c80b7036306c410881431fdd0846558826b135506c650280fd828603f455140718c4a01c2057c00d016e10140d880af177906c60068211054219943f381b0854315bc00640e58bfe039214fc39700190a6e75985c11d950a661358b58844317042df8f8a8427405411f901e82930924808414384be094c58440fd84d62d7a05bc00d0286084c31490ad0822495c0a480b704fe03f20a1c00d017e084402082210e9a2f6a04cc00d0422084c32192e1229a103c0a180990c521a541cb929e81572eec4db833d173102661098211001a050c321914d08c610642078eeb03aa2ef414c803700660bb41cb89af0e32059c05580991e650a66006821125c2084c0a1829925bd02ae0da826b0155059e38c803b1d9d050e321914d082e4b8404181430afa09fc0b342998c86453420b8a4727c64d1a14bc4af0da90a562578900835b12bc0d6428b895e122a0ccc4af03310636257818c84fb12bc2554079895e01e213ac4af0949097625784a6804b132c012425b8bc20092127c5d90049092e2608024849312fc012424589720092121c4b5004908fe2598024847b135c012417d851605f2002c3f50009008e40180228097044402540d988d60362068c11101a108c609d8850844f296c00642258ed60baa05fc111017d06fe34e81be842f4854006421587d60fa45d041fb8f12295a0f7c69d1039079e34991ec83c300941219141047d077e2628024827f04fc00641d9a00a1fd20eac36301f60da20e6c5e70049072641685548387263412a89fe835f265c12a8a06834f2c1c1298b5c83272d5c1298b0081ab090470786e50dd2160433287e50fd602243f8821b08e2057406a80fb0e320d8c878858104fe02248ae826f2336079c18181e2831717042df8f6a8227424c7bf85d1022506267b485c3204d05f67be85c3210d01ce113807282f7139c077857305b101be0378024825307ec5bd405380a604a471341798b164ab430a40a7a362029c4cf8251130d05de10e828114c905960f081f9042905860b08165026105c62d285c88263085c09841018202055a0b6c71d09d600920b5c543004905a628292ec826f1cd40ff4129826e04a476940ef89d20a5c01240c984ee3b442808ed28143121c012c0a107f647dc0778a65019200920a2c1b3127903be07791d50ada0fec07791d502d2297c22c8643028a101c95c8439277505a641c80ee823720d424940c98142046c1fd40a199120fec11e83fb0142027c06440a1814203260648a12814311ac5ed80a1162a09ac509413184fa2992072c6050cc1015e7748f6d1ee2015c7b740a784b6099c4be406b878e01a4157806b0d9e1b34522406b9dea0f1c14d81a707c604c403584e9014e03940b68189031605a4972816a82db0f1c0348ec12291039677a806b09d204c41e380691d823c5c33180ee814f029c072926901c503961e3882b00d23b0479c88171e2d029e0068ef500d613a409883c70536069c1f180e50cca207c05340e5a3d232f2053c83518e205ac663406b9dea0f1c034821102ee4c7c05381dd271a3b040ef80e506561e8c270806b01c60d5c3c9835b1ec104c677a83c7095e077c14b410789c20252002c36f08aa001206ac58101a9016602c803c8207096c5de40df81be299207ec07d039103d63ba819e81bf067c14040d585320224118815480e7189c27682a280772f7c5c98bcc8047008c000402d81ea146a011ca2b140a208c5164011801a00ec29b85670ade4cc4324853d005a0044011840f082e027c0b98a65258a01cc4238705255a1f7c07a9383033e05e2039c5a30b1a4a9201dc03b001a008c3d5824501fa027c532809504f900ee00680230f56091407e802d08b2103c01a80430076168c2e883870bfa257440f824900e606ba016c02d001a192429e84f50a6500b60118245078a164c1c3402380460c740118649049e14f2011c00d0f42003c878800d004619248a6926b0ada1eac9038103013e05cc06a80df020e135438c802c820f00343d592070491037e532811b086e10e40cf816d0e32037c1328b1481bf036c0da89cf1d5d03560b8800d004619242b687ab0206104c04f817314ca035408d84370872067c38c92b701be450401c824a81bf15b438c819f14ca037c2c888390d02041c0ba86f3035d037e2c8883902b6041c34d87e30261035690380d5013e00343d5809481ab0034324914d24d615b406f87ab0206027c0b98a6502f6024406a417b813e29940bd87ed0fd60a0402181ae81ab03548a080430326070c748417ba1e205c4112800d00461054324914d24d614a42b687ab240e040c0b9809f0cb618542e3817b09361bb40d7417b94ca05ec3f881af0086)) (q (ReplayFast.packedGroup 6 0xc545238629236100d6014801f02220cc40e0803d27b618fc41a86eb006a0eec14483b900ea10243db843d06e6072c0834029801a007c8f58028806b1bac0ff88350eb61fec37383b30551007e040858300fe021c00f84090126022c040807f006a014c532806f02220cc4096813904e245ac13280ad1cf2026c04b8629087e47fc0af90e917b606ac7204097960602845804093803e044405c90f10349022e00f81110116024c0628408812701fc2c18081010d022e312807f011647fc5ed408b803e096c532407f803e2994198808b006600f415c831504b201fa045c56d003e014c0888331017201642c387350bf246e2029c01f0222014c0e98058810f04cc09c8e6c80a7158408d8033007a0ae42c180810662014c18a801f2361014e35280d300a502160fd8bad07ce2e8a040c111003e025203fc709166d00d60998121027238c200fc00d006a02fc0278eeb003d01e603c8f0b004a3c3a03cc23f04923c32039ce9f04923a42036c06d1dbe08fc76d406d8492009476c406b80822f6a00dc1a704be006a02ec03f0a2646ba02dc111042202ba027c04f00a33bac006404f806a43c401ec1110e0e02aa01ac80f001900ce0198343068a2e12019c2b7177500ae747823f1d0100a60158345005202fc071402b805602fc01e402b822202ac878801e80530d149a1401f828603f41a2801b84d62aba00ac01f002a092c11f8e5700363e44021847b0fe21fbc010c0290019005600f824b003608fc72b869d0012397c34887e90fe21fbc7328e671cc616fc35f879d095239843788014803f006c72c87e9021e404400f85110efe3ef200fd027021e404434e800920421a443f890290fde40943ce84a920461ae4378880b0e8e4a044b481b88037006c72d824b2039006e12280671cb10056405894880133e8c00a8e450012081c532401580420144027801509ba3e9c7d186b5003e00ac1d5803300363d3c03583cb1f1a3ebc02e827d11de441c47e81990aba16643ce872d1f59006e019801b004200547d184dd1f4e1ad40278051012622840f688ef11e23c74883892305b206647d685990d0e1bdc14b86a30eae3ea2019c4f90066007c01080151f4613747d386b50072013c028809300d63e3402e827d11da233c1be8111052900ae00d817b0036079400a803900420ddc6ba802b006601848d090ff23da471c32486ff0c5a12542d684f702f100ce03c801a8057006c03c801f0036079401080151f4613747d386b50072013c028806100d6468487f815d1f1a017413e88ef220e06642cc91950306022a00fc01b04123e7a00dc021002a3e8c26e8fa70d6a013c0d6827512050056028802106ee35d400f8eb9002a01fc044813b01d6299410481f303fa3e7c7a78f1d02ba206c277819b013a2354147920121fe0b0c0614015803e3ae4019804f00a2024c01591c900be016c5ed809b002a006a015c04f00a200840638a27024a47fc314812b1e49007e7d0804f00a2024c010812f0a06007c0638a270cca09fc09291ff240218a450b91d5131616741f789fd1f5a099c3ef91fd14c9007e0108fa100560144049850300da3c7409780a5009e054c7d184e104f200d47a788a103e6007a01ac02104f2022401a80510126140c015804f02ba0c143bc809705d23e3402e827d11d6439c433828b0166166411588d480db167c0fe818d21ba0a2a027c0510b7603ac0278021011202147d185c11e9e242c0d18f1c809f3e8c027806d1f3d016e02f9332809f3e8c2e08f4f00a216ec075809300420ddc1268f1d00b64f14020804f04fe01cc75c812f22d901ce095809b00e60202027c5c11e9e0084043804100a216ec0758093018e04bc75c809b0f8e013a02dc3ab0b823d3c1268f1d040616fc7d78f391f1a014408b83831f5a1f7c02ac6650019014601084df09b63e9c7d18fa100a23e7c02a8f1d01ce016c2e0824d1e9d039e0288f9f0042022403bc20914c9016e01084df1f4e01447cf84db1f423e8c35a8077023a3e3402a8f1d006a039c12681e51e9e06b402d82c480ef00840288f9f1242441c10481ac80a306fc78e8fa300ee04d40108fa3054600342c081bf00a23c7209ac5bb0b8204d20dfc2a3034707f453240778546299403b817b83fa3c7203bc0211f4601dc00685810546014626f8fa70d6a136c7d0803501ce3e3402e827d11de441c0cc85990b3a014209ad1a11e9d01e60f98f4e80db0a8c2dd85c100da01de2df85c1057a3eba036d3c51e9d01467d683990abd00860068fa304923e9c11f8fa1243a06fc12280930a160ddc6ba805100422f6a028c63d223500860108fa304923e9c11f8fa1037e16fc7d787e50fc200a2010cfa304923e9c11f8fa1243a0914049857b037e169c36f83911e9e17045ed40098012092a00fcef90359002615f8fa100a2079400f8f4f0b8200247d6802109b23e9c35a8915247a09f2010c051012604d412e917d00f1002600f800900da1f8c10d401f857e3e84028806d03ca0b0426c8fa7001a1ad400f817b1e3a008415d8076803f0b0415f8fa109b200342b985811f4e1ad402881e51f5a1a1c48a891b1242450c8b99107003a008400f827d031a3c7475c80410b320574107838d01b61f440d142c1857e3e8403681e5012603bc163869d008604d403c885d10be233c883818d0b320b02163c05103ca) (q (ReplayFast.packedGroup 6 0x18a4856800d003e015c31e807f000600bc06e8d7d001602ec31480852422471c7f080a10fca012452382071cde092473540a1801a02d402b4085801a007c03f8003005e03746be800b0092038202bc00d017600bc6be800b03ba037403f800314ca02140068d7d0016299405d802f01ba2f6c02b84a0810b081c0248e3e80ff00346be800b01ba00bc204405784e206aa00fc00d1afa002c5324003801a00bc06e8d7d00160124006802f00fe18fc06e8d7d0016110405d862908120254548933503e2159c02f881f23de4c4c0508a6517b6007c0b784a10006015a03fc00d0c7e03746be800b08820ae405d8223081202549c68a91266a159c02f8535262614dc3088bdb0626109c3d2816e809302140fd40338ba2030a017c00d088218a401790ac8063139c0dd402f801a03340068a51001a35f40058031238e00bc11182b908ba11042bf80bb0092494c03f85a70d3a00cc8ec806526de0cba03fc00d0fca35f4126859900162994103820901c501260068d7d049a207c22e800b08820ae4314822300920f643fc84210b5e16a4083865909aa1854293832e809311742bf83d124e2109c1538727000100c6006802f1afa002c5328273001a35f44a18bdb07ba1f94005825b0062156c2b38106806300346be894317b6002c22080bb266a0eac17c804900fe00c42ac407f83522cfa018c25b0412053c7b886b7053a1a2c8c2931a805f003422e8d7d0016110415c86290446299401780bd00fe109c1df83bd0a762f6c06387f10fda041c11d80e703ea044c0be81f301e23d9c7bc86b7006103c635985bf1eee00c6018858e81cf0ae416e8fb5064d031e0068d7d0446002c22080bd040a01fa05ec00d005e11746be800b0c52183430380bd0b621fb43ba40bd900e10842af91c7018e0f840ba87e7037607c4006402f801a11746be800b088218a4111802f00fe471c210860707c21f9c330402f801a156c858845d0572039c303802f0fce1dd2017c00d044611042bf880701e2181c21085a705b235f40058a650c520f8412687f3106a3bbc17a80bd039e2f6c103802e81e31b4c0f740e7801a42c411182b908ba11042bf80e701e21c2c35192090b2a0b947ca40f1801a0ae42208223077e169c2ad82d90c520bd40c280f122ba003422082b90c52088c32c810b0c2a149c27840f1801a1fcc28b866481d7291c00640e7801a18a433a8a47093d03360668f9481c7391c7298e6b1ce6120c73440e1840e403206ec671001900fe01d8154807300ec01c803e81b308f480f40d5991e208c66a401b803628aa05bca1d032602da045c3fd0f1e20e43de846f01160e043fe87d9075e0e8437640d38a5a0042068cf810b86425a01fc03f02ad029e0538a6481970b2c71140a18c52291c78a80cb00d6028400380390db5028678a80cb001618a4709863f0cc21c64035863b149a034c23580d101b206d44e880a113a5034e0358a4d00161c6441c80bf036a27f44ff80a18142405a065cf150129002e31d800a818f499c1f040c583160622042c2150109030e12d8bda818315b400640b986420032059c271177902be06b81b303b502b675a81f91da9028e01d8156810f021c061824920c9014e209840f064e14b4029409d813a092c087906a813b3a4411f8e82812f0b347124083838602ba03ec81f0cb6148201dc03b00fa0884081407d80fa031c04e8ab080fb00ec1338096807700341cb800d14ca00ec03e856f001a199440f82610106031c11080fb1c1e0ffc0ea8443014602cc0a080f101ee2d0405640b388ba0544223808906be000411740a3801a051c97580ac8107031c04181470f76030404b40838442003415086650f16075422e800d04c219941ff87e5060e1e148698141048d01f601d8a65010601f40a681470282003407d827f04c2028c1af817f0195028e1fb836f0146111c20c841326ea08349ac408394ca00ec1fb800d04ae05dc86280c5001a19940c780fb01de03843c580b301721b7404140c582ee03ec00685810b0a46dc0dd80e1016602e2041c00d01aa1a3201dc00d1e2a2994062803b0106003201dc0c50076003453280d30fe2296a069c00d0442383c0ea80990ade48040b6886d21a503260648249047a3a22064ce990496420a062c03b14ca088420281d1177902e642280b88167027407d80b2817302e4744823f1cf902e6087824b20c900ee0068a65017200ec041c08904dd00ee063800d1c1e08840ea82a1240247fc3328601010605dc06488450fd603ec38c809d00762f3404b8ac904aa2dcc59e816b1421020e0068261044203ec0a08147010601f4223829106be06f41898309018a0862064c177108a05b205cca65013a03ec05c814704360374063cf15001902e613180b8818b4fcc221873681732994110800d1c1e075404e821b02ee058c0ae87790171030e0439072817315bc0a840b3812e04a412a809a815b086c0bb816d02ba1b8a04ec00d1c1e0272052c27702d2032204ec22121e2075204dc1e915be1c0458d409784422ef2049c86d000e055a013c7db004d022e1fc87bd275d021e012823f21050206313923680ff0ae422e88d1046d01d628585ac80b3084c012814880a7103c92f40338c7a40ca00fc033003e00d62b3800c806700a419880350066016415c8315237100ce00f8029066200d409b80330572) (ReplayFast.packedGroup 6 0x489400c805103aa0a8c10c92c5025645344dd8119066a02a40b3401f809a0e3c02a8035003d00de00c808c803f089c0618019003e2f6c0ad80fb006d0136113801902b606c409792c500be02ec8a6840f26b6496400c805103aa026400f8bdb02b6018c095805504322b4c26f804d01f21ff445e82f10152043a026c01900a207540b780c508da02aa01bc24f0105007e26780fe8033044c01a801f053e006200fc0f1003e0a8c094804d10e1006600f802f003201ac01b808f015203c400f802f08720d349968459020d023e00f802f003201ac09380c3018e01b201bc01f005e00640358127006e023c061801f018f045c003408f80f204540364037803e00bc4e2401f853e007c04284070ffa087416c8030803f0144042840701e2015c0ab811d0dd9006600c808501fe17f402881570e8a480a00cc157003e021407f85fd070e08340e38113018e0a8c3fe9293005e023c84d8037003210e40838417050e0e7c9df4019803e0a7c06382a3010a1ff439680ff0bfa0e1c0e38113213601b401780190151031e063826d0b1603f47f082ff041a16d200fc407043a0a7c00f8157108a00c200fc21b038e007c063826d0b1605f45a0401f8c02007c071414384da03ac14f8186826f030402a40178e32005c10f41298d3605d404287f681ab0a844e2404980c601fa023c0d519a500ee02482a100760574023410f86c24f6c14d40a981523f9a080c505056503a614f8137000d00e6132803881cb120401d809481c3271406cc25904ca2ac2051ce3b049238e201cc0391641024e01f80948057012412d80e90126092c0159141008a2f6a049ce8f0402043c7a281ef20d100fe061803f054200ec070814301250126024803f053e4872033c0671d22091474b406780ce092c8404049807e0a84051826904da018c436403f8542015401f804901b100fe06c82a1007600bc01f87f1020103661508168807f0a8401f4089811201f205ed141000e02240f0409b8416092c10081f7047a412c7a18bc51ef901f603e824b01b101f672c82491cb900e658e87c515f100b609482510135003e05e800e804b1a4c8b7401d82be0092007c00f00720254007801d007201f437a8719010a002c01690f121863ef40ea8059005202ac0b08077867626c2016c039010a039438c401d801e1bd403b400f801e05dc37c8fbd0061003e3f880310fe205543f687e709f60214877847b0df24a34351898f0b3200b4098800f003a1c4c9048bdb0dde05b412d8a6507fe42f40b190f103aa05cc2df824b1d3905ce8428e871dbe3ff4622901e82db08f41248e8b1d1e392c7468e390d721a2c1c2893482ab05b409b93f480730a8401c4119881e046201cc03900ef01dc0b4403980724a3203bc22502a901263f88077009104de13680e2823b05cc026803b03aa0dac87880e5801606c2026c1730d8a19d433e803b0226021420380e502b6102c02680c3026e14f408e8fbd024e060a026c1730226101c042840b0d8a19d433e803b080e087445e821b010a039406181370a7a04747de804d0301060e948818185560a1c7a9417f818603ea0b9c78b0f1a01520afc173047e41020a5c14b02bd05ce12181728297052c12f825316150096012904a82fb08a417b4025804a40f20bdc0850ff505ae3a285d082d305ac13d816882d705ac12281df20c505ae0b5906c82f305e411f80251e8505e67a082491e7d05ce124903c82d708fc83f416984920094830416194564d0c5dd415f835e26b20aec7f100a9022e01d836a80e3058c0f1849d02c201c2044c0c90eb21d2c842824b1d3500be061802e809302241228048811340fc11f904880af1a6c0ba87f6805f050c044803b00ae0914124823f05420384049802f20d9015e1508056801b022c006400b801600320adc2ad0019056614c800c80e301c40064081810200320abc28300190396072800c82ab4524006402d805a003207ac0f50019054e0c0800c82a349a4006414f8f1e00320a6c23300190526264800c828f1e5c00641439dce0032091c123001902fe05f800c828319bc006413b8636003209cc5ed001904de0b9800c826b0e84006413384820032097d23700190116022800c824b1d4c006411d82b6003208dc1590019045e425800c8227475400641118c760032083c8110019040e2d1800c81ff211c00640fd9e02003207dc775001903de779800c81e323d400640e7a4ae0032071d15d0019038649f800c81bb47ac00640cd9eae0032063c63d0019030e31f800c817b20d400640bb8c86003205ac56100190286416800c810b20e4006407f8cc2003203ec659001901a6314800c80c7189c0064057801a3b9c044893f00ae077c012802f20fd015e01d809320c209ec01790628093077c81e402f801a1994642914901fe072200fc00d0c1a180430384250c22007a00bc09b04ca06d2001c00d0c521104856800d1afa002c00180dd002e102400684410572088c14686110c0e1834314865f003f1984523807c802f003405d80171afa002c01791d908824cd40068d7d0016007a017c00d1afa002c532800d1afa002c06e8003054a1024031806904e5005e00684410c5242b400680031afa002c00b800f00d206841c84017801a1ccc00180170b26057401782af0fb64aaa017c00d0c7a1b3c2ea401f84e62992001c00d0882)))) (q (q (ReplayFast.packedGroup 5 0xffc01480231456054c23d8088801300c401c8a6500120ae422082ee801300bc0e680c1020a042c086852d0a5200c4888803b276e002c20a805302a61c6404d80bd01920024605400b846a065c0eb4003801e02d400a80310182022c00580390006110498a81d6801700bc060810d001606c2007c02f018202d4085810d0a5a04e429480c3002a00c4888803b17b6096c53283ff080a01ac02e800f0622022c009926d082a007c038813080270304351928d0e260b8c009867f100e19ec0c8400f805e0304061803b006201f40148023145605c404486a3001e1c4c3f9867f0cf61f7201fcb0905262caa01ec0c1018610347944039821a0eb201bc085010100ae09d80e08043005400c81d500fa00f40178a2b00ee02aa00ac02b00a21fc410b8fbd003200843f484050546024401780c30e7a206440a8123081e106405881d505e61a7c9ed8014803700bc00c8051003600dc0a5402180560a8c3f887ef00c2083c010821722820272015c7f1007e00ac01c407599b633644118c9880732994061807f00d208e2015c7f1042e00fc53287e90056030c0ae83fd05ae04ec07d81cd00ea3604069803880eb0364532403f8fe200fa02ac02f138900fe06a8054805f030c150803f029204cc01781090759018601f8061000e0252039c2a30129019e0bf849c80c3019c0308073047a092c844406180ea030403085c102d62f6a03ac0c102d62f6c35480d080db0064532406180c23e0c05a80611f0600d40368f8704923e02036c0611f0601b426f921d1ef608fc7c0406d80c23e0c01a8e4304963e02030c53f00a901660a082230a26040c073843f00ea03ca005c0190016022a01dc059049200ea02ccd030496378a01dc23d19f9007601d803102f2024c02c8169054201ac036805900620a8c00e846d02d20a8400c806b000e0184041406d80620484096807900da02d40954083930e08b4041403b806200ec0494083a13601b202cc1690542020c01880590182024c0ea806b21e206c2041c05902d200c400c8a7a8013002416480968013032c004406384da033a02fd2a303d5011e020881f0542030402f8063008e03b405b4063803229941508a1d103e030c13280cd00fd009e21b840308aa0dbc3ed8347004e07647af405f903e0136061813a8083207c02a403b841a001a017c2a1005e00ec077401f8b5a2112003c02f009a00640208159003e001c3f2802f009a00642e8804180d606c2003c01f053e003c061802f009a01045ed8b31000e021c025c01900a206c4088804b001606d2020c02f0082013400c81b0809b04f414f92c501764534207804d00d2002c94f404d8176) (q (ReplayFast.packedGroup 4 0x4dc0064003818600bc005800300da021409d801901b6035c1c98005266605140b2400d810a2444061800b000601b4042813b0e32003401680ac801b00bc054400b818600bc0368455010a04ec00c8d81006e053c0a6847d00a2037c07a8439046202a400b40038022021410b80dd006a04d400681250016003c904800280170064005400d805e021410b801900ca076c5948393002200d409a87190016000e01780c3010a04ec00c80af001a1a4c036800f033a128c02380a50416000a008c02f00320094036800d0501003e04280570ffa1a9c018400d8186006434980850276079c8a782b10019001e003821a801700bc9c6807a801300048a085c90ff9000e0db81011c5a0ad473e4001802a000407780e902d100060178073016a000c000801501820084532825b17b604fc01d80310012018c02280430fce019a004c0310936475c00881410759000e06080010042299412d80c3002a00ec0188085080604ec06a8bdb00de000c422811f0145000e0318f9b05fd00060178001010a030c09d801914ca43c40704001816a000c00a80c302720024532825b039a2f6c00080450fce03ea000c02f0062030403a8001023601640534009802a00c4001803d0192046c017804a800700bc00a803b0062030405a85290a5a003c001807d0012) (ReplayFast.packedGroup 3 0xc5de400580aa0144002826b04be09c45328011068a013c557401181d603dc002801100aa097c1358ab100aa09c4532809f17b64d6c1358afb050a2bcc0a1824f163d00469158054800b01540028a65000602cc02a400f9506051c2968150801b0144376400b81421f2a002c019017d000e00181570001000e061808501f6055c061802f00da000c042813b00320014028800b00be067c951814d21fe1aa4019400b810a01b4140801901c900160428005001200740058d8101a6044a005c0c3005e0214015806c800b030c04280488007021400187db02f6015c3fb805102ae009c02281948007021410b80850006))) (q (ReplayFast.packedGroup 2 0x14401f400784d60152002c003000e0014017805100d20582003c055000a09b40348007177a09ac5978055001e054409f805b006a093c5ed400780aa00140348bbd04d6097c5588055177a09c4532834504d6027c5ed935b000a09b40348afb163e0a145798405000e093c01a81c526063c92002c0050023) (q (ReplayFast.packedGroup 1 0x1340098003002a002c09f881f042e0004004801d00ae0032001c01b00060eb2003c005001e001a00ac81f02fd004e01a8040800f000c40f80b9000e) (ReplayFast.packedGroup 0 0x44002881f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34213 : (runProg 6 (evenMask 217) (s34213,get4 s34213 0) p34213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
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
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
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
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h62 h80 h84 h99 h103 h108 h124 h126
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4305 u20 20) u62 62) u84 84) u126 126)
  have u81 := (R (R (R (R Z4306 u20 20) u62 62) u84 84) u126 126)
  have u33 := (R (R (R (R Z4307 u20 20) u62 62) u84 84) u126 126)
  have u97 := (R (R (R (R Z4308 u20 20) u62 62) u84 84) u126 126)
  have good : Claims4 f s34213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u45 (R u29 Z3121 29) 45),Z7608,(R u1 Z3 1)⟩,⟨(R u44 Z580 44),Z4854,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1451,(R (R Z5462 u62 62) u126 126),Z1451,Z1451⟩,⟨(R u109 Z2316 109),Z6660,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z176,Z3427,(R Z7775 u99 99),Z176⟩,⟨Z883,Z5006,Z883,Z883⟩,⟨(R Z1657 u80 80),(R (R Z5707 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),Z6846,(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z340,Z3696,Z340,Z340⟩,⟨Z1160,Z5139,Z1160,Z1160⟩,⟨Z1936,Z6000,Z1936,Z1936⟩,⟨Z2750,Z7094,Z2750,Z2750⟩⟩,⟨⟨Z489,Z4753,Z489,Z489⟩,⟨Z1322,(R (R Z5314 u20 20) u84 84),Z1322,Z1322⟩,⟨Z2074,(R Z6367 u99 99),Z2074,Z2074⟩,⟨Z2879,(R Z7369 u99 99),Z2879,Z2879⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3272,(R Z7655 u99 99),(R u1 Z37 1)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R Z4887 u62 62) u126 126),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1495 93),Z5533,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2336 45),Z6712,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3498,Z7835,(R u65 Z232 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5059,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R Z1762 u97 97),(R (R Z5741 u62 62) u126 126),(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u113 Z2553 113),Z6875,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u16 Z361 16),Z3797,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1193,Z5177,Z1193,Z1193⟩,⟨Z1974,Z6080,Z1974,Z1974⟩,⟨Z2796,Z7205,Z2796,Z2796⟩⟩,⟨⟨Z509,Z4775,Z509,Z509⟩,⟨Z1355,(R (R Z5340 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u44 Z2152 44),Z6432,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u113 Z2927 113),Z7502,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3318,Z7691,(R u65 Z69 65)⟩,⟨(R u16 Z729 16),(R (R Z4921 u20 20) u84 84),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u93 Z1534 93),Z5601,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z6771,(R u109 Z2411 109),(R u109 Z2411 109)⟩⟩,⟨⟨Z284,Z3575,Z284,Z284⟩,⟨(R u93 Z1083 93),(R (R Z5081 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u44 Z1827 44),(R (R Z5781 u62 62) u126 126),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u49 Z2590 49),Z6951,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z385,Z3842,Z385,Z385⟩,⟨Z1216,Z5217,Z1216,Z1216⟩,⟨Z2041,Z6168,Z2041,Z2041⟩,⟨Z2835,Z7251,Z2835,Z2835⟩⟩,⟨⟨Z544,(R (R Z4794 u20 20) u84 84),Z544,Z544⟩,⟨Z1391,(R (R Z5375 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u44 Z2198 44),(R Z6500 u99 99),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z2999,Z7520,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,(R Z7733 u99 99),(R u65 Z116 65)⟩,⟨(R u16 Z786 16),(R (R Z4947 u20 20) u84 84),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u93 Z1592 93),Z5642,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2484 u80 80) u108 108),Z6825,(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z300,Z3635,Z300,Z300⟩,⟨Z1135,Z5103,Z1135,Z1135⟩,⟨(R (R Z1865 u99 99) u108 108),(R (R Z5864 u62 62) u126 126),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u124 Z2659 124),(R Z7008 u99 99),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1248 u84 84),Z5267,(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2058 103),Z6248,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2857,Z7318,Z2857,Z2857⟩⟩,⟨⟨Z563,Z4822,Z563,Z563⟩,⟨Z1412,(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),Z1412,Z1412⟩,⟨(R u44 Z2251 44),(R Z6572 u99 99),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u124 Z3080 124),Z7543,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3211,(R Z7634 u99 99),(R u1 Z9 1)⟩,⟨(R u44 (R u16 Z584 16) 44),Z4859,(R u44 (R u16 Z584 16) 44),(R u44 (R u16 Z584 16) 44)⟩,⟨(R Z1460 u84 84),Z5472,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R u109 Z2321 109),Z6676,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z185,Z3455,(R Z7786 u99 99),Z185⟩,⟨(R (R Z907 u17 17) u20 20),Z5015,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1733 u33 33),(R (R Z5715 u62 62) u126 126),(R Z1733 u33 33),(R Z1733 u33 33)⟩,⟨(R u49 Z2525 49),(R Z6851 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u103 Z344 103),Z3729,(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1178,(R (R Z5146 u62 62) u126 126),Z1178,Z1178⟩,⟨Z1948,Z6016,Z1948,Z1948⟩,⟨Z2763,Z7127,Z2763,Z2763⟩⟩,⟨⟨Z496,Z4758,Z496,Z496⟩,⟨Z1336,(R (R Z5318 u20 20) u84 84),Z1336,Z1336⟩,⟨(R u45 Z2084 45),Z6380,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2883,Z7390,Z2883,Z2883⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3285 u60 60) u62 62),(R Z7659 u99 99),(R u1 Z41 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z4896 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1500,(R (R Z5540 u62 62) u126 126),Z1500,Z1500⟩,⟨(R u109 Z2359 109),Z6721,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨Z261,Z3505,Z7848,Z261⟩,⟨(R (R Z983 u81 81) u84 84),Z5066,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1788 u33 33) u39 39),Z5749,(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2557 113),Z6882,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z365,Z3813,Z365,Z365⟩,⟨Z1197,(R (R Z5185 u62 62) u126 126),Z1197,Z1197⟩,⟨(R u103 Z2007 103),Z6100,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u103 Z2816 103),Z7210,(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z519,Z4780,Z519,Z519⟩,⟨Z1359,(R (R Z5347 u20 20) u84 84),Z1359,Z1359⟩,⟨Z2172,Z6448,Z2172,Z2172⟩,⟨Z2942,Z7507,Z2942,Z2942⟩⟩⟩,⟨⟨⟨Z88,Z3323,(R Z7697 u99 99),Z88⟩,⟨(R Z772 u80 80),Z4930,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u29 Z1557 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),Z6796,(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨Z288,Z3586,Z288,Z288⟩,⟨Z1108,(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z1108,Z1108⟩,⟨Z1831,(R (R Z5788 u62 62) u126 126),Z1831,Z1831⟩,⟨(R u113 Z2605 113),Z6972,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z392,Z3852,Z392,Z392⟩,⟨(R Z1226 u20 20),Z5242,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨Z2046,Z6188,Z2046,Z2046⟩,⟨Z2843,Z7285,Z2843,Z2843⟩⟩,⟨⟨Z548,Z4799,Z548,Z548⟩,⟨Z1395,(R (R (R (R Z5380 u20 20) u62 62) u84 84) u126 126),Z1395,Z1395⟩,⟨Z2234,Z6524,Z2234,Z2234⟩,⟨(R Z3023 u60 60),Z7526,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3375,(R Z7739 u99 99),(R u65 Z128 65)⟩,⟨(R u16 Z790 16),Z4957,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1604,Z5656,Z1604,Z1604⟩,⟨(R u49 Z2490 49),Z6829,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z323 u39 39),Z3642,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1140,(R (R Z5113 u62 62) u126 126),Z1140,Z1140⟩,⟨(R (R Z1869 u99 99) u108 108),Z5946,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u124 Z2668 124),Z7057,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z459,Z3888,Z459,Z459⟩,⟨(R Z1252 u84 84),Z5273,(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨(R u103 Z2062 103),Z6264,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2864,(R Z7334 u99 99),Z2864,Z2864⟩⟩,⟨⟨Z567,Z4833,Z567,Z567⟩,⟨Z1419,(R (R Z5429 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u44 Z2260 44),(R Z6588 u99 99),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R u124 Z3087 124),Z7554,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3237,(R Z7643 u99 99),(R u65 Z20 65)⟩,⟨Z599,Z4864,Z599,Z599⟩,⟨(R u93 Z1485 93),Z5498,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2325 109),Z6683,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z191 u84 84),Z3470,(R Z7793 u99 99),(R Z191 u84 84)⟩,⟨(R (R Z930 u81 81) u84 84),Z5037,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R Z1737 u33 33),Z5724,(R Z1737 u33 33),(R Z1737 u33 33)⟩,⟨(R u49 Z2529 49),(R Z6855 u99 99),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z353,Z3739,Z353,Z353⟩,⟨Z1182,Z5152,Z1182,Z1182⟩,⟨Z1962,Z6036,Z1962,Z1962⟩,⟨Z2776,(R Z7144 u99 99),Z2776,Z2776⟩⟩,⟨⟨Z500,Z4763,Z500,Z500⟩,⟨Z1344,(R (R Z5323 u20 20) u84 84),Z1344,Z1344⟩,⟨(R u109 Z2121 109),Z6396,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2888,Z7491,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3299,Z7664,(R u1 Z45 1)⟩,⟨Z714,(R (R Z4905 u20 20) u84 84),Z714,Z714⟩,⟨(R u29 Z1505 29),Z5568,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R Z2381 u126 126),Z6740,(R Z2381 u126 126),(R Z2381 u126 126)⟩⟩,⟨⟨Z268,Z3531,Z268,Z268⟩,⟨(R Z988 u81 81),(R (R Z5071 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1819,(R (R Z5759 u62 62) u126 126),Z1819,Z1819⟩,⟨(R u49 Z2576 49),Z6918,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z369,Z3821,Z369,Z369⟩,⟨Z1201,(R (R Z5193 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 Z2023 103),Z6120,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2820,Z7230,Z2820,Z2820⟩⟩,⟨⟨Z534,(R (R Z4785 u20 20) u84 84),Z534,Z534⟩,⟨Z1370,(R (R Z5357 u20 20) u84 84),Z1370,Z1370⟩,⟨(R Z2183 u108 108),Z6464,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2970 u60 60),Z7511,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3327,(R Z7703 u99 99),(R u1 Z92 1)⟩,⟨(R u16 Z778 16),(R (R Z4937 u20 20) u84 84),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u29 Z1568 29),(R (R Z5615 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2435,Z6805,Z2435,Z2435⟩⟩,⟨⟨Z292,Z3595,Z292,Z292⟩,⟨Z1122,Z5091,Z1122,Z1122⟩,⟨(R u44 Z1835 44),(R (R Z5809 u62 62) u126 126),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R Z2626 u99 99),Z6982,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R Z401 u80 80),Z3857,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1231,(R (R Z5256 u62 62) u126 126),Z1231,Z1231⟩,⟨Z2050,Z6204,Z2050,Z2050⟩,⟨Z2847,Z7309,Z2847,Z2847⟩⟩,⟨⟨Z555,Z4804,Z555,Z555⟩,⟨Z1402,(R (R Z5398 u20 20) u84 84),Z1402,Z1402⟩,⟨(R (R Z2239 u99 99) u108 108),Z6540,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R u124 Z3030 124),(R Z7531 u99 99),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3385,Z7747,(R Z162 u20 20)⟩,⟨(R u16 Z794 16),(R (R Z4977 u62 62) u126 126),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u16 Z1625 16),Z5668,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u49 Z2499 49),Z6834,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z329,Z3649,Z329,Z329⟩,⟨Z1144,Z5120,Z1144,Z1144⟩,⟨(R u109 Z1906 109),Z5968,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2682 49),Z7085,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z475,Z4740,Z475,Z475⟩,⟨(R u93 Z1286 93),(R (R Z5283 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u103 Z2066 103),Z6292,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2871,Z7347,Z2871,Z2871⟩⟩,⟨⟨(R u16 Z571 16),Z4840,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨(R (R Z1438 u20 20) u60 60),Z5437,(R (R Z1438 u20 20) u60 60),(R (R Z1438 u20 20) u60 60)⟩,⟨(R (R u44 Z2268 44) u60 60),Z6608,(R (R u44 Z2268 44) u60 60),(R (R u44 Z2268 44) u60 60)⟩,⟨(R u124 Z3096 124),Z7562,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3260,Z7649,(R u65 Z28 65)⟩,⟨(R (R Z614 u80 80) u108 108),Z4870,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z5521,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2330 45),Z6696,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z195 1),Z3491,Z7809,(R u1 Z195 1)⟩,⟨(R Z934 u81 81),(R (R Z5052 u62 62) u126 126),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1756,(R (R Z5736 u62 62) u126 126),Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z6869,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z357,Z3767,Z357,Z357⟩,⟨Z1187,Z5161,Z1187,Z1187⟩,⟨Z1969,Z6060,Z1969,Z1969⟩,⟨(R Z2784 u126 126),Z7177,(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z504,(R (R Z4768 u20 20) u84 84),Z504,Z504⟩,⟨Z1349,(R (R Z5329 u20 20) u84 84),Z1349,Z1349⟩,⟨Z2136,Z6412,Z2136,Z2136⟩,⟨Z2892,Z7496,Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R u124 Z3309 124),Z7684,(R u65 Z65 65)⟩,⟨(R Z720 u80 80),Z4912,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1528 93),(R (R Z5582 u62 62) u126 126),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2394 45),(R Z6755 u99 99),(R u45 Z2394 45),(R u45 Z2394 45)⟩⟩,⟨⟨Z276,Z3546,Z276,Z276⟩,⟨(R u93 Z1070 93),(R (R Z5075 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u44 Z1823 44),(R (R Z5772 u62 62) u126 126),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2586 49),Z6947,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u16 Z373 16),Z3826,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1209,(R (R Z5198 u20 20) u84 84),Z1209,Z1209⟩,⟨(R u103 Z2027 103),(R Z6136 u99 99),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u103 Z2829 103),Z7240,(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨Z539,(R (R Z4789 u20 20) u84 84),Z539,Z539⟩,⟨Z1385,(R (R Z5368 u20 20) u84 84),Z1385,Z1385⟩,⟨(R Z2188 u108 108),Z6484,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u124 Z2986 124),Z7516,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3351,Z7725,(R u1 Z102 1)⟩,⟨(R u16 Z782 16),(R (R Z4942 u20 20) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u93 Z1582 93),Z5633,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2469,(R Z6820 u99 99),Z2469,Z2469⟩⟩,⟨⟨Z296,Z3619,Z296,Z296⟩,⟨Z1131,Z5096,Z1131,Z1131⟩,⟨Z1856,(R (R Z5848 u62 62) u126 126),Z1856,Z1856⟩,⟨(R Z2651 u20 20),(R Z6992 u99 99),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z406,Z3875,Z406,Z406⟩,⟨Z1241,Z5261,Z1241,Z1241⟩,⟨(R Z2054 u39 39),Z6228,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2853,Z7314,Z2853,Z2853⟩⟩,⟨⟨Z559,Z4814,Z559,Z559⟩,⟨Z1408,(R (R Z5404 u20 20) u84 84),Z1408,Z1408⟩,⟨(R u44 Z2244 44),Z6560,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u124 Z3034 124),(R Z7538 u99 99),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3413,Z7762,(R Z166 u20 20)⟩,⟨(R u16 Z798 16),(R (R Z4989 u62 62) u126 126),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨(R Z1653 u80 80),Z5693,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u113 Z2508 113),Z6840,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u103 Z333 103),Z3689,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1148,Z5131,Z1148,Z1148⟩,⟨Z1924,Z5988,Z1924,Z1924⟩,⟨(R u113 Z2720 113),Z7090,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z483,Z4746,Z483,Z483⟩,⟨(R Z1304 u81 81),(R (R Z5305 u62 62) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2070,Z6360,Z2070,Z2070⟩,⟨Z2875,Z7360,Z2875,Z2875⟩⟩,⟨⟨(R u44 Z575 44),(R (R Z4847 u62 62) u126 126),(R u44 Z575 44),(R u44 Z575 44)⟩,⟨(R u124 Z1443 124),(R (R Z5452 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u45 Z2312 45),Z6624,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3102 u108 108) 124),Z7596,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 (R u93 Z3147 93) 109),Z7611,(R u1 Z4 1)⟩,⟨(R u44 Z581 44),Z4855,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u124 Z1452 124),Z5464,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u109 Z2318 109),Z6664,(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z178,Z3430,(R Z7782 u99 99),Z178⟩,⟨(R (R Z904 u17 17) u20 20),Z5007,(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R Z1658 u80 80),Z5710,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2522,Z6847,Z2522,Z2522⟩⟩,⟨⟨(R u103 Z341 103),Z3725,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1167,Z5141,Z1167,Z1167⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨Z2753,Z7099,Z2753,Z2753⟩⟩,⟨⟨Z491,Z4754,Z491,Z491⟩,⟨Z1323,(R (R Z5315 u20 20) u84 84),Z1323,Z1323⟩,⟨Z2075,(R Z6368 u99 99),Z2075,Z2075⟩,⟨Z2880,Z7376,Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3273,(R Z7656 u99 99),(R u1 Z38 1)⟩,⟨(R u109 (R u93 Z654 93) 109),Z4888,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1497 93),Z5535,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2338 45),Z6717,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z244,Z3500,Z7844,Z244⟩,⟨(R Z962 u17 17),Z5062,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1763 u97 97),Z5742,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u113 Z2554 113),Z6876,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3799,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1194,Z5179,Z1194,Z1194⟩,⟨Z1975,Z6084,Z1975,Z1975⟩,⟨Z2802,(R Z7206 u99 99),Z2802,Z2802⟩⟩,⟨⟨Z510,Z4777,Z510,Z510⟩,⟨Z1356,(R (R Z5341 u20 20) u84 84),Z1356,Z1356⟩,⟨Z2156,Z6436,Z2156,Z2156⟩,⟨(R u113 Z2928 113),(R Z7503 u99 99),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3319,Z7692,(R u65 Z70 65)⟩,⟨Z750,Z4922,Z750,Z750⟩,⟨(R Z1552 u126 126),Z5602,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2412 109),Z6778,(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨Z285,Z3581,Z285,Z285⟩,⟨(R Z1091 u81 81),(R (R Z5082 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1828,Z5782,Z1828,Z1828⟩,⟨(R u49 Z2591 49),Z6953,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z386,Z3843,Z386,Z386⟩,⟨Z1217,Z5218,Z1217,Z1217⟩,⟨Z2042,Z6172,Z2042,Z2042⟩,⟨Z2840,(R Z7259 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z545,(R (R Z4795 u20 20) u84 84),Z545,Z545⟩,⟨Z1392,(R (R Z5376 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u44 Z2199 44),Z6504,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨Z3012,Z7521,Z3012,Z3012⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,(R Z7735 u99 99),(R u65 Z117 65)⟩,⟨(R u16 Z787 16),(R (R Z4948 u20 20) u84 84),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u93 Z1593 93),Z5643,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R Z2485 u80 80),Z6826,(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z308,Z3637,Z308,Z308⟩,⟨Z1136,Z5105,Z1136,Z1136⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5868 u62 62) u126 126),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2660,Z7029,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z446 65),Z3884,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1249 u84 84),Z5268,(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2059 103),Z6252,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2858,Z7319,Z2858,Z2858⟩⟩,⟨⟨Z564,(R (R Z4824 u62 62) u126 126),Z564,Z564⟩,⟨Z1413,Z5420,Z1413,Z1413⟩,⟨(R u44 Z2253 44),(R Z6578 u99 99),(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨(R u124 Z3082 124),Z7544,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3216,Z7635,(R u1 Z12 1)⟩,⟨(R u44 Z585 44),Z4861,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u29 Z1473 29),Z5490,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2322 109),Z6680,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3456,(R Z7788 u99 99),(R Z188 u84 84)⟩,⟨Z926,(R (R Z5019 u62 62) u126 126),Z926,Z926⟩,⟨(R Z1734 u33 33),Z5718,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u49 Z2526 49),(R Z6852 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u103 Z345 103),Z3730,(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1179,Z5147,Z1179,Z1179⟩,⟨Z1951,Z6020,Z1951,Z1951⟩,⟨Z2764,(R Z7128 u99 99),Z2764,Z2764⟩⟩,⟨⟨Z497,Z4759,Z497,Z497⟩,⟨Z1337,(R (R Z5320 u20 20) u84 84),Z1337,Z1337⟩,⟨(R u109 Z2110 109),Z6384,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2884,Z7395,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u124 Z3295 124),Z7661,(R u1 Z42 1)⟩,⟨Z671,(R (R Z4899 u62 62) u126 126),Z671,Z671⟩,⟨(R u29 Z1501 29),Z5544,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2360 109),Z6723,(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z262,Z3506,Z262,Z262⟩,⟨(R (R Z984 u81 81) u84 84),Z5067,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1789 u33 33),(R (R Z5752 u62 62) u126 126),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2558 113),Z6887,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z366,Z3814,Z366,Z366⟩,⟨Z1198,(R (R Z5188 u62 62) u126 126),Z1198,Z1198⟩,⟨(R u103 Z2012 103),Z6104,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2817,Z7212,Z2817,Z2817⟩⟩,⟨⟨Z522,(R (R Z4782 u62 62) u126 126),Z522,Z522⟩,⟨Z1360,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z1360,Z1360⟩,⟨Z2179,Z6452,Z2179,Z2179⟩,⟨Z2946,Z7508,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3324,(R Z7699 u99 99),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),Z4931,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u29 Z1564 29),Z5607,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R Z6797 u99 99),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩⟩,⟨⟨Z289,Z3589,Z289,Z289⟩,⟨Z1111,(R (R Z5087 u20 20) u84 84),Z1111,Z1111⟩,⟨(R u44 Z1832 44),(R (R Z5800 u62 62) u126 126),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2612 113),(R Z6973 u99 99),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z395,Z3854,Z395,Z395⟩,⟨(R Z1227 u20 20),(R (R Z5245 u62 62) u126 126),(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨Z2047,Z6192,Z2047,Z2047⟩,⟨Z2844,Z7291,Z2844,Z2844⟩⟩,⟨⟨Z550,Z4800,Z550,Z550⟩,⟨Z1396,(R (R Z5381 u20 20) u84 84),Z1396,Z1396⟩,⟨(R (R Z2236 u99 99) u108 108),Z6528,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u124 Z3026 124),Z7528,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3378,(R Z7740 u99 99),(R Z139 u99 99)⟩,⟨(R u16 Z791 16),Z4960,(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1606,Z5657,Z1606,Z1606⟩,⟨(R u49 Z2492 49),(R Z6830 u99 99),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z325 u39 39),Z3644,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1141,Z5116,Z1141,Z1141⟩,⟨(R Z1870 u108 108),Z5956,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u124 Z2671 124),Z7082,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z465,Z4733,Z465,Z465⟩,⟨(R Z1253 u84 84),(R (R Z5275 u62 62) u126 126),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨(R u103 Z2063 103),Z6272,(R u103 Z2063 103),(R u103 Z2063 103)⟩,⟨Z2867,Z7341,Z2867,Z2867⟩⟩,⟨⟨Z568,Z4834,Z568,Z568⟩,⟨Z1425,Z5432,Z1425,Z1425⟩,⟨(R (R u44 Z2263 44) u60 60),(R Z6592 u99 99),(R (R u44 Z2263 44) u60 60),(R (R u44 Z2263 44) u60 60)⟩,⟨(R u124 Z3089 124),Z7555,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3246,Z7644,(R u65 Z21 65)⟩,⟨Z605,(R (R Z4866 u62 62) u126 126),Z605,Z605⟩,⟨(R u93 Z1486 93),(R (R Z5508 u62 62) u126 126),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2326 109),Z6684,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z192 u84 84),Z3471,(R Z7794 u99 99),(R Z192 u84 84)⟩,⟨(R (R Z931 u81 81) u84 84),(R (R Z5040 u62 62) u126 126),(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1750,Z5732,Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6857,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z354,Z3756,Z354,Z354⟩,⟨Z1183,Z5153,Z1183,Z1183⟩,⟨Z1963,Z6048,Z1963,Z1963⟩,⟨(R Z2781 u126 126),Z7148,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z501,Z4764,Z501,Z501⟩,⟨Z1345,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1345,Z1345⟩,⟨(R u109 Z2122 109),Z6400,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2889,(R Z7492 u99 99),Z2889,Z2889⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3300,Z7665,(R u65 Z62 65)⟩,⟨Z715,Z4906,Z715,Z715⟩,⟨(R u29 Z1506 29),(R (R Z5570 u62 62) u126 126),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2383 45),Z6748,(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨Z269,Z3533,Z269,Z269⟩,⟨Z1042,Z5072,Z1042,Z1042⟩,⟨(R u44 Z1820 44),Z5760,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2577 49),Z6920,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u16 Z370 16),Z3823,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1203,(R (R Z5194 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u103 (R Z2024 u99 99) 103),Z6124,(R u103 (R Z2024 u99 99) 103),(R u103 (R Z2024 u99 99) 103)⟩,⟨(R u103 Z2821 103),Z7233,(R u103 Z2821 103),(R u103 Z2821 103)⟩⟩,⟨⟨Z535,(R (R Z4786 u20 20) u84 84),Z535,Z535⟩,⟨Z1380,(R (R Z5358 u20 20) u84 84),Z1380,Z1380⟩,⟨(R Z2184 u108 108),Z6472,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7512,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3328,(R Z7704 u99 99),(R u1 Z99 1)⟩,⟨(R u16 Z779 16),(R (R Z4939 u20 20) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u29 Z1569 29),Z5618,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u44 (R u16 Z2453 16) 44),Z6807,(R u44 (R u16 Z2453 16) 44),(R u44 (R u16 Z2453 16) 44)⟩⟩,⟨⟨Z293,Z3596,Z293,Z293⟩,⟨Z1124,Z5092,Z1124,Z1124⟩,⟨(R u44 Z1836 44),(R (R Z5812 u62 62) u126 126),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2628,Z6984,Z2628,Z2628⟩⟩,⟨⟨(R Z403 u80 80),Z3861,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1235,Z5257,Z1235,Z1235⟩,⟨(R Z2051 u39 39),Z6212,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨Z2850,Z7310,Z2850,Z2850⟩⟩,⟨⟨Z556,Z4806,Z556,Z556⟩,⟨Z1403,(R (R Z5399 u20 20) u84 84),Z1403,Z1403⟩,⟨(R (R Z2240 u99 99) u108 108),Z6548,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R u124 Z3031 124),(R Z7533 u99 99),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩⟩,⟨⟨⟨Z163,Z3386,Z7754,Z163⟩,⟨(R u16 Z795 16),Z4979,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1628,(R (R Z5670 u62 62) u126 126),Z1628,Z1628⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z6837,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨(R u103 Z330 103),Z3651,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1145,(R (R Z5125 u62 62) u126 126),Z1145,Z1145⟩,⟨(R u109 (R u103 Z1911 103) 109),Z5976,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R u113 Z2708 113),(R Z7086 u99 99),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z478,Z4741,Z478,Z478⟩,⟨(R u93 Z1287 93),(R (R Z5296 u62 62) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2067,Z6352,Z2067,Z2067⟩,⟨Z2872,Z7351,Z2872,Z2872⟩⟩,⟨⟨(R u44 (R u16 Z572 16) 44),Z4842,(R u44 (R u16 Z572 16) 44),(R u44 (R u16 Z572 16) 44)⟩,⟨(R (R Z1439 u20 20) u60 60),Z5439,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u45 Z2297 45),Z6612,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7570,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3261,Z7651,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R Z616 u80 80) u108 108),Z4872,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1492 93),Z5526,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u45 Z2331 45),Z6700,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u65 Z221 65),Z3493,Z7810,(R u65 Z221 65)⟩,⟨Z936,(R (R Z5056 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1759 u97 97),Z5737,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨(R u113 Z2550 113),Z6870,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3793,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1190,(R (R Z5163 u62 62) u126 126),Z1190,Z1190⟩,⟨Z1971,Z6064,Z1971,Z1971⟩,⟨(R Z2785 u126 126),Z7202,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z506,Z4769,Z506,Z506⟩,⟨Z1350,(R (R Z5330 u20 20) u84 84),Z1350,Z1350⟩,⟨(R u44 Z2138 44),(R Z6416 u99 99),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z2893,Z7499,Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3310,Z7687,(R u65 Z66 65)⟩,⟨(R Z721 u80 80),Z4914,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1529 93),(R (R Z5586 u62 62) u126 126),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2398 45),Z6758,(R u45 Z2398 45),(R u45 Z2398 45)⟩⟩,⟨⟨Z277,Z3547,Z277,Z277⟩,⟨(R u93 Z1076 93),(R (R Z5077 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1824,Z5774,Z1824,Z1824⟩,⟨(R u49 Z2587 49),Z6948,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z380,Z3827,Z380,Z380⟩,⟨Z1210,(R (R Z5203 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u103 (R Z2028 u99 99) 103),Z6148,(R u103 (R Z2028 u99 99) 103),(R u103 (R Z2028 u99 99) 103)⟩,⟨(R u103 Z2830 103),Z7242,(R u103 Z2830 103),(R u103 Z2830 103)⟩⟩,⟨⟨Z541,(R (R Z4790 u20 20) u84 84),Z541,Z541⟩,⟨Z1388,(R (R Z5369 u20 20) u84 84),Z1388,Z1388⟩,⟨Z2189,Z6488,Z2189,Z2189⟩,⟨(R u124 Z2987 124),Z7517,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3352,Z7726,(R u1 Z103 1)⟩,⟨(R u16 Z783 16),(R (R Z4943 u20 20) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1583 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2475,Z6821,Z2475,Z2475⟩⟩,⟨⟨Z297,Z3620,Z297,Z297⟩,⟨Z1132,Z5097,Z1132,Z1132⟩,⟨Z1857,(R (R Z5852 u62 62) u126 126),Z1857,Z1857⟩,⟨(R (R Z2652 u20 20) u60 60),Z6995,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u1 Z408 1),Z3880,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1242,Z5263,Z1242,Z1242⟩,⟨(R Z2055 u39 39),Z6232,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2854,Z7315,Z2854,Z2854⟩⟩,⟨⟨Z560,Z4815,Z560,Z560⟩,⟨Z1409,(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),Z1409,Z1409⟩,⟨(R u44 Z2246 44),Z6564,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u124 Z3035 124),Z7540,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3417,Z7765,(R Z167 u20 20)⟩,⟨(R u16 Z799 16),Z4996,(R u16 Z799 16),(R u16 Z799 16)⟩,⟨Z1654,Z5694,Z1654,Z1654⟩,⟨(R u113 Z2511 113),Z6842,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z334,Z3690,Z334,Z334⟩,⟨Z1154,(R (R Z5136 u62 62) u126 126),Z1154,Z1154⟩,⟨Z1925,Z5992,Z1925,Z1925⟩,⟨Z2731,Z7091,Z2731,Z2731⟩⟩,⟨⟨Z485,(R (R Z4749 u62 62) u126 126),Z485,Z485⟩,⟨Z1307,(R (R Z5308 u62 62) u126 126),Z1307,Z1307⟩,⟨Z2071,Z6364,Z2071,Z2071⟩,⟨Z2876,Z7361,Z2876,Z2876⟩⟩,⟨⟨(R u16 Z576 16),Z4849,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1445,Z5457,Z1445,Z1445⟩,⟨(R u109 Z2313 109),Z6626,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u124 (R Z3103 u108 108) 124),(R Z7597 u99 99),(R u124 (R Z3103 u108 108) 124),(R u124 (R Z3103 u108 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u109 (R u93 Z3150 93) 109),Z7625,(R u1 Z5 1)⟩,⟨(R u16 Z582 16),(R (R Z4857 u62 62) u126 126),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u124 Z1455 124),Z5467,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u109 Z2319 109),Z6668,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z180,Z3451,(R Z7783 u99 99),Z180⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5010 u62 62) u126 126),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨Z1712,Z5711,Z1712,Z1712⟩,⟨(R u49 Z2523 49),(R Z6848 u99 99),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u103 Z342 103),Z3726,(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1172,Z5143,Z1172,Z1172⟩,⟨Z1940,Z6008,Z1940,Z1940⟩,⟨(R Z2755 u62 62),Z7110,(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨Z492,Z4756,Z492,Z492⟩,⟨Z1327,(R (R Z5316 u20 20) u84 84),Z1327,Z1327⟩,⟨Z2076,Z6370,Z2076,Z2076⟩,⟨Z2881,Z7386,Z2881,Z2881⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3274,(R Z7657 u99 99),(R u1 Z39 1)⟩,⟨(R u109 (R u93 Z660 93) 109),Z4890,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1498 93),Z5536,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2356 109),Z6719,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z247,Z3501,Z7846,Z247⟩,⟨Z979,Z5063,Z979,Z979⟩,⟨(R (R Z1786 u33 33) u39 39),(R (R Z5745 u62 62) u126 126),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2555 113),Z6877,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z363,Z3800,Z363,Z363⟩,⟨Z1195,(R (R Z5181 u62 62) u126 126),Z1195,Z1195⟩,⟨Z1976,Z6088,Z1976,Z1976⟩,⟨(R Z2810 u39 39),Z7207,(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z511,Z4778,Z511,Z511⟩,⟨Z1357,(R (R Z5342 u20 20) u84 84),Z1357,Z1357⟩,⟨Z2170,Z6440,Z2170,Z2170⟩,⟨(R u113 Z2934 113),Z7504,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3320,Z7694,(R u65 Z71 65)⟩,⟨Z767,Z4926,Z767,Z767⟩,⟨Z1553,Z5603,Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),Z6794,(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z286,Z3582,Z286,Z286⟩,⟨Z1095,(R (R Z5083 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u44 Z1829 44),(R (R Z5784 u62 62) u126 126),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2602 113),Z6955,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z389,Z3847,Z389,Z389⟩,⟨Z1221,(R (R Z5220 u62 62) u126 126),Z1221,Z1221⟩,⟨Z2044,Z6180,Z2044,Z2044⟩,⟨Z2841,(R Z7263 u99 99),Z2841,Z2841⟩⟩,⟨⟨Z546,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z546,Z546⟩,⟨Z1393,(R (R Z5377 u20 20) u84 84),Z1393,Z1393⟩,⟨Z2209,Z6512,Z2209,Z2209⟩,⟨Z3018,(R Z7522 u99 99),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3372,(R Z7736 u99 99),(R u65 Z125 65)⟩,⟨(R u16 Z788 16),(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u93 Z1594 93),(R (R Z5648 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2486 u80 80) u108 108),Z6827,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z321,Z3639,Z321,Z321⟩,⟨Z1137,Z5106,Z1137,Z1137⟩,⟨(R Z1867 u99 99),(R (R Z5871 u62 62) u126 126),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u124 Z2662 124),Z7039,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z447 65),Z3885,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1250 u84 84),Z5271,(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2060 103),Z6256,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨Z2859,Z7321,Z2859,Z2859⟩⟩,⟨⟨Z565,Z4827,Z565,Z565⟩,⟨Z1414,Z5421,Z1414,Z1414⟩,⟨(R u44 Z2255 44),(R Z6580 u99 99),(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨(R u124 Z3083 124),Z7545,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3234,Z7640,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z593,Z4862,Z593,Z593⟩,⟨(R u29 Z1483 29),(R (R Z5492 u62 62) u126 126),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2323 109),Z6681,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z189,Z3465,(R Z7789 u99 99),Z189⟩,⟨Z927,Z5022,Z927,Z927⟩,⟨(R Z1735 u33 33),Z5719,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2527 49),(R Z6853 u99 99),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u103 Z346 103),Z3732,(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1180,Z5150,Z1180,Z1180⟩,⟨Z1954,Z6024,Z1954,Z1954⟩,⟨Z2772,Z7131,Z2772,Z2772⟩⟩,⟨⟨Z498,Z4761,Z498,Z498⟩,⟨Z1342,(R (R Z5321 u20 20) u84 84),Z1342,Z1342⟩,⟨(R u109 Z2115 109),Z6388,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2885,Z7489,Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u124 Z3296 124),Z7662,(R u1 Z43 1)⟩,⟨(R u16 Z682 16),(R (R Z4903 u62 62) u126 126),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u29 Z1502 29),Z5545,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2362 109),Z6726,(R u109 Z2362 109),(R u109 Z2362 109)⟩⟩,⟨⟨Z263,Z3527,Z263,Z263⟩,⟨(R (R Z985 u81 81) u84 84),Z5068,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z5756,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨Z2574,Z6903,Z2574,Z2574⟩⟩,⟨⟨(R u16 Z367 16),Z3816,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1199,Z5189,Z1199,Z1199⟩,⟨(R u103 Z2013 103),Z6114,(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2818,Z7213,Z2818,Z2818⟩⟩,⟨⟨Z531,Z4783,Z531,Z531⟩,⟨Z1368,(R (R Z5352 u20 20) u84 84),Z1368,Z1368⟩,⟨Z2180,Z6456,Z2180,Z2180⟩,⟨(R (R Z2967 u60 60) u62 62),Z7509,(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3325,(R Z7700 u99 99),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),Z4932,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z5610,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),Z6798,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨Z290,Z3591,Z290,Z290⟩,⟨Z1114,Z5089,Z1114,Z1114⟩,⟨(R u44 Z1833 44),Z5802,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u113 Z2614 113),Z6974,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z398,Z3855,Z398,Z398⟩,⟨Z1229,Z5247,Z1229,Z1229⟩,⟨Z2048,Z6196,Z2048,Z2048⟩,⟨Z2845,Z7307,Z2845,Z2845⟩⟩,⟨⟨Z551,Z4802,Z551,Z551⟩,⟨Z1400,(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),Z1400,Z1400⟩,⟨(R (R Z2237 u99 99) u108 108),Z6532,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u124 Z3028 124),Z7529,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩⟩,⟨⟨⟨Z141,Z3380,Z7742,Z141⟩,⟨(R u16 Z792 16),Z4961,(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u16 Z1623 16),(R (R Z5661 u62 62) u126 126),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u49 Z2495 49),Z6831,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z326 u39 39),Z3645,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1142,Z5117,Z1142,Z1142⟩,⟨(R u109 (R u103 Z1899 103) 109),Z5960,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨(R Z2677 u84 84),Z7083,(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z471,Z4734,Z471,Z471⟩,⟨(R u29 Z1255 29),Z5276,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2064 103),Z6284,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2868,(R Z7344 u99 99),Z2868,Z2868⟩⟩,⟨⟨(R u44 Z569 44),(R (R Z4836 u62 62) u126 126),(R u44 Z569 44),(R u44 Z569 44)⟩,⟨(R Z1434 u20 20),Z5433,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R (R u44 Z2266 44) u60 60),(R Z6596 u99 99),(R (R u44 Z2266 44) u60 60),(R (R u44 Z2266 44) u60 60)⟩,⟨(R u124 Z3091 124),Z7558,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3258,Z7646,(R u65 Z24 65)⟩,⟨(R Z612 u80 80),Z4867,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1488 93),Z5510,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2328 109),Z6688,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z193 u84 84),Z3488,(R Z7795 u99 99),(R Z193 u84 84)⟩,⟨(R (R Z932 u81 81) u84 84),Z5042,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1752,Z5733,Z1752,Z1752⟩,⟨(R u49 Z2531 49),Z6858,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u16 Z355 16),Z3763,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1184,(R (R Z5155 u62 62) u126 126),Z1184,Z1184⟩,⟨Z1966,Z6052,Z1966,Z1966⟩,⟨(R Z2782 u126 126),Z7165,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z502,(R (R Z4766 u62 62) u126 126),Z502,Z502⟩,⟨Z1347,(R (R Z5326 u20 20) u84 84),Z1347,Z1347⟩,⟨(R u109 Z2128 109),Z6404,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2890,Z7493,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R u124 Z3307 124),Z7666,(R u65 Z63 65)⟩,⟨(R Z718 u80 80),Z4910,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z5575 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2385 45),Z6752,(R u45 Z2385 45),(R u45 Z2385 45)⟩⟩,⟨⟨Z270,Z3540,Z270,Z270⟩,⟨(R u29 Z1044 29),(R (R Z5073 u20 20) u84 84),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1821,Z5769,Z1821,Z1821⟩,⟨(R u49 Z2578 49),Z6927,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u16 Z371 16),Z3824,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1204,(R (R Z5196 u20 20) u84 84),Z1204,Z1204⟩,⟨(R u103 (R Z2025 u99 99) 103),Z6128,(R u103 (R Z2025 u99 99) 103),(R u103 (R Z2025 u99 99) 103)⟩,⟨(R u103 Z2823 103),Z7238,(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨Z536,(R (R Z4787 u20 20) u84 84),Z536,Z536⟩,⟨Z1383,(R (R Z5363 u20 20) u84 84),Z1383,Z1383⟩,⟨(R Z2185 u108 108),Z6476,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2975 124),(R Z7513 u99 99),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3335,Z7707,(R u1 Z100 1)⟩,⟨(R u16 Z780 16),(R (R Z4940 u20 20) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1580 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u44 (R u16 Z2454 16) 44),Z6818,(R u44 (R u16 Z2454 16) 44),(R u44 (R u16 Z2454 16) 44)⟩⟩,⟨⟨Z294,Z3613,Z294,Z294⟩,⟨Z1127,Z5093,Z1127,Z1127⟩,⟨Z1837,(R (R Z5816 u62 62) u126 126),Z1837,Z1837⟩,⟨(R Z2649 u60 60),Z6987,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z404 u80 80),Z3866,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1236,Z5258,Z1236,Z1236⟩,⟨(R Z2052 u39 39),Z6216,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2851,(R Z7311 u99 99),Z2851,Z2851⟩⟩,⟨⟨Z557,Z4809,Z557,Z557⟩,⟨Z1406,(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),Z1406,Z1406⟩,⟨(R Z2241 u99 99),Z6552,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u124 Z3032 124),(R Z7534 u99 99),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3390,Z7760,(R Z164 u20 20)⟩,⟨(R u16 Z796 16),Z4981,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1641,(R (R Z5678 u62 62) u126 126),Z1641,Z1641⟩,⟨(R u113 Z2506 113),Z6838,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z331,Z3672,Z331,Z331⟩,⟨Z1146,Z5128,Z1146,Z1146⟩,⟨(R u109 (R u103 Z1912 103) 109),Z5980,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R u113 Z2713 113),Z7087,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z481,Z4744,Z481,Z481⟩,⟨(R u93 Z1292 93),Z5298,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2068,Z6354,Z2068,Z2068⟩,⟨Z2873,Z7352,Z2873,Z2873⟩⟩,⟨⟨Z573,Z4843,Z573,Z573⟩,⟨Z1440,(R (R Z5441 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u45 Z2303 45),Z6616,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u124 Z3100 124),(R Z7579 u99 99),(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3263,(R Z7652 u99 99),Z35⟩,⟨(R (R Z617 u80 80) u108 108),(R (R Z4874 u62 62) u126 126),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1493 93),(R (R Z5530 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2333 45),Z6704,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R u65 Z226 65),Z3495,Z7811,(R u65 Z226 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5057 u20 20) u84 84),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨(R Z1760 u97 97),Z5738,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u113 Z2551 113),Z6872,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z359,Z3794,Z359,Z359⟩,⟨Z1191,Z5172,Z1191,Z1191⟩,⟨Z1972,(R Z6068 u99 99),Z1972,Z1972⟩,⟨(R Z2786 u126 126),Z7203,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨Z507,Z4772,Z507,Z507⟩,⟨Z1353,(R (R Z5335 u20 20) u84 84),Z1353,Z1353⟩,⟨(R u44 Z2150 44),Z6420,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u49 Z2895 49),Z7500,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3314 u126 126),(R Z7688 u99 99),(R u65 Z67 65)⟩,⟨Z722,Z4916,Z722,Z722⟩,⟨(R u93 Z1531 93),Z5592,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2409 109),Z6763,(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z281,Z3550,Z281,Z281⟩,⟨(R u93 Z1077 93),(R (R Z5078 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1825,Z5775,Z1825,Z1825⟩,⟨(R u49 Z2588 49),Z6949,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z382,Z3829,Z382,Z382⟩,⟨Z1211,(R (R Z5204 u20 20) u84 84),Z1211,Z1211⟩,⟨(R u103 (R Z2029 u99 99) 103),Z6156,(R u103 (R Z2029 u99 99) 103),(R u103 (R Z2029 u99 99) 103)⟩,⟨(R u103 Z2832 103),Z7247,(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨Z542,(R (R Z4792 u20 20) u84 84),Z542,Z542⟩,⟨Z1389,(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),Z1389,Z1389⟩,⟨(R u44 Z2196 44),Z6492,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u124 Z2988 124),Z7518,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3353,Z7729,(R u1 Z104 1)⟩,⟨(R u16 Z784 16),(R (R Z4945 u20 20) u84 84),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u93 Z1590 93),Z5639,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2482 u108 108),Z6823,(R Z2482 u108 108),(R Z2482 u108 108)⟩⟩,⟨⟨Z298,Z3632,Z298,Z298⟩,⟨Z1133,Z5098,Z1133,Z1133⟩,⟨Z1860,(R (R Z5858 u62 62) u126 126),Z1860,Z1860⟩,⟨(R (R Z2653 u20 20) u60 60),Z6996,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z434 65),Z3881,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1243,Z5264,Z1243,Z1243⟩,⟨Z2056,Z6240,Z2056,Z2056⟩,⟨Z2855,Z7316,Z2855,Z2855⟩⟩,⟨⟨Z561,Z4817,Z561,Z561⟩,⟨Z1410,(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),Z1410,Z1410⟩,⟨(R u44 Z2247 44),Z6566,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3051,Z7541,Z3051,Z3051⟩⟩⟩,⟨⟨⟨Z172,Z3418,Z7767,Z172⟩,⟨(R u16 Z802 16),Z5002,(R u16 Z802 16),(R u16 Z802 16)⟩,⟨(R Z1655 u80 80),(R (R Z5696 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2512 113),Z6843,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u103 Z335 103),Z3691,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1155,Z5137,Z1155,Z1155⟩,⟨Z1928,(R Z5994 u99 99),Z1928,Z1928⟩,⟨Z2734,Z7092,Z2734,Z2734⟩⟩,⟨⟨Z486,Z4751,Z486,Z486⟩,⟨Z1315,(R (R Z5312 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2072,(R Z6365 u99 99),Z2072,Z2072⟩,⟨Z2877,(R Z7364 u99 99),Z2877,Z2877⟩⟩,⟨⟨(R u44 (R u16 Z578 16) 44),Z4850,(R u44 (R u16 Z578 16) 44),(R u44 (R u16 Z578 16) 44)⟩,⟨(R u124 Z1446 124),Z5458,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2314 109),Z6628,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R Z3104 u108 108) 124),(R Z7599 u99 99),(R u124 (R Z3104 u108 108) 124),(R u124 (R Z3104 u108 108) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 (R u93 Z3151 93) 109),Z7633,(R u1 Z8 1)⟩,⟨(R u44 (R u16 Z583 16) 44),Z4858,(R u44 (R u16 Z583 16) 44),(R u44 (R u16 Z583 16) 44)⟩,⟨(R u124 Z1458 124),(R (R Z5471 u62 62) u126 126),(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u109 Z2320 109),Z6672,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z182,Z3452,(R Z7785 u99 99),Z182⟩,⟨(R (R Z906 u17 17) u20 20),Z5014,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1723,Z5712,Z1723,Z1723⟩,⟨(R u49 Z2524 49),(R Z6850 u99 99),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z343,Z3727,Z343,Z343⟩,⟨Z1175,Z5144,Z1175,Z1175⟩,⟨Z1943,Z6012,Z1943,Z1943⟩,⟨Z2757,Z7113,Z2757,Z2757⟩⟩,⟨⟨Z495,Z4757,Z495,Z495⟩,⟨Z1335,(R (R Z5317 u20 20) u84 84),Z1335,Z1335⟩,⟨Z2082,Z6372,Z2082,Z2082⟩,⟨Z2882,Z7387,Z2882,Z2882⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3284,(R Z7658 u99 99),(R u1 Z40 1)⟩,⟨(R u109 (R u93 Z663 93) 109),(R (R Z4892 u62 62) u126 126),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1499 93),Z5538,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2357 109),Z6720,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z257,Z3503,Z7847,Z257⟩,⟨Z980,Z5064,Z980,Z980⟩,⟨(R (R Z1787 u33 33) u39 39),(R (R Z5748 u62 62) u126 126),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2556 113),Z6880,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u16 Z364 16),Z3811,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1196,Z5182,Z1196,Z1196⟩,⟨(R u103 Z2006 103),Z6096,(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨Z2815,Z7209,Z2815,Z2815⟩⟩,⟨⟨Z512,Z4779,Z512,Z512⟩,⟨Z1358,(R (R Z5345 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2171,Z6444,Z2171,Z2171⟩,⟨(R u113 Z2939 113),Z7506,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩⟩,⟨⟨⟨Z87,Z3321,Z7696,Z87⟩,⟨(R Z771 u80 80),Z4927,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u29 Z1555 29),Z5604,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2420 109),Z6795,(R u109 Z2420 109),(R u109 Z2420 109)⟩⟩,⟨⟨Z287,Z3585,Z287,Z287⟩,⟨Z1107,(R (R Z5084 u20 20) u84 84),Z1107,Z1107⟩,⟨Z1830,Z5785,Z1830,Z1830⟩,⟨(R u113 Z2603 113),Z6971,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z391,Z3850,Z391,Z391⟩,⟨(R Z1224 u20 20),(R (R Z5233 u62 62) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2045,Z6184,Z2045,Z2045⟩,⟨Z2842,(R Z7264 u99 99),Z2842,Z2842⟩⟩,⟨⟨Z547,(R (R Z4798 u20 20) u84 84),Z547,Z547⟩,⟨Z1394,(R (R Z5378 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2231,Z6516,Z2231,Z2231⟩,⟨(R Z3020 u60 60),Z7523,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3373,(R Z7738 u99 99),(R u65 Z126 65)⟩,⟨(R u16 Z789 16),Z4956,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u93 Z1595 93),(R (R Z5652 u62 62) u126 126),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2487 u80 80) u108 108),Z6828,(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨(R Z322 u39 39),Z3641,(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1138,Z5108,Z1138,Z1138⟩,⟨(R (R Z1868 u99 99) u108 108),Z5938,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u124 Z2665 124),Z7054,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z455,Z3886,Z455,Z455⟩,⟨Z1251,Z5272,Z1251,Z1251⟩,⟨(R u103 Z2061 103),(R Z6260 u99 99),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2860,Z7330,Z2860,Z2860⟩⟩,⟨⟨(R u16 Z566 16),Z4831,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1416,Z5427,Z1416,Z1416⟩,⟨(R u44 Z2257 44),(R Z6584 u99 99),(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R u124 Z3085 124),Z7552,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3235,Z7642,(R u65 Z19 65)⟩,⟨Z594,Z4863,Z594,Z594⟩,⟨(R u93 Z1484 93),(R (R Z5497 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2324 109),Z6682,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z190 u84 84),Z3469,(R Z7790 u99 99),(R Z190 u84 84)⟩,⟨Z928,Z5024,Z928,Z928⟩,⟨(R Z1736 u33 33),(R (R Z5723 u62 62) u126 126),(R Z1736 u33 33),(R Z1736 u33 33)⟩,⟨(R u49 Z2528 49),(R Z6854 u99 99),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,⟨Z1181,Z5151,Z1181,Z1181⟩,⟨Z1961,Z6028,Z1961,Z1961⟩,⟨Z2773,(R Z7139 u99 99),Z2773,Z2773⟩⟩,⟨⟨Z499,Z4762,Z499,Z499⟩,⟨Z1343,(R (R Z5322 u20 20) u84 84),Z1343,Z1343⟩,⟨(R u109 Z2116 109),Z6392,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2886,Z7490,Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R u124 Z3297 124),Z7663,(R u1 Z44 1)⟩,⟨Z696,Z4904,Z696,Z696⟩,⟨(R u29 Z1503 29),(R (R Z5549 u62 62) u126 126),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2364 109),Z6730,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z267,Z3528,Z267,Z267⟩,⟨(R (R Z986 u81 81) u84 84),Z5069,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨Z1818,Z5757,Z1818,Z1818⟩,⟨Z2575,Z6912,Z2575,Z2575⟩⟩,⟨⟨(R u16 Z368 16),Z3817,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1200,(R (R Z5192 u62 62) u126 126),Z1200,Z1200⟩,⟨(R u103 Z2019 103),Z6116,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨(R u103 Z2819 103),Z7214,(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z533,(R (R Z4784 u20 20) u84 84),Z533,Z533⟩,⟨Z1369,(R (R Z5353 u20 20) u84 84),Z1369,Z1369⟩,⟨Z2182,(R Z6460 u99 99),Z2182,Z2182⟩,⟨(R (R Z2969 u60 60) u62 62),Z7510,(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3326,(R Z7702 u99 99),(R u1 Z91 1)⟩,⟨Z776,(R (R Z4935 u62 62) u126 126),Z776,Z776⟩,⟨(R u29 Z1567 29),Z5612,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2424 109),Z6801,(R u109 Z2424 109),(R u109 Z2424 109)⟩⟩,⟨⟨Z291,Z3594,Z291,Z291⟩,⟨Z1119,Z5090,Z1119,Z1119⟩,⟨Z1834,(R (R Z5805 u62 62) u126 126),Z1834,Z1834⟩,⟨(R u113 Z2616 113),Z6977,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z400 u80 80),Z3856,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1230,Z5252,Z1230,Z1230⟩,⟨Z2049,(R Z6200 u99 99),Z2049,Z2049⟩,⟨Z2846,Z7308,Z2846,Z2846⟩⟩,⟨⟨Z554,Z4803,Z554,Z554⟩,⟨Z1401,(R (R Z5397 u20 20) u84 84),Z1401,Z1401⟩,⟨(R Z2238 u108 108),(R Z6536 u99 99),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u124 Z3029 124),Z7530,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩⟩,⟨⟨⟨Z159,Z3382,Z7743,Z159⟩,⟨(R u16 Z793 16),Z4974,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨Z1624,Z5667,Z1624,Z1624⟩,⟨(R u49 Z2496 49),Z6833,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z328,Z3647,Z328,Z328⟩,⟨Z1143,Z5118,Z1143,Z1143⟩,⟨(R u109 Z1905 109),Z5964,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2681,Z7084,Z2681,Z2681⟩⟩,⟨⟨Z472,(R (R Z4735 u20 20) u84 84),Z472,Z472⟩,⟨(R u93 Z1281 93),Z5281,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u103 Z2065 103),Z6288,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2869,Z7345,Z2869,Z2869⟩⟩,⟨⟨(R u16 Z570 16),Z4838,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R (R Z1437 u20 20) u60 60),Z5436,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R (R u44 Z2267 44) u60 60),(R Z6600 u99 99),(R (R u44 Z2267 44) u60 60),(R (R u44 Z2267 44) u60 60)⟩,⟨(R u124 Z3093 124),Z7559,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3259,Z7647,(R u65 Z25 65)⟩,⟨(R (R Z613 u80 80) u108 108),Z4869,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),(R (R Z5519 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2329,Z6693,Z2329,Z2329⟩⟩,⟨⟨Z194,Z3489,(R Z7796 u99 99),Z194⟩,⟨(R (R Z933 u81 81) u84 84),(R (R Z5045 u62 62) u126 126),(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1753,Z5734,Z1753,Z1753⟩,⟨(R u49 Z2532 49),Z6862,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z356,Z3765,Z356,Z356⟩,⟨Z1186,Z5156,Z1186,Z1186⟩,⟨Z1967,Z6056,Z1967,Z1967⟩,⟨Z2783,Z7174,Z2783,Z2783⟩⟩,⟨⟨Z503,Z4767,Z503,Z503⟩,⟨Z1348,(R (R Z5328 u20 20) u84 84),Z1348,Z1348⟩,⟨(R Z2133 u97 97),Z6408,(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2891,Z7495,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R u124 Z3308 124),Z7680,(R u65 Z64 65)⟩,⟨(R Z719 u80 80),Z4911,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1527 93),(R (R Z5579 u62 62) u126 126),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),Z6753,(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z275,Z3545,Z275,Z275⟩,⟨(R u29 Z1057 29),(R (R Z5074 u20 20) u84 84),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1822,Z5770,Z1822,Z1822⟩,⟨(R u49 Z2579 49),Z6946,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z372,Z3825,Z372,Z372⟩,⟨Z1205,(R (R Z5197 u20 20) u84 84),Z1205,Z1205⟩,⟨(R u103 (R Z2026 u99 99) 103),Z6132,(R u103 (R Z2026 u99 99) 103),(R u103 (R Z2026 u99 99) 103)⟩,⟨(R u103 Z2827 103),(R Z7239 u99 99),(R u103 Z2827 103),(R u103 Z2827 103)⟩⟩,⟨⟨Z537,(R (R Z4788 u20 20) u84 84),Z537,Z537⟩,⟨Z1384,(R (R Z5366 u20 20) u84 84),Z1384,Z1384⟩,⟨(R Z2186 u108 108),Z6480,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2976 124),Z7514,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3339,Z7711,(R u1 Z101 1)⟩,⟨(R u16 Z781 16),(R (R Z4941 u20 20) u84 84),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1581 93),Z5632,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u16 Z2455 16),Z6819,(R u16 Z2455 16),(R u16 Z2455 16)⟩⟩,⟨⟨Z295,Z3617,Z295,Z295⟩,⟨Z1128,Z5095,Z1128,Z1128⟩,⟨(R u44 Z1838 44),(R (R Z5841 u62 62) u126 126),(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z2650 u20 20) u60 60),Z6991,(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z405 u80 80),Z3868,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1237,Z5259,Z1237,Z1237⟩,⟨(R Z2053 u39 39),Z6224,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2852,Z7312,Z2852,Z2852⟩⟩,⟨⟨Z558,(R (R Z4811 u62 62) u126 126),Z558,Z558⟩,⟨Z1407,(R (R Z5403 u20 20) u84 84),Z1407,Z1407⟩,⟨(R u44 Z2243 44),Z6556,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u124 Z3033 124),(R Z7537 u99 99),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3412,Z7761,(R Z165 u20 20)⟩,⟨(R u16 Z797 16),Z4984,(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1650,(R (R Z5691 u62 62) u126 126),Z1650,Z1650⟩,⟨(R u113 Z2507 113),(R Z6839 u99 99),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z332,Z3677,Z332,Z332⟩,⟨Z1147,Z5129,Z1147,Z1147⟩,⟨(R u109 Z1917 109),Z5984,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u113 Z2719 113),Z7089,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z482,Z4745,Z482,Z482⟩,⟨(R u93 Z1293 93),(R (R Z5301 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2069,Z6356,Z2069,Z2069⟩,⟨Z2874,(R Z7353 u99 99),Z2874,Z2874⟩⟩,⟨⟨(R u44 Z574 44),Z4845,(R u44 Z574 44),(R u44 Z574 44)⟩,⟨Z1442,Z5444,Z1442,Z1442⟩,⟨(R u45 Z2309 45),Z6620,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 (R Z3101 u108 108) 124),Z7587,(R u124 (R Z3101 u108 108) 124),(R u124 (R Z3101 u108 108) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3264,(R Z7654 u99 99),(R u1 Z36 1)⟩,⟨(R u45 (R u29 Z628 29) 45),Z4875,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1494 93),Z5532,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2334 45),Z6708,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z227 65),Z3496,Z7816,(R u65 Z227 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z5058,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R Z1761 u97 97),Z5739,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u113 Z2552 113),Z6873,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z360,Z3795,Z360,Z360⟩,⟨Z1192,(R (R Z5176 u62 62) u126 126),Z1192,Z1192⟩,⟨Z1973,Z6072,Z1973,Z1973⟩,⟨Z2787,Z7204,Z2787,Z2787⟩⟩,⟨⟨Z508,Z4773,Z508,Z508⟩,⟨Z1354,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z1354,Z1354⟩,⟨(R u44 Z2151 44),Z6428,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u113 Z2921 113),Z7501,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3317,Z7689,(R u65 Z68 65)⟩,⟨Z724,(R (R Z4919 u62 62) u126 126),Z724,Z724⟩,⟨(R u93 Z1532 93),Z5598,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),Z6768,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨Z282,Z3574,Z282,Z282⟩,⟨(R u93 Z1082 93),(R (R Z5079 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u44 Z1826 44),Z5779,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2589 49),(R Z6950 u99 99),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z383,Z3830,Z383,Z383⟩,⟨Z1215,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z1215,Z1215⟩,⟨Z2030,Z6164,Z2030,Z2030⟩,⟨(R u103 Z2833 103),(R Z7248 u99 99),(R u103 Z2833 103),(R u103 Z2833 103)⟩⟩,⟨⟨Z543,(R (R Z4793 u20 20) u84 84),Z543,Z543⟩,⟨Z1390,(R (R Z5373 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u44 Z2197 44),Z6496,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z2997 u126 126),Z7519,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3355,Z7731,(R u65 Z115 65)⟩,⟨(R u16 Z785 16),(R (R Z4946 u20 20) u84 84),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u93 Z1591 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2483 u80 80) u108 108),Z6824,(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩⟩,⟨⟨Z299,Z3633,Z299,Z299⟩,⟨Z1134,(R (R Z5100 u62 62) u126 126),Z1134,Z1134⟩,⟨Z1863,(R (R Z5862 u62 62) u126 126),Z1863,Z1863⟩,⟨(R (R Z2654 u20 20) u60 60),(R Z7003 u99 99),(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1247,(R (R Z5266 u62 62) u126 126),Z1247,Z1247⟩,⟨(R u103 Z2057 103),Z6244,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2856,Z7317,Z2856,Z2856⟩⟩,⟨⟨Z562,Z4819,Z562,Z562⟩,⟨Z1411,(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),Z1411,Z1411⟩,⟨(R u44 Z2249 44),Z6568,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u124 Z3079 124),Z7542,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩⟩,⟨⟨⟨Z174,Z3422,(R Z7770 u99 99),Z174⟩,⟨(R u16 Z803 16),Z5005,(R u16 Z803 16),(R u16 Z803 16)⟩,⟨(R Z1656 u80 80),(R (R Z5703 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u113 Z2515 113),Z6845,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u103 Z336 103),Z3694,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨Z1158,Z5138,Z1158,Z1158⟩,⟨Z1934,(R Z5996 u99 99),Z1934,Z1934⟩,⟨Z2744,Z7093,Z2744,Z2744⟩⟩,⟨⟨Z488,(R (R Z4752 u20 20) u84 84),Z488,Z488⟩,⟨Z1321,(R (R Z5313 u20 20) u84 84),Z1321,Z1321⟩,⟨Z2073,(R Z6366 u99 99),Z2073,Z2073⟩,⟨Z2878,(R Z7367 u99 99),Z2878,Z2878⟩⟩,⟨⟨Z579,Z4852,Z579,Z579⟩,⟨(R u124 Z1449 124),Z5460,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u109 Z2315 109),Z6656,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3105,(R Z7604 u99 99),Z3105,Z3105⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34213 ok34213)
