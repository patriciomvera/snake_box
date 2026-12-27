import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1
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
private def s36054 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 3547567) (lf 7231952430489609371686) (lf 548869)) (node (lf 810742502000967812) (lf 1144019866924638272) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 581699) (lf 9371765743541136310324) (lf 581699) (lf 581699)) (node (lf 106994141370981130044981282) (lf 8560117987306438590472) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7379382255801213173892) (lf 3219847) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 846771849111306380) (lf 6715425569931664982032) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8560262138234951729288) (lf 1107970729612066824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13429720636300764741676) (lf 81373390077966) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10035389090457605750796) (lf 878307490654584856) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916265447589) (lf 8264961083723387158552) (lf 103916265447589) (lf 103916265447589)) (node (lf 15101206673) (lf 15838961772) (lf 15101206673) (lf 15101206673)) (node (lf 17114783959) (lf 7674728321559367811092) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 810743601377476654) (lf 1253401) (lf 1253401)) (node (lf 1007679) (lf 7527055302971760164908) (lf 1007679) (lf 1007679)) (node (lf 15101272217) (lf 1107999867945271376) (lf 15101272217) (lf 15101272217)) (node (lf 3195149) (lf 130855037943876) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3539277) (lf 1062950674377408560) (lf 1597579)) (node (lf 2617548809) (lf 1008918473160097859) (lf 2617548809) (lf 2617548809)) (node (lf 1630279) (lf 7379562420672666271798) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1044909888931430408) (lf 1876069) (lf 1876069))) (node (node (lf 3020005381) (lf 711647910458277904) (lf 3020005381) (lf 3020005381)) (node (lf 91277957943850287122169870) (lf 8265006115321614434320) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 698140415144149006) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 747675606690611214) (lf 1957999) (lf 1957999))) (node (node (lf 14161207443) (lf 774706001822973982) (lf 14161207443) (lf 14161207443)) (node (lf 65424633159703) (lf 9371954879332323426328) (lf 65424633159703) (lf 65424633159703)) (node (lf 7852466245) (lf 90170356400164) (lf 7852466245) (lf 7852466245)) (node (lf 16443580633) (lf 114359276273686) (lf 16443580633) (lf 16443580633))) (node (node (lf 101715094462601) (lf 1144009973803499566) (lf 101715094462601) (lf 101715094462601)) (node (lf 4362575925) (lf 9371765739143089799212) (lf 4362575925) (lf 4362575925)) (node (lf 1663131) (lf 666607514862911496) (lf 1663131) (lf 1663131)) (node (lf 3473693) (lf 130856380121176) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074183301) (lf 3490135) (lf 7969876246530466807864) (lf 11074183301)) (node (lf 7046832137) (lf 7084234350616960499728) (lf 7046832137) (lf 7046832137)) (node (lf 57729796874311) (lf 7896107289032050409536) (lf 57729796874311) (lf 57729796874311)) (node (lf 15369543845) (lf 107761535320076) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 900799095143424016) (lf 1171471) (lf 1171471)) (node (lf 4362477615) (lf 7379409281792660979736) (lf 4362477615) (lf 4362477615)) (node (lf 5436432455) (lf 738671711003901972) (lf 5436432455) (lf 5436432455)) (node (lf 130857723298000) (lf 90169885884436) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 98966046916740) (lf 918841536971112478) (lf 98966046916740) (lf 98966046916740)) (node (lf 9076653869361651925142) (lf 8264925058224903012382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151174) (lf 114359611818032) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 15839494332) (lf 118758262374436) (lf 15839494332) (lf 15839494332))) (node (node (lf 19059081228) (lf 963869282075697204) (lf 19059081228) (lf 19059081228)) (node (lf 8523358271) (lf 6715425586424339398702) (lf 8523358271) (lf 8523358271)) (node (lf 15101321431) (lf 107761266884616) (lf 15101321431) (lf 15101321431)) (node (lf 3359023) (lf 7305658340891777351716) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13355835527) (lf 3309923) (lf 972885280242204740) (lf 13355835527)) (node (lf 59926672416811) (lf 6420241635954756255760) (lf 59926672416811) (lf 59926672416811)) (node (lf 119310502125765) (lf 9371909871923351961676) (lf 119310502125765) (lf 119310502125765)) (node (lf 1621353597059760200) (lf 936825693676109836) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 783713206245908618) (lf 711652308504789016) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 16308920467) (lf 7084333434206809341976) (lf 16308920467) (lf 16308920467)) (node (lf 6510223437) (lf 891797948437413910) (lf 6510223437) (lf 6510223437)) (node (lf 2007269) (lf 8560036929110215540756) (lf 2007269) (lf 2007269))) (node (node (lf 100615985504407) (lf 864785690750451747) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107974297) (lf 7896071241543333707806) (lf 101717107974297) (lf 101717107974297)) (node (lf 6510288983) (lf 972885282054144068) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 15570108464) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 8265006131814288850990) (lf 17114325151) (lf 17114325151)) (node (lf 123710025179345) (lf 7231871349203642138632) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 7969885242734605287460) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 7969876236634862157862) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 918844288233209928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 8265006135112823734324) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 8560172030501967134728) (lf 1876163) (lf 1876163))) (node (node (lf 900803498022609028) (lf 3408255) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 8707709974640019669132) (lf 7896017190651223769104) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 630859) (lf 10403020812) (lf 630859) (lf 630859)) (node (lf 15906726093) (lf 9529851918) (lf 15906726093) (lf 15906726093))) (node (node (lf 114908697059465) (lf 918823944382414872) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857885867424759972) (lf 7896071238244798824472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 942163) (lf 1048699) (lf 942163) (lf 942163)) (node (lf 16577650871) (lf 8560181044298291658772) (lf 16577650871) (lf 16577650871))) (node (node (lf 31337759301641) (lf 878301994572759086) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564861) (lf 6715425585324827770924) (lf 1564861) (lf 1564861)) (node (lf 680011) (lf 1099009161364930670) (lf 680011) (lf 680011)) (node (lf 3522833) (lf 114362497499206) (lf 3522833) (lf 3522833)))) (node (node (node (lf 872488965) (lf 3457359) (lf 1044942872669356080) (lf 872488965)) (node (lf 7046832167) (lf 1144026468625399884) (lf 7046832167) (lf 7046832167)) (node (lf 118210990497927) (lf 9371810780636921724982) (lf 118210990497927) (lf 118210990497927)) (node (lf 7852564549) (lf 81373255860236) (lf 7852564549) (lf 7852564549))) (node (node (lf 95117487743115) (lf 878296495001272336) (lf 95117487743115) (lf 95117487743115)) (node (lf 105015105872015) (lf 9371846788543219826704) (lf 105015105872015) (lf 105015105872015)) (node (lf 12249124496039062568972) (lf 85221681004558) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 17114718443) (lf 1062927584633159694) (lf 17114718443) (lf 17114718443))) (node (node (lf 172051) (lf 810737553727979550) (lf 172051) (lf 172051)) (node (lf 93696104730988573316399126) (lf 7084324430306089467934) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1531287650886631492) (lf 882796796832153638) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 135256306680024) (lf 135249997512726) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119309428007049) (lf 878301994975412276) (lf 119309428007049) (lf 119309428007049)) (node (lf 499765) (lf 8265006130714777223212) (lf 499765) (lf 499765)) (node (lf 1810637) (lf 7674512142180183867400) (lf 1810637) (lf 1810637)) (node (lf 3408159) (lf 134155988795496) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1105927) (lf 3473755) (lf 7969930289725995352120) (lf 1105927)) (node (lf 3154485291) (lf 8264825971336519286800) (lf 3154485291) (lf 3154485291)) (node (lf 57729259986953) (lf 8265060184905422045248) (lf 57729259986953) (lf 57729259986953)) (node (lf 7986864231) (lf 129751768203276) (lf 7986864231) (lf 7986864231))) (node (node (lf 3154239495) (lf 918823943845543952) (lf 3154239495) (lf 3154239495)) (node (lf 3288702993) (lf 9371657641756916432920) (lf 3288702993) (lf 3288702993)) (node (lf 5436399631) (lf 891797948303196180) (lf 5436399631) (lf 5436399631)) (node (lf 7986913395) (lf 107762072190996) (lf 7986913395) (lf 7986913395))) (node (node (lf 30238650343447) (lf 1008893184392585246) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 7379508364282998194206) (lf 1515577) (lf 1515577)) (node (lf 103367511432038389123694614) (lf 134150821412912) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 115457138711704186634747998) (lf 11006902308) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 1302559) (lf 1144013272338382900) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 7896017207143898185774) (lf 4228243487) (lf 4228243487)) (node (lf 14967038111) (lf 127552476479496) (lf 14967038111) (lf 14967038111)) (node (lf 3506479) (lf 747687706687225892) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1122313) (lf 3309933) (lf 936857582734803014) (lf 1122313)) (node (lf 59926672416781) (lf 7379472327789397770256) (lf 59926672416781) (lf 59926672416781)) (node (lf 128107668906183) (lf 130852286586990) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908965) (lf 7674674273965792755724) (lf 1908965) (lf 1908965))) (node (node (lf 9346855575561) (lf 878296495538143256) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 8264925054926368129048) (lf 31339638579221) (lf 31339638579221)) (node (lf 6510223377) (lf 11007123492) (lf 6510223377) (lf 6510223377)) (node (lf 2023543) (lf 972858889278455828) (lf 2023543) (lf 2023543))) (node (node (lf 118209782161559) (lf 900814488306475052) (lf 118209782161559) (lf 118209782161559)) (node (lf 12416639129) (lf 7896107270340352737310) (lf 12416639129) (lf 12416639129)) (node (lf 53332287348761) (lf 107760730464324) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293443) (lf 1048624) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 900825489529700416) (lf 1368227) (lf 1368227)) (node (lf 11806492703664705601592) (lf 8265042160611307880494) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 123709958095056) (lf 747672313524437000) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391803) (lf 8560262117887677497380) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 7969930279830390702118) (lf 1335429)) (node (lf 127005875364007) (lf 1008916278633300040) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167980613) (lf 8265042163909842763828) (lf 5167980613) (lf 5167980613)) (node (lf 1892547) (lf 8560181037701221892104) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3539327) (lf 9597722763) (lf 9597722763)) (node (lf 61026184060971) (lf 7379517363785671557136) (lf 61026184060971) (lf 61026184060971)) (node (lf 1053954476615417994) (lf 85221546786828) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 15906676941) (lf 114358739402766) (lf 15906676941) (lf 15906676941))) (node (node (lf 936828446616682632) (lf 963853888912908312) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857885867424645268) (lf 7896107267041817853976) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309182611) (lf 828752501791981604) (lf 16309182611) (lf 16309182611)) (node (lf 135805189939383) (lf 8781623037976501747732) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48929945329673) (lf 900815587818102830) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 7896017206044386557996) (lf 1564851) (lf 1564851)) (node (lf 1810643) (lf 630578717843881992) (lf 1810643) (lf 1810643)) (node (lf 3293463) (lf 134153707094086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 108860241657904) (lf 4630618117)) (node (lf 3825606693) (lf 1144031961552699459) (lf 3825606693) (lf 3825606693)) (node (lf 8486466154191170060422) (lf 9371846809433940754486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443580645) (lf 7674512144379207122956) (lf 16443580645) (lf 16443580645))) (node (node (lf 112711552868493) (lf 810737552788455440) (lf 112711552868493) (lf 112711552868493)) (node (lf 1071961176664260774) (lf 8265105194513416765456) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 130306960629957) (lf 936833944174329870) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718383) (lf 675621311187435540) (lf 17114718383) (lf 17114718383))) (node (node (lf 3556941829) (lf 819741998096760862) (lf 3556941829) (lf 3556941829)) (node (lf 105015777091751) (lf 8264916051025648255006) (lf 105015777091751) (lf 105015777091751)) (node (lf 1531287650886516756) (lf 972868789379727398) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 134155989614776) (lf 972859988790083606) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 7969822186296669536392) (lf 878307492533633076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581245) (lf 8265042159511796252716) (lf 1581245) (lf 1581245)) (node (lf 8523620447) (lf 82472499068936) (lf 8523620447) (lf 8523620447)) (node (lf 3522847) (lf 15838740588) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1543626759) (lf 3375457) (lf 7969885260326791331908) (lf 1543626759)) (node (lf 11611234443) (lf 6641539514444890226704) (lf 11611234443) (lf 11611234443)) (node (lf 57730333745221) (lf 9371954901322555981888) (lf 57730333745221) (lf 57730333745221)) (node (lf 15638257863) (lf 738667307924226060) (lf 15638257863) (lf 15638257863))) (node (node (lf 87420906365063) (lf 963849490866397200) (lf 87420906365063) (lf 87420906365063)) (node (lf 1466419) (lf 7084324427007554584600) (lf 1466419) (lf 1466419)) (node (lf 7449665551) (lf 1044916485665652756) (lf 7449665551) (lf 7449665551)) (node (lf 1108019665060905138) (lf 127553281785876) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 30238650327059) (lf 1144021518340046878) (lf 30238650327059) (lf 30238650327059)) (node (lf 4362543159) (lf 9371756724247253647390) (lf 4362543159) (lf 4362543159)) (node (lf 135804116066455) (lf 891813891691561016) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204243271902) (lf 127554489745446) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1288081174635470862) (lf 864791188510081078) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 12953575599) (lf 7379517380278345973806) (lf 12953575599) (lf 12953575599)) (node (lf 70925010329689) (lf 6125057697579801018376) (lf 70925010329689) (lf 70925010329689)) (node (lf 3195187) (lf 1044925280483147812) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4899086345) (lf 3195253) (lf 972891877311971408) (lf 4899086345)) (node (lf 90673421238059478307651596) (lf 9371720687753653223440) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 114912455598217) (lf 747682759421771784) (lf 114912455598217) (lf 114912455598217)) (node (lf 7449976939) (lf 7969876222341210996748) (lf 7449976939) (lf 7449976939))) (node (node (lf 44531361898505) (lf 810737553325326360) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 7379508360984463310872) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 12349300792) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798732086116386390070) (lf 81372450783252) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 118208171532423) (lf 963864884029186092) (lf 118208171532423) (lf 118208171532423)) (node (lf 12953526425) (lf 8265060166213724373022) (lf 12953526425) (lf 12953526425)) (node (lf 5973286937) (lf 1044943975603830854) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 118759604551736) (lf 3547567) (lf 3547567))) (node (node (lf 3557138469) (lf 918839888039215168) (lf 3557138469) (lf 3557138469)) (node (lf 106115624304824) (lf 9371864819434403758126) (lf 106115624304824) (lf 106115624304824)) (node (lf 876645) (lf 936823494652854280) (lf 876645) (lf 876645)) (node (lf 3522875) (lf 972867688056160292) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335431) (lf 3375437) (lf 882806686598234160) (lf 1335431)) (node (lf 1035927981061849222) (lf 963882476215304227) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 918844288368394372) (lf 9371864822732938641460) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1925283) (lf 936823497874341896) (lf 1925283) (lf 1925283))) (node (node (lf 5167489035) (lf 734170311808974864) (lf 5167489035) (lf 5167489035)) (node (lf 61026049777679) (lf 9371765723749927010320) (lf 61026049777679) (lf 61026049777679)) (node (lf 42336231399437) (lf 936833944040112140) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906480301) (lf 135249460641806) (lf 15906480301) (lf 15906480301))) (node (node (lf 1543675923) (lf 1008913529116033048) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 8265060162915189489688) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973368853) (lf 972867689868099620) (lf 5973368853) (lf 5973368853)) (node (lf 16577896633) (lf 91269531746326) (lf 16577896633) (lf 16577896633))) (node (node (lf 10330573028832560988180) (lf 963865983540813870) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466523) (lf 7379517379178834346028) (lf 1466523) (lf 1466523)) (node (lf 1827019) (lf 639585917098639368) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 130855843250256) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 118755846455344) (lf 13221568645)) (node (lf 7046897701) (lf 5829855753602429288464) (lf 7046897701) (lf 7046897701)) (node (lf 48933166964805) (lf 8265105215404137693238) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906676933) (lf 90169349013516) (lf 15906676933) (lf 15906676933))) (node (node (lf 7527046280383705464964) (lf 819734301515366416) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 6420178589958019465240) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8707800064226900869260) (lf 1107970730014720014) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040927441) (lf 8707538824106122330132) (lf 16040927441) (lf 16040927441))) (node (node (lf 810731505810817156) (lf 900806791725080606) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135801968418967) (lf 7084333437505344225310) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 91269868027942) (lf 48934106488855) (lf 48934106488855)) (node (lf 16443613373) (lf 101166076067876) (lf 16443613373) (lf 16443613373))) (node (node (lf 1269907) (lf 918833290969448500) (lf 1269907) (lf 1269907)) (node (lf 1564735) (lf 9371864818334892130348) (lf 1564735) (lf 1564735)) (node (lf 6376054815) (lf 90169080578056) (lf 6376054815) (lf 6376054815)) (node (lf 3391789) (lf 16375611508) (lf 3391789) (lf 3391789)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 8560226106682844512324) (lf 11208302727)) (node (lf 8633859947400709554314) (lf 7526983229984559317008) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933703852041) (lf 8265105225299742343240) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911015) (lf 747674507178983436) (lf 16040911015) (lf 16040911015))) (node (node (lf 96217938911367) (lf 1144003925214478352) (lf 96217938911367) (lf 96217938911367)) (node (lf 12148170899) (lf 8264916047727113371672) (lf 12148170899) (lf 12148170899)) (node (lf 12322920488879407022094) (lf 738675561106538518) (lf 12322920488879407022094) (lf 12322920488879407022094)) (node (lf 1675403390463279156) (lf 6789140490831622602772) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 84023517546404981246148614) (lf 810742501865848876) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 35737953542169) (lf 7896026205547059920926) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076770979996205891734) (lf 1107986673805738040) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148553160883421374) (lf 13153894448) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 999903581552459926) (lf 918834390481076278) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819292319) (lf 9371765740242601426990) (lf 12819292319) (lf 12819292319)) (node (lf 1585320401457315920) (lf 8560027915313891016712) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3473717) (lf 8560118002699601379364) (lf 3473717) (lf 3473717)))) (node (node (node (lf 84122371432581) (lf 3309943) (lf 84122371432581) (lf 84122371432581)) (node (lf 130303739125925) (lf 7527055287578597376016) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 936833943771676680) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040943787) (lf 9076734909961325903884) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398541) (lf 878301993096364056) (lf 44533509398541) (lf 44533509398541)) (node (lf 93091568025196665124454420) (lf 9371756720948718764056) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 123709085556881) (lf 13959913552) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783987) (lf 7969822183543728963604) (lf 17114783987) (lf 17114783987))) (node (node (lf 7896026205551489900690) (lf 1008913530458210348) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 499755) (lf 9371954882630858309662) (lf 499755) (lf 499755)) (node (lf 14564384969) (lf 1107994370387132486) (lf 14564384969) (lf 14564384969)) (node (lf 3227913) (lf 108864805060676) (lf 3227913) (lf 3227913))) (node (node (lf 99517413499013) (lf 1008911880586788928) (lf 99517413499013) (lf 99517413499013)) (node (lf 12953567416) (lf 7084369478396991160372) (lf 12953567416) (lf 12953567416)) (node (lf 942183) (lf 7231952413996934955016) (lf 942183) (lf 942183)) (node (lf 3440961) (lf 936839987327270950) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 548871) (lf 3178821) (lf 7674674288259443916838) (lf 548871)) (node (lf 1026919682631049378) (lf 1144021520621748288) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 614467) (lf 7379562419573154644020) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 7305793433487435923464) (lf 1892581) (lf 1892581))) (node (node (lf 900799099506311300) (lf 3416479) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1062952877763674276) (lf 7084360451406527102992) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 8560262142083443769480) (lf 85221279006728) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1639370194860736556) (lf 82472901722126) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 10035389090457605750792) (lf 900809545872900120) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 101716973625493) (lf 9371765728147973521432) (lf 101716973625493) (lf 101716973625493)) (node (lf 1008921229187940496) (lf 15973179502) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17114783927) (lf 7969876226739257507860) (lf 17114783927) (lf 17114783927))) (node (node (lf 13745439023113) (lf 810743594935025710) (lf 13745439023113) (lf 13745439023113)) (node (lf 417835) (lf 7895990184446622285868) (lf 417835) (lf 417835)) (node (lf 14564270233) (lf 1044953871208480856) (lf 14564270233) (lf 14564270233)) (node (lf 3244301) (lf 134153572876356) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3359055) (lf 891820483057057840) (lf 1335443)) (node (lf 7046750245) (lf 1008918479804039244) (lf 7046750245) (lf 7046750245)) (node (lf 5839069255) (lf 7527136373262611120182) (lf 5839069255) (lf 5839069255)) (node (lf 7047258181) (lf 5460875833932270125068) (lf 7047258181) (lf 7047258181))) (node (node (lf 5167489029) (lf 878288798419763216) (lf 5167489029) (lf 5167489029)) (node (lf 91277957943850287122137102) (lf 9371810759746200797200) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12249124497688531386436) (lf 10403037198) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7449960495) (lf 882783596853985294) (lf 7449960495) (lf 7449960495))) (node (node (lf 7748434236364146507923) (lf 783715955963707422) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 6420241643651337650206) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 5973254165) (lf 90168544419876) (lf 5973254165) (lf 5973254165)) (node (lf 16443580601) (lf 118757322850326) (lf 16443580601) (lf 16443580601))) (node (node (lf 119307280507017) (lf 1144009971319988270) (lf 119307280507017) (lf 119307280507017)) (node (lf 4362575917) (lf 7379562415175108132908) (lf 4362575917) (lf 4362575917)) (node (lf 999920077649821850) (lf 6789068426640514777096) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 3490077) (lf 135254426697816) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221666949) (lf 3359067) (lf 9076680890955053170744) (lf 13221666949)) (node (lf 7046897673) (lf 7379382255796850196496) (lf 7046897673) (lf 7046897673)) (node (lf 44535120453641) (lf 8265042170506912530496) (lf 44535120453641) (lf 44535120453641)) (node (lf 9003074085041038983332) (lf 114358605185036) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 25840603766799) (lf 900809545336029200) (lf 25840603766799) (lf 25840603766799)) (node (lf 3288719377) (lf 7526983234382605828120) (lf 3288719377) (lf 3288719377)) (node (lf 7449747531) (lf 747682760227078164) (lf 7449747531) (lf 7449747531)) (node (lf 15973843152) (lf 91269397528596) (lf 15973843152) (lf 15973843152))) (node (node (lf 98966248267908) (lf 963859941058854942) (lf 98966248267908) (lf 98966248267908)) (node (lf 9076626847213796245654) (lf 9371729702649489375262) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103366625961301253300994070) (lf 118757658394672) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 134156258083004) (lf 127554355527716) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 19059408916) (lf 963877534721294388) (lf 19059408916) (lf 19059408916)) (node (lf 4228309039) (lf 7084360467899201519662) (lf 4228309039) (lf 4228309039)) (node (lf 17114603743) (lf 108860778528776) (lf 17114603743) (lf 17114603743)) (node (lf 3408175) (lf 7969741127546529169444) (lf 3408175) (lf 3408175)))) (node (node (node (lf 11208417415) (lf 3309929) (lf 1044942874280263748) (lf 11208417415)) (node (lf 24741897609229) (lf 6641602564839673528336) (lf 24741897609229) (lf 24741897609229)) (node (lf 128106595147973) (lf 9371954907919625748556) (lf 128106595147973) (lf 128106595147973)) (node (lf 1908967) (lf 972854491231944716) (lf 1908967) (lf 1908967))) (node (node (lf 783713206245908614) (lf 878288798956634136) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8929043885775664726162) (lf 7379481339386699038744) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 936833944711200790) (lf 5436448785) (lf 5436448785)) (node (lf 2007221) (lf 9076545763175022510100) (lf 2007221) (lf 2007221))) (node (node (lf 118208171548823) (lf 864785697394393132) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639157) (lf 8265006123018195828766) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 972885279906660420) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 15838576688) (lf 3195139) (lf 3195139))) (node (node (lf 352291) (lf 1144014371850010678) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 9371810776238875213870) (lf 1581121) (lf 1581121)) (node (lf 123709890961617) (lf 7674593206973476683784) (lf 123709890961617) (lf 123709890961617)) (node (lf 3473719) (lf 8560181053094384680996) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 882796795020214310) (lf 1106053)) (node (lf 1368103) (lf 963880282359513160) (lf 1368103) (lf 1368103)) (node (lf 1663171) (lf 9371810779537410097204) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 882780302345797640) (lf 1876131) (lf 1876131))) (node (node (lf 1006739467) (lf 3441023) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 8264952072126085890064) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 614411) (lf 9396248588) (lf 614411) (lf 614411)) (node (lf 15906726061) (lf 101164599672846) (lf 15906726061) (lf 15906726061))) (node (node (lf 114908697043081) (lf 918817891968114712) (lf 114908697043081) (lf 114908697043081)) (node (lf 9002857885867424759956) (lf 8265006119719660945432) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 679955) (lf 747687708499165220) (lf 679955) (lf 679955)) (node (lf 140204310421687) (lf 8560226080294565445652) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 48929945346057) (lf 864786796906020910) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548467) (lf 7084360466799689891884) (lf 1548467) (lf 1548467)) (node (lf 1007699) (lf 5460866824533992112136) (lf 1007699) (lf 1007699)) (node (lf 3162391) (lf 118760544075846) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3539279) (lf 107760730013744) (lf 2483101701)) (node (lf 3825524745) (lf 1008923970718318659) (lf 3825524745) (lf 3825524745)) (node (lf 1035945575462789314) (lf 7527172402059630149686) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 7852564517) (lf 6051198665889813790732) (lf 7852564517) (lf 7852564517))) (node (node (lf 112709673787531) (lf 783715955024183312) (lf 112709673787531) (lf 112709673787531)) (node (lf 131404458746023) (lf 7896125277042280857616) (lf 131404458746023) (lf 131404458746023)) (node (lf 12249124497688531337228) (lf 828747553117241358) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16040943791) (lf 8781478919489890746382) (lf 16040943791) (lf 16040943791))) (node (node (lf 3556974613) (lf 810734798842003486) (lf 3556974613) (lf 3556974613)) (node (lf 101717107957927) (lf 7379472335485979164702) (lf 101717107957927) (lf 101717107957927)) (node (lf 1531272257321074708) (lf 891803996086911014) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 135256306679992) (lf 10067378198) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 828746454143238280) (lf 864790088797028387) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 499757) (lf 9371810775139363586092) (lf 499757) (lf 499757)) (node (lf 1826911) (lf 7969660047360073564168) (lf 1826911) (lf 1826911)) (node (lf 3440927) (lf 135255500439656) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1543577607) (lf 3490139) (lf 8560262128882793775160) (lf 1543577607)) (node (lf 3154468875) (lf 9371630615761105649680) (lf 3154468875) (lf 3154468875)) (node (lf 48933703852101) (lf 9371864829330008408128) (lf 48933703852101) (lf 48933703852101)) (node (lf 7986798663) (lf 130851279847436) (lf 7986798663) (lf 7986798663))) (node (node (lf 3154370575) (lf 918813493921603600) (lf 3154370575) (lf 3154370575)) (node (lf 35737416605713) (lf 6420241640352802766872) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449747471) (lf 891794098334777364) (lf 7449747471) (lf 7449747471)) (node (lf 16577896691) (lf 108861583835156) (lf 16577896691) (lf 16577896691))) (node (node (lf 47830836387863) (lf 1008913529518686238) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 7527082316872943042590) (lf 35737953558581) (lf 35737953558581)) (node (lf 119311441748119) (lf 135250333057072) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186634616894) (lf 11140464678) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1288063580368977934) (lf 1144013269854871604) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341871) (lf 8264952088618760306734) (lf 8523341871) (lf 8523341871)) (node (lf 17114587295) (lf 134149546344456) (lf 17114587295) (lf 17114587295)) (node (lf 3522863) (lf 828752495148138532) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1677795333) (lf 3162479) (lf 8560262136579375169606) (lf 1677795333)) (node (lf 59926403915789) (lf 7527046280379342618640) (lf 59926403915789) (lf 59926403915789)) (node (lf 119310502125705) (lf 698140414741495816) (lf 119310502125705) (lf 119310502125705)) (node (lf 15638241481) (lf 8560117989505461846028) (lf 15638241481) (lf 15638241481))) (node (node (lf 26939175854093) (lf 783709901133471768) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412517) (lf 9371729699350954491928) (lf 64324987412517) (lf 64324987412517)) (node (lf 53331750395977) (lf 11141341222) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826975162423) (lf 1044916484390125588) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 100615985488019) (lf 900827139401121836) (lf 100615985488019) (lf 100615985488019)) (node (lf 106115288703129) (lf 8265042151815214858270) (lf 106115288703129) (lf 106115288703129)) (node (lf 48934106505241) (lf 936857584546742342) (lf 48934106505241) (lf 48934106505241)) (node (lf 3449251) (lf 107764488110136) (lf 3449251) (lf 3449251))) (node (node (lf 1400995) (lf 900825483422752832) (lf 1400995) (lf 1400995)) (node (lf 11806492703664705601584) (lf 9371846805035894243374) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 123709958062288) (lf 828737101985349640) (lf 123709958062288) (lf 123709958062288)) (node (lf 3440955) (lf 8707836070477622345764) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1597573) (lf 3375433) (lf 8560262118987189125158) (lf 1597573)) (node (lf 819750800901554310) (lf 1008916280780783688) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6778626117) (lf 9371846808334429126708) (lf 6778626117) (lf 6778626117)) (node (lf 1892515) (lf 891787501600555016) (lf 1892515) (lf 1892515))) (node (node (lf 11476787339) (lf 3178881) (lf 11476787339) (lf 11476787339)) (node (lf 26941189316623) (lf 7527091316375616405520) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 76974068727820) (lf 1679437) (lf 1679437)) (node (lf 15906676909) (lf 118756785979406) (lf 15906676909) (lf 15906676909))) (node (node (lf 114358941237388) (lf 963877532842246168) (lf 114358941237388) (lf 114358941237388)) (node (lf 1499191) (lf 8265042148516679974936) (lf 1499191) (lf 1499191)) (node (lf 1089988771729391762) (lf 882795697320525860) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 9372058511608756486326) (lf 9076770943156391444500) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 48932092846101) (lf 900827139535339566) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 8264952087519248678956) (lf 1564843) (lf 1564843)) (node (lf 1810635) (lf 6789032397843495747592) (lf 1810635) (lf 1810635)) (node (lf 3326231) (lf 135253218738246) (lf 3326231) (lf 3326231)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 972891874627551280) (lf 9463472261)) (node (lf 3288637449) (lf 1144031966183538774) (lf 3288637449) (lf 3288637449)) (node (lf 1035945575395639430) (lf 7896125297933001785398) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15638241477) (lf 7969660049559096819724) (lf 15638241477) (lf 15638241477))) (node (node (lf 112711552835717) (lf 810727102260609040) (lf 112711552835717) (lf 112711552835717)) (node (lf 1071952929991475342) (lf 9371909838938003128336) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130306960629901) (lf 972862741193359374) (lf 130306960629901) (lf 130306960629901)) (node (lf 1144045712696983726) (lf 7231799298206673846292) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 434197) (lf 878301993499017246) (lf 434197) (lf 434197)) (node (lf 101717107859607) (lf 9371720695450234617886) (lf 101717107859607) (lf 101717107859607)) (node (lf 1761367) (lf 1044926383417786406) (lf 1761367) (lf 1761367)) (node (lf 1040507) (lf 7674674279463350894614) (lf 1040507) (lf 1040507))) (node (node (lf 972878684850667656) (lf 900818892459933748) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12685058221) (lf 9371846803936382615596) (lf 12685058221) (lf 12685058221)) (node (lf 6510338079) (lf 7231799291609604079624) (lf 6510338079) (lf 6510338079)) (node (lf 3309861) (lf 135255903092846) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3408225) (lf 8560181070686570725444) (lf 4764917767)) (node (lf 15772000427) (lf 6715326490739862650896) (lf 15772000427) (lf 15772000427)) (node (lf 48933166948361) (lf 7896125307828606435400) (lf 48933166948361) (lf 48933166948361)) (node (lf 15638257831) (lf 7231862344203410636812) (lf 15638257831) (lf 15638257831))) (node (node (lf 96216999387271) (lf 963877532305375248) (lf 96216999387271) (lf 96216999387271)) (node (lf 3691421747) (lf 7379472332187444281368) (lf 3691421747) (lf 3691421747)) (node (lf 12322920488879407054918) (lf 1071941933398343700) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 2007157) (lf 129752305074196) (lf 2007157) (lf 2007157))) (node (node (lf 30238650327047) (lf 783720904101576748) (lf 30238650327047) (lf 30238650327047)) (node (lf 35737953558553) (lf 7084369466302363254814) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002144061571270) (lf 936849887965347896) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 140204243271870) (lf 130853024677926) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10551960982613777367054) (lf 878307492667850806) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12953575583) (lf 7527091332868290822190) (lf 12953575583) (lf 12953575583)) (node (lf 70925010329681) (lf 738665108900970504) (lf 70925010329681) (lf 70925010329681)) (node (lf 3375413) (lf 1071946878650023972) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4899151881) (lf 3211639) (lf 4899151881) (lf 4899151881)) (node (lf 90673421238057828838834188) (lf 6641611572038928285712) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 128106595131529) (lf 85221278351368) (lf 128106595131529) (lf 128106595131529)) (node (lf 109412288176133265261412394) (lf 882782501369053196) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 44533509398543) (lf 810731500307120152) (lf 44533509398543) (lf 44533509398543)) (node (lf 93089501971846011145191444) (lf 7527082313574408159256) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 13154607172) (lf 14027432137) (lf 14027432137)) (node (lf 13798732086116386258998) (lf 7231952420594004721684) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 118209782210711) (lf 963877534184423468) (lf 118209782210711) (lf 118209782210711)) (node (lf 864792845495992472) (lf 9371864810638310735902) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 53332287234073) (lf 1044943973456347206) (lf 53332287234073) (lf 53332287234073)) (node (lf 3383707) (lf 127555697705016) (lf 3383707) (lf 3383707))) (node (node (lf 3557072901) (lf 918841539252813888) (lf 3557072901) (lf 3557072901)) (node (lf 106115624304824) (lf 8265105211006091182126) (lf 106115624304824) (lf 106115624304824)) (node (lf 942181) (lf 972852292208689160) (lf 942181) (lf 942181)) (node (lf 3350935) (lf 8781695104366632828964) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597575) (lf 3391821) (lf 936849882931986480) (lf 1597575)) (node (lf 8486322024707295297670) (lf 963882476215304259) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8412634141899923931268) (lf 8265105214304626065460) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1990851) (lf 8560262102494514708488) (lf 1990851) (lf 1990851))) (node (node (lf 3020038157) (lf 684626312694005776) (lf 3020038157) (lf 3020038157)) (node (lf 91276186993368266130636814) (lf 7379562399781945344016) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928820162629) (lf 1044920335097200652) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 9530507278) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422740499) (lf 1143997876692082712) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508503) (lf 9371864807339775852568) (lf 65424767508503) (lf 65424767508503)) (node (lf 7852417093) (lf 1044925283906158628) (lf 7852417093) (lf 7852417093)) (node (lf 16577798361) (lf 101165136543766) (lf 16577798361) (lf 16577798361))) (node (node (lf 10330573028832560988168) (lf 1008901984982138926) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1400987) (lf 7527091331768779194412) (lf 1400987) (lf 1400987)) (node (lf 1826971) (lf 81372987424776) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 135253889826896) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000375941) (lf 3408215) (lf 127551939608624) (lf 10000375941)) (node (lf 7046733833) (lf 6346364587667236257808) (lf 7046733833) (lf 7046733833)) (node (lf 57729259987013) (lf 9371909859828724056118) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906676901) (lf 91268860657676) (lf 15906676901) (lf 15906676901))) (node (node (lf 918828891648401546) (lf 864780748316999696) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719405) (lf 6641539518842936737816) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 10403086356) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906709713) (lf 8781325800401094754324) (lf 15906709713) (lf 15906709713))) (node (node (lf 83572884127876) (lf 900827138461597726) (lf 83572884127876) (lf 83572884127876)) (node (lf 135802505322647) (lf 7379481342685233922078) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426915254295) (lf 101165472088112) (lf 65426915254295) (lf 65426915254295)) (node (lf 16376496348) (lf 107763145932836) (lf 16376496348) (lf 16376496348))) (node (node (lf 1269899) (lf 918833285130903604) (lf 1269899) (lf 1269899)) (node (lf 4362592311) (lf 8265105209906579554348) (lf 4362592311) (lf 4362592311)) (node (lf 1040479) (lf 91268592222216) (lf 1040479) (lf 1040479)) (node (lf 3457325) (lf 16509829238) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 936856483223175236) (lf 13355786375)) (node (lf 1417261) (lf 7895918111459421437968) (lf 1417261) (lf 1417261)) (node (lf 57729796874249) (lf 9371909869724328706120) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781959) (lf 828739301008605196) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 1143993478645571600) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 16308936883) (lf 9371720692151699734552) (lf 16308936883) (lf 16308936883)) (node (lf 12322920488879004368910) (lf 747682760361295894) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 2007283) (lf 8781388850795878055956) (lf 2007283) (lf 2007283))) (node (node (lf 87421443301523) (lf 810742495423397932) (lf 87421443301523) (lf 87421443301523)) (node (lf 3825639449) (lf 8264961087021922041886) (lf 3825639449) (lf 3825639449)) (node (lf 9076798002144061472918) (lf 891820488761327684) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 70927023611969) (lf 13288128560) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 999903581552459918) (lf 918841538581725238) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325175) (lf 7379562416274619760686) (lf 17114325175) (lf 17114325175)) (node (lf 1585337444088922200) (lf 738665114269679624) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 3506485) (lf 7305793448880598712356) (lf 3506485) (lf 3506485)))) (node (node (node (lf 110511187370117) (lf 3342711) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 7895990169053459496976) (lf 103915460010125) (lf 103915460010125)) (node (lf 8560262142083443769540) (lf 972862740790706184) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1071986469458493610) (lf 936825696897597452) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 44533509398537) (lf 864774695634100248) (lf 44533509398537) (lf 44533509398537)) (node (lf 93091568025198314593222676) (lf 7084369463003828371480) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14027432081) (lf 14496784472) (lf 14027432081) (lf 14027432081)) (node (lf 16577880279) (lf 8560117993903508357140) (lf 16577880279) (lf 16577880279))) (node (node (lf 7896026202252887867526) (lf 1144008874291871788) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1007677) (lf 6641611587432091074604) (lf 1007677) (lf 1007677)) (node (lf 119311441666201) (lf 108860242092102) (lf 119311441666201) (lf 119311441666201)) (node (lf 3260681) (lf 114362363281476) (lf 3260681) (lf 3260681))) (node (node (lf 125906229502117) (lf 1008911876090257472) (lf 125906229502117) (lf 125906229502117)) (node (lf 12953551032) (lf 7527091336166825705524) (lf 12953551032) (lf 12953551032)) (node (lf 843843) (lf 7305739390291907379208) (lf 843843) (lf 843843)) (node (lf 3473729) (lf 972868784883105830) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 286739) (lf 3195205) (lf 8560118003799113007142) (lf 286739)) (node (lf 1026915284114751620) (lf 918844280247222307) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 680003) (lf 7527136372163099492404) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 7674728314962298044424) (lf 1925349) (lf 1925349))) (node (node (lf 900803497552822404) (lf 3359103) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1062944631225090188) (lf 7379508356586416799760) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8560262142083443753096) (lf 698136016963354636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1639370194458083372) (lf 90169483231246) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 10035389090457605734408) (lf 900803493190197272) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 134702591025317) (lf 7379562404179991855128) (lf 134702591025317) (lf 134702591025317)) (node (lf 1728595) (lf 16510050422) (lf 1728595) (lf 1728595)) (node (lf 16577781975) (lf 8560172037099036901396) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759301653) (lf 819750800632234030) (lf 31337759301653) (lf 31337759301653)) (node (lf 1007667) (lf 8264925065921484406828) (lf 1007667) (lf 1007667)) (node (lf 1008925627905540248) (lf 118755846742104) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3408145) (lf 135253084520516) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1597587) (lf 3408207) (lf 936856480001851440) (lf 1597587)) (node (lf 3825606695) (lf 1144026466477916236) (lf 3825606695) (lf 3825606695)) (node (lf 98531217821732469624815622) (lf 7896071254737473241142) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693637) (lf 78074720927756) (lf 7315693637) (lf 7315693637))) (node (node (lf 5167751181) (lf 774708755769425936) (lf 5167751181) (lf 5167751181)) (node (lf 131403384971431) (lf 7527172381168909221904) (lf 131403384971431) (lf 131403384971431)) (node (lf 12248998395249496195084) (lf 738675560569667598) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 8523735087) (lf 936826793187737614) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 783713201077731358) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 6641602572536254922782) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 7852466197) (lf 91269867372582) (lf 7852466197) (lf 7852466197)) (node (lf 16443449529) (lf 130851950936086) (lf 16443449529) (lf 16443449529))) (node (node (lf 119309428007063) (lf 819754099167117364) (lf 119309428007063) (lf 119309428007063)) (node (lf 532541) (lf 7527136367765052981292) (lf 532541) (lf 532541)) (node (lf 15101305037) (lf 7231790284410349322248) (lf 15101305037) (lf 15101305037)) (node (lf 3522845) (lf 14496563288) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13221798021) (lf 3391835) (lf 882806690624864312) (lf 13221798021)) (node (lf 10920724719606016802824) (lf 7526956208386795044880) (lf 10920724719606016802824) (lf 10920724719606016802824)) (node (lf 57730333745223) (lf 9371846814931498893376) (lf 57730333745223) (lf 57730333745223)) (node (lf 7047274567) (lf 118756651761676) (lf 7047274567) (lf 7047274567))) (node (node (lf 2080514063) (lf 900799095143686160) (lf 2080514063) (lf 2080514063)) (node (lf 35737416622097) (lf 7895918115857467949080) (lf 35737416622097) (lf 35737416622097)) (node (lf 5436432399) (lf 85222083657748) (lf 5436432399) (lf 5436432399)) (node (lf 15973810384) (lf 9932505108) (lf 15973810384) (lf 15973810384))) (node (node (lf 1237015) (lf 963857187447791646) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 6715425577628246376478) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215151126) (lf 127553751547952) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2089087) (lf 129753378816036) (lf 2089087) (lf 2089087))) (node (node (lf 19059408908) (lf 1008905279020490804) (lf 19059408908) (lf 19059408908)) (node (lf 4228309023) (lf 7379508373079091216430) (lf 4228309023) (lf 4228309023)) (node (lf 15101321375) (lf 114358336749576) (lf 15101321375) (lf 15101321375)) (node (lf 3440943) (lf 8560036937906308562980) (lf 3440943) (lf 3440943)))) (node (node (node (lf 13355901063) (lf 3506539) (lf 7969930297422576746566) (lf 13355901063)) (node (lf 26941055082509) (lf 6715389541134645952528) (lf 26941055082509) (lf 26941055082509)) (node (lf 110514274869385) (lf 9371954913417183887446) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 1044912086343614476) (lf 15638257865) (lf 15638257865))) (node (node (lf 783713206178758790) (lf 774708756306296856) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1482805) (lf 7527055291976643887128) (lf 1482805) (lf 1482805)) (node (lf 6510223433) (lf 1044920335768289302) (lf 6510223433) (lf 6510223433)) (node (lf 16443547829) (lf 882786895388868628) (lf 16443547829) (lf 16443547829))) (node (node (lf 100615582834823) (lf 878307491996762156) (lf 100615582834823) (lf 100615582834823)) (node (lf 106115288719513) (lf 9371810767442782191646) (lf 106115288719513) (lf 106115288719513)) (node (lf 5973401625) (lf 1044942876092203076) (lf 5973401625) (lf 5973401625)) (node (lf 3219847) (lf 15972810800) (lf 3219847) (lf 3219847))) (node (node (lf 417827) (lf 1144014369366499382) (lf 417827) (lf 417827)) (node (lf 70922862534705) (lf 7527172397661583638574) (lf 70922862534705) (lf 70922862534705)) (node (lf 1013431976714764496) (lf 7969741112153366380552) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506487) (lf 9076689887159191650340) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 7674737338654227218470) (lf 1138821)) (node (lf 3691372583) (lf 963880277192015939) (lf 3691372583) (lf 3691372583)) (node (lf 1728707) (lf 7527172400960118521908) (lf 1728707) (lf 1728707)) (node (lf 1925351) (lf 7674737322161552801800) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3473791) (lf 2885787659) (lf 2885787659)) (node (lf 1433647) (lf 9371756716550672252944) (lf 1433647) (lf 1433647)) (node (lf 15772262603) (lf 738675560435449868) (lf 15772262603) (lf 15772262603)) (node (lf 15906726093) (lf 107761669537806) (lf 15906726093) (lf 15906726093))) (node (node (lf 79724123619464) (lf 918841536568459288) (lf 79724123619464) (lf 79724123619464)) (node (lf 9002839869819446395028) (lf 9371810764144247308312) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 16309215443) (lf 747687706351681572) (lf 16309215443) (lf 16309215443)) (node (lf 140204310323383) (lf 8560262109091584475156) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 48932092846103) (lf 864786790463569966) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548459) (lf 7379508371979579588652) (lf 1548459) (lf 1548459)) (node (lf 1558312547588390986) (lf 5534653800828964536328) (lf 1558312547588390986) (lf 1558312547588390986)) (node (lf 3211543) (lf 127556637229126) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3375445) (lf 972886377069330480) (lf 4630585349)) (node (lf 7046897703) (lf 1008923977362178134) (lf 7046897703) (lf 7046897703)) (node (lf 963880284776317062) (lf 7896107283534492270646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 6778560549) (lf 666609713886167052) (lf 6778560549) (lf 6778560549))) (node (node (lf 95117487743109) (lf 783705504496336912) (lf 95117487743109) (lf 95117487743109)) (node (lf 131403384938639) (lf 8265060158517142978576) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 882790748645785614) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718439) (lf 82473304375316) (lf 17114718439) (lf 17114718439))) (node (node (lf 204821) (lf 878300893987373086) (lf 204821) (lf 204821)) (node (lf 101717107957911) (lf 7527046288075924013086) (lf 101717107957911) (lf 101717107957911)) (node (lf 1531287650886631444) (lf 891803993939427366) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 135256306548920) (lf 7969732112650693017622) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 972861642219094152) (lf 864790095440904244) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559221) (lf 7527172396562072010796) (lf 12953559221) (lf 12953559221)) (node (lf 6510338135) (lf 8559955857719852957704) (lf 6510338135) (lf 6510338135)) (node (lf 3473695) (lf 15570305128) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2617319431) (lf 3539291) (lf 9076770962947600744504) (lf 2617319431)) (node (lf 7181033515) (lf 6346391609265000529936) (lf 7181033515) (lf 7181033515)) (node (lf 57729796874309) (lf 8265105220901695832128) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040927463) (lf 135249326424076) (lf 16040927463) (lf 16040927463))) (node (node (lf 87420906365067) (lf 918841536031588368) (lf 87420906365067) (lf 87420906365067)) (node (lf 4362477585) (lf 6641602569237720039448) (lf 4362477585) (lf 4362477585)) (node (lf 7449698375) (lf 936833944576983060) (lf 7449698375) (lf 7449698375)) (node (lf 16443662547) (lf 114359142055956) (lf 16443662547) (lf 16443662547))) (node (node (lf 47830433718279) (lf 1144003926154002462) (lf 47830433718279) (lf 47830433718279)) (node (lf 3825655861) (lf 7896017198347805163550) (lf 3825655861) (lf 3825655861)) (node (lf 122610110881943) (lf 10402922544) (lf 122610110881943) (lf 122610110881943)) (node (lf 115457138711704186097745982) (lf 101166210285606) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 1288081172555022350) (lf 1144021519816441908) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 8523341855) (lf 9371756733043346669614) (lf 8523341855) (lf 8523341855)) (node (lf 1144037465621446814) (lf 135249057988616) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244337) (lf 891802890870849572) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1677860873) (lf 3285391) (lf 972886379753832518) (lf 1677860873)) (node (lf 90671650296583557193433100) (lf 7895981161854204739600) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 128106595147913) (lf 10402988040) (lf 128106595147913) (lf 128106595147913)) (node (lf 1908937) (lf 7305793435686459179020) (lf 1908937) (lf 1908937))) (node (node (lf 44531361898509) (lf 783715955561054232) (lf 44531361898509) (lf 44531361898509)) (node (lf 31339638464533) (lf 6715425574329711493144) (lf 31339638464533) (lf 31339638464533)) (node (lf 44535388905489) (lf 1269808) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975031351) (lf 1071938082557001748) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 118208171532435) (lf 918828892922937388) (lf 118208171532435) (lf 118208171532435)) (node (lf 12953526453) (lf 9371846796239801221150) (lf 12953526453) (lf 12953526453)) (node (lf 6510288969) (lf 972886381565771846) (lf 6510288969) (lf 6510288969)) (node (lf 3482023) (lf 108863999754296) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 900827140743299136) (lf 1466531) (lf 1466531)) (node (lf 11806492703664705568816) (lf 7896125293534955274286) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 123709823844560) (lf 882780298319101960) (lf 123709823844560) (lf 123709823844560)) (node (lf 3473723) (lf 8781623046772594769956) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138823) (lf 3408201) (lf 972868787567788070) (lf 1138823)) (node (lf 1035927981531652258) (lf 1144024264971190339) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 97926681079912863791333380) (lf 7896125296833490157620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990891) (lf 7969930263337716285448) (lf 1990891) (lf 1990891))) (node (node (lf 1155085) (lf 3211649) (lf 1155085) (lf 1155085)) (node (lf 61026184060967) (lf 7896026197850478526480) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 882790748511567884) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941709) (lf 129751902421006) (lf 1941709) (lf 1941709))) (node (node (lf 114358941237384) (lf 1008895936929988632) (lf 114358941237384) (lf 114358941237384)) (node (lf 31339772796951) (lf 9371846792941266337816) (lf 31339772796951) (lf 31339772796951)) (node (lf 5973368901) (lf 891802896575283236) (lf 5973368901) (lf 5973368901)) (node (lf 16577896681) (lf 972858891963138068) (lf 16577896681) (lf 16577896681))) (node (node (lf 48932092846089) (lf 918829992434565166) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 9371756731943835041836) (lf 1564827) (lf 1564827)) (node (lf 1810587) (lf 7969624018563054534664) (lf 1810587) (lf 1810587)) (node (lf 3375385) (lf 13288603718) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 1044953867785797680) (lf 10000343173)) (node (lf 7046832165) (lf 1144037459110920259) (lf 7046832165) (lf 7046832165)) (node (lf 1646665) (lf 8265060179407863906358) (lf 1646665) (lf 1646665)) (node (lf 15638241445) (lf 8559955859918876213260) (lf 15638241445) (lf 15638241445))) (node (node (lf 774698310208405636) (lf 878300893047848976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1071961176664260750) (lf 9371954874934276915216) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8707854109071898132676) (lf 1044920335231418382) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16040960233) (lf 7674521155976508391444) (lf 16040960233) (lf 16040960233))) (node (node (lf 99516071190675) (lf 864777994370547742) (lf 99516071190675) (lf 99516071190675)) (node (lf 135802102669479) (lf 6641611579735509680158) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587207) (lf 1071947981182058534) (lf 48934106587207) (lf 48934106587207)) (node (lf 1007731) (lf 91270471270436) (lf 1007731) (lf 1007731))) (node (node (lf 972878684850651272) (lf 900818886352986164) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1548469) (lf 7896125292435443646508) (lf 1548469) (lf 1548469)) (node (lf 778327) (lf 7674521149379438624776) (lf 778327) (lf 778327)) (node (lf 3457321) (lf 15972958318) (lf 3457321) (lf 3457321)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 891820486949388356) (lf 9597689991)) (node (lf 11745452171) (lf 7084261372214724771856) (lf 11745452171) (lf 11745452171)) (node (lf 57729259970569) (lf 8265060189303468556360) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 7969732107153134878732) (lf 16577847527) (lf 16577847527))) (node (node (lf 96217938927759) (lf 1008895936393117712) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 7527046284777389129752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 12322848423588385046542) (lf 10403102742) (lf 12322848423588385046542) (lf 12322848423588385046542)) (node (lf 7852679221) (lf 134150351650836) (lf 7852679221) (lf 7852679221))) (node (node (lf 47832447049751) (lf 878297596391964716) (lf 47832447049751) (lf 47832447049751)) (node (lf 3825655833) (lf 7379517371482252951582) (lf 3825655833) (lf 3825655833)) (node (lf 8191327264458147414166) (lf 1044936279022436408) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204243140798) (lf 135251071254566) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 855771350710796430) (lf 900819985864613942) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114341567) (lf 7896026214343152943150) (lf 17114341567) (lf 17114341567)) (node (lf 70925010280529) (lf 6789140484234552836104) (lf 70925010280529) (lf 70925010280529)) (node (lf 3391797) (lf 90168543805476) (lf 3391797) (lf 3391797)))) (node (node (node (lf 79791760533807327459983364) (lf 3228023) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 90673421238059478307602444) (lf 6715398548333900709904) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 119311039013001) (lf 828747552714588168) (lf 119311039013001) (lf 119311039013001)) (node (lf 16040960235) (lf 7969930265536739541004) (lf 16040960235) (lf 16040960235))) (node (node (lf 26939175837705) (lf 878300893584719896) (lf 26939175837705) (lf 26939175837705)) (node (lf 93091568025198314593337380) (lf 7896017195049270280216) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912724066449) (lf 13154345028) (lf 114912724066449) (lf 114912724066449)) (node (lf 13798700558169410289718) (lf 7305739396888977145876) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 6715326495144419672198) (lf 1008900885470511148) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 516157) (lf 8265105202209998159902) (lf 516157) (lf 516157)) (node (lf 123709622509769) (lf 1071965573368102982) (lf 123709622509769) (lf 123709622509769)) (node (lf 3178761) (lf 135252279214136) (lf 3178761) (lf 3178761))) (node (node (lf 6778429477) (lf 963875879145463872) (lf 6778429477) (lf 6778429477)) (node (lf 106115624304824) (lf 9371909855430677545006) (lf 106115624304824) (lf 106115624304824)) (node (lf 827459) (lf 1044909887320358920) (lf 827459) (lf 827459)) (node (lf 3375425) (lf 1044925282094219300) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204363) (lf 3457357) (lf 972878680487821360) (lf 1204363)) (node (lf 3288653861) (lf 963882483530252364) (lf 3288653861) (lf 3288653861)) (node (lf 1026930679425286276) (lf 9371909858729212428340) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1990819) (lf 9076770936559321677832) (lf 1990819) (lf 1990819))) (node (node (lf 5167521805) (lf 878285499884830736) (lf 5167521805) (lf 5167521805)) (node (lf 91277957943850287122169894) (lf 7527136352371890192400) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 44535388872717) (lf 1071941932861472780) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 738668407435853838) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 1144021517937393688) (lf 10134659219) (lf 10134659219)) (node (lf 65424633258023) (lf 8265105198911463276568) (lf 65424633258023) (lf 65424633258023)) (node (lf 5570600981) (lf 1071946881670430756) (lf 5570600981) (lf 5570600981)) (node (lf 16577798329) (lf 107762206408726) (lf 16577798329) (lf 16577798329))) (node (node (lf 10330573028832560971784) (lf 1008901980485607470) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 855787295240175770) (lf 7896026213243641315372) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1728715) (lf 6051198663690790535176) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 13959692368) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074117765) (lf 3424599) (lf 7305793459875714990136) (lf 11074117765)) (node (lf 3825606665) (lf 6420151563962208682000) (lf 3825606665) (lf 3825606665)) (node (lf 40136939708425) (lf 9371954895824997842998) (lf 40136939708425) (lf 40136939708425)) (node (lf 16443547845) (lf 9395634188) (lf 16443547845) (lf 16443547845))) (node (node (lf 918828891447050372) (lf 864770297789153296) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 35737416622125) (lf 6715326495137909162008) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 9933119508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130857723298000) (lf 9076473705580984451092) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 98966248267922) (lf 918823944785068062) (lf 98966248267922) (lf 98966248267922)) (node (lf 7010591510958326464662) (lf 7527055295275178770462) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426781003799) (lf 107762541953072) (lf 65426781003799) (lf 65426781003799)) (node (lf 16376496316) (lf 108862657576996) (lf 16376496316) (lf 16376496316))) (node (node (lf 4093812749) (lf 918841538447507508) (lf 4093812749) (lf 4093812749)) (node (lf 4362592303) (lf 9371909854331165917228) (lf 4362592303) (lf 4362592303)) (node (lf 778271) (lf 9127198728) (lf 778271) (lf 778271)) (node (lf 3506477) (lf 747687701318516772) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134610055) (lf 3539297) (lf 8560262135479863541828) (lf 10134610055)) (node (lf 26941055131685) (lf 8264852992934283558928) (lf 26941055131685) (lf 26941055131685)) (node (lf 57730333745161) (lf 9371954905720602493000) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577781927) (lf 882782497342357516) (lf 16577781927) (lf 16577781927))) (node (node (lf 711647915559436422) (lf 1144021517400522768) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12282388627) (lf 6641611576436974796824) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 85222217875478) (lf 1712209) (lf 1712209)) (node (lf 16443662517) (lf 9076536755975767752724) (lf 16443662517) (lf 16443662517))) (node (node (lf 118207768879251) (lf 878300894926897196) (lf 118207768879251) (lf 118207768879251)) (node (lf 4362543129) (lf 7379562407478526738462) (lf 4362543129) (lf 4362543129)) (node (lf 9076798001593970114710) (lf 891820486613844036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 211114890608704) (lf 13959299120) (lf 211114890608704) (lf 211114890608704))) (node (node (lf 8191210140077751713934) (lf 963870381587324982) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819226783) (lf 7527136368864564609070) (lf 12819226783) (lf 12819226783)) (node (lf 1585337444088922192) (lf 747672308155727880) (lf 1585337444088922192) (lf 1585337444088922192)) (node (lf 3359031) (lf 7969876235535350530084) (lf 3359031) (lf 3359031)))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 130304812884133) (lf 8264925050528321617936) (lf 130304812884133) (lf 130304812884133)) (node (lf 7969930299079227113608) (lf 1044920334828765192) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1941613) (lf 8707836057283482812428) (lf 1941613) (lf 1941613))) (node (node (lf 10035244958226898321416) (lf 864780748853870616) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 101716973740197) (lf 7527091320773662916632) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101206729) (lf 14496522328) (lf 15101206729) (lf 15101206729)) (node (lf 16577880247) (lf 9076626827968315326484) (lf 16577880247) (lf 16577880247))) (node (node (lf 7896026205551489900678) (lf 1144008871808360492) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 516147) (lf 6715398563727063498796) (lf 516147) (lf 516147)) (node (lf 14564384921) (lf 1044949473161969744) (lf 14564384921) (lf 14564384921)) (node (lf 3326217) (lf 118760409858116) (lf 3326217) (lf 3326217))) (node (node (lf 125905692565637) (lf 1008913531800387648) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 7896026217641687826484) (lf 1597507) (lf 1597507)) (node (lf 876611) (lf 7674674271766769500168) (lf 876611) (lf 876611)) (node (lf 3506497) (lf 1044926379994775590) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 548883) (lf 3227973) (lf 828753599491670054) (lf 548883)) (node (lf 1026919682161262724) (lf 918844280247222339) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1614019) (lf 7896071253637961613364) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 7969876220142187741192) (lf 1990885) (lf 1990885))) (node (node (lf 900803498022609030) (lf 3383707) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1062952877763674252) (lf 7527082309176361648144) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1663051) (lf 666609718919331852) (lf 1663051) (lf 1663051)) (node (lf 1941739) (lf 91268994875406) (lf 1941739) (lf 1941739))) (node (node (lf 79724190736521) (lf 900827138058944536) (lf 79724190736521) (lf 79724190736521)) (node (lf 6936804533563976614036) (lf 7527136356769936703512) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 712787) (lf 1269888) (lf 712787) (lf 712787)) (node (lf 16577781943) (lf 7674737328758622568468) (lf 16577781943) (lf 16577781943))) (node (node (lf 48929945346069) (lf 819750794189783086) (lf 48929945346069) (lf 48929945346069)) (node (lf 11585104751533025017898) (lf 9371729710346070769708) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 778323) (lf 1071984265065775208) (lf 778323) (lf 778323)) (node (lf 3457297) (lf 13154385988) (lf 3457297) (lf 3457297)))) (node (node (node (lf 7158066364012550996100) (lf 3440975) (lf 972885277557686320) (lf 7158066364012550996100)) (node (lf 3288653833) (lf 1144026463994478659) (lf 3288653833) (lf 3288653833)) (node (lf 127008023060679) (lf 8265006136212335362102) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693605) (lf 5534689831825006821388) (lf 7315693605) (lf 7315693605))) (node (node (lf 81000834017446539126980612) (lf 774698305241579536) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131403384971407) (lf 8265042144118633463824) (lf 131403384971407) (lf 131403384971407)) (node (lf 12249124497688531386380) (lf 747682759824424974) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13503584176538450182190) (lf 1044913185855242254) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 3556941843) (lf 878297595452440606) (lf 3556941843) (lf 3556941843)) (node (lf 93696104730989123407855638) (lf 6715389548831227346974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7852302357) (lf 828753601303609382) (lf 7852302357) (lf 7852302357)) (node (lf 15638143161) (lf 134150485868566) (lf 15638143161) (lf 15638143161))) (node (node (lf 101715094446217) (lf 819754092724666420) (lf 101715094446217) (lf 101715094446217)) (node (lf 4094074925) (lf 7896071249239915102252) (lf 4094074925) (lf 4094074925)) (node (lf 1843421) (lf 7305577260705321746440) (lf 1843421) (lf 1843421)) (node (lf 3359007) (lf 130857453863016) (lf 3359007) (lf 3359007)))) (node (node (node (lf 7231862348606289805445) (lf 3440987) (lf 7674737348549831868472) (lf 7231862348606289805445)) (node (lf 1400875) (lf 7895891089861657165840) (lf 1400875) (lf 1400875)) (node (lf 48933166964745) (lf 7896125303430559924288) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047274535) (lf 127552744914956) (lf 7047274535) (lf 7047274535))) (node (node (lf 3154255887) (lf 900827137522073616) (lf 3154255887) (lf 3154255887)) (node (lf 4362477613) (lf 8264852997332330070040) (lf 4362477613) (lf 4362477613)) (node (lf 7449747527) (lf 828747553519894548) (lf 7449747527) (lf 7449747527)) (node (lf 15839592656) (lf 101165002326036) (lf 15839592656) (lf 15839592656))) (node (node (lf 47830433718291) (lf 963877533244899358) (lf 47830433718291) (lf 47830433718291)) (node (lf 9076653868811560468630) (lf 7084360459103108497438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215052822) (lf 130852286480432) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70927023792239) (lf 135250937036836) (lf 70927023792239) (lf 70927023792239))) (node (node (lf 156134677839884) (lf 1008913530995081268) (lf 156134677839884) (lf 156134677839884)) (node (lf 8523341879) (lf 7527082325669036064814) (lf 8523341879) (lf 8523341879)) (node (lf 17114587351) (lf 118756383326216) (lf 17114587351) (lf 17114587351)) (node (lf 3457327) (lf 8781397866791225835556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 8560226107782356140102) (lf 13356032135)) (node (lf 59926672416805) (lf 7084324422609508073488) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912455614601) (lf 108862054031430) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638257865) (lf 7231952416195958210572) (lf 15638257865) (lf 15638257865))) (node (node (lf 1187857) (lf 774702703288090648) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 7895990173451506008088) (lf 31339638579237) (lf 31339638579237)) (node (lf 5436416017) (lf 1071941933532561430) (lf 5436416017) (lf 5436416017)) (node (lf 16443547829) (lf 936830091722620948) (lf 16443547829) (lf 16443547829))) (node (node (lf 118207768879239) (lf 900814494413422636) (lf 118207768879239) (lf 118207768879239)) (node (lf 12953526455) (lf 7527172388865490616350) (lf 12953526455) (lf 12953526455)) (node (lf 53332287348809) (lf 1071964473856475204) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260675) (lf 16509747248) (lf 3260675) (lf 3260675))) (node (node (lf 1351843) (lf 1144021519950659638) (lf 1351843) (lf 1351843)) (node (lf 11806208975238779568176) (lf 7896107279136445759534) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 123709958095064) (lf 8560036922513145774088) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359035) (lf 891802894763343908) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204357) (lf 3260743) (lf 891803994274971686) (lf 1204357)) (node (lf 100617059360903) (lf 963880284506996808) (lf 100617059360903) (lf 100617059360903)) (node (lf 1613893) (lf 7896107282434980642868) (lf 1613893) (lf 1613893)) (node (lf 1990887) (lf 7969885227341442498568) (lf 1990887) (lf 1990887))) (node (node (lf 5033271307) (lf 3506559) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349415) (lf 7084369458605781860368) (lf 26941189349415) (lf 26941189349415)) (node (lf 13758980235) (lf 747682759690207244) (lf 13758980235) (lf 13758980235)) (node (lf 1941733) (lf 108861181181966) (lf 1941733) (lf 1941733))) (node (node (lf 936828446616682632) (lf 963859940656201752) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 9002857884217955877012) (lf 7527172385566955733016) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430134419) (lf 90170355744804) (lf 14430134419) (lf 14430134419)) (node (lf 140204310192311) (lf 8707836061681529323540) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 31337759285257) (lf 878307492130979886) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548443) (lf 7527082324569524437036) (lf 1548443) (lf 1548443)) (node (lf 1827037) (lf 76974940848136) (lf 1827037) (lf 1827037)) (node (lf 3277079) (lf 130855172161606) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 1044943972181000240) (lf 1409392645)) (node (lf 7046750217) (lf 1144031964036055126) (lf 7046750217) (lf 7046750217)) (node (lf 1035937878814244998) (lf 8265042165009354391606) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906709733) (lf 6789068428839538032652) (lf 15906709733) (lf 15906709733))) (node (node (lf 112709673787525) (lf 878297594512916496) (lf 112709673787525) (lf 112709673787525)) (node (lf 855780147877691534) (lf 9371864802941729341456) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 114912724033677) (lf 891797947900542990) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040911023) (lf 6051207677487115059220) (lf 16040911023) (lf 16040911023))) (node (node (lf 3556974613) (lf 819744752982736926) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669491) (lf 7895981169550786134046) (lf 135802102669491) (lf 135802102669491)) (node (lf 1531287650483863572) (lf 936839992360697894) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 135255501242552) (lf 9076536757075279380502) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 972878684850667668) (lf 864790088998453300) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 7896107278036934131756) (lf 12953559213) (lf 12953559213)) (node (lf 794719) (lf 9002677715489687502856) (lf 794719) (lf 794719)) (node (lf 3490079) (lf 135255768875116) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4764803079) (lf 3318163) (lf 7674737355146901635140) (lf 4764803079)) (node (lf 11745468587) (lf 6420178585559972954128) (lf 11745468587) (lf 11745468587)) (node (lf 44535120437257) (lf 9371909865326282195008) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577798375) (lf 9396289548) (lf 16577798375) (lf 16577798375))) (node (node (lf 96216999387275) (lf 963859940119330832) (lf 96216999387275) (lf 96216999387275)) (node (lf 11215908654132681342992) (lf 6715389545532692463640) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 7449698319) (lf 1044920335634071572) (lf 7449698319) (lf 7449698319)) (node (lf 16577880243) (lf 118757188632596) (lf 16577880243) (lf 16577880243))) (node (node (lf 47832447000599) (lf 1144001175226966046) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772813337) (lf 8264952079822667284510) (lf 31339772813337) (lf 31339772813337)) (node (lf 135804250415303) (lf 882806692436803640) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457101795695841518534718) (lf 114360350015526) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1288081174635470870) (lf 864791194952532022) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 12953575607) (lf 7084369475098456277038) (lf 12953575607) (lf 12953575607)) (node (lf 1843297) (lf 9127854088) (lf 1843297) (lf 1843297)) (node (lf 3162419) (lf 972867685371478052) (lf 3162419) (lf 3162419)))) (node (node (node (lf 40133852274697) (lf 3482023) (lf 8707836094666878156880) (lf 40133852274697)) (node (lf 90673421184014633310388236) (lf 8264916043329066860560) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 128107132035269) (lf 738675560167014408) (lf 128107132035269) (lf 128107132035269)) (node (lf 1925227) (lf 7674728317161321299980) (lf 1925227) (lf 1925227))) (node (node (lf 26939175854089) (lf 783709902542848024) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325255864357) (lf 7084360455804573614104) (lf 64325255864357) (lf 64325255864357)) (node (lf 53331750395921) (lf 1007664) (lf 53331750395921) (lf 53331750395921)) (node (lf 13798732086116386390102) (lf 1107966880112836628) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100615985488007) (lf 918841537910636588) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 7896125284738862252062) (lf 12416622745) (lf 12416622745)) (node (lf 6510288921) (lf 972886379418288198) (lf 6510288921) (lf 6510288921)) (node (lf 3514795) (lf 114361557975096) (lf 3514795) (lf 3514795))) (node (node (lf 1351717) (lf 918839882200645667) (lf 1351717) (lf 1351717)) (node (lf 11806492703664571351088) (lf 8265060175009817395246) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 843877) (lf 891787497708060680) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 9076770951952484466724) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 1044926381605847078) (lf 1204359)) (node (lf 1035923583015338118) (lf 1144024269602144328) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1026932878649893058) (lf 8265060178308352278580) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1925315) (lf 8560226073697495678984) (lf 1925315) (lf 1925315))) (node (node (lf 3020005387) (lf 3244417) (lf 3020005387) (lf 3020005387)) (node (lf 61026184060943) (lf 8264961079325340647440) (lf 61026184060943) (lf 61026184060943)) (node (lf 59928551710789) (lf 891797947766325260) (lf 59928551710789) (lf 59928551710789)) (node (lf 1941677) (lf 130851414065166) (lf 1941677) (lf 1941677))) (node (node (lf 114358941221000) (lf 1008889885857701912) (lf 114358941221000) (lf 114358941221000)) (node (lf 65424767508531) (lf 7896125281440327368728) (lf 65424767508531) (lf 65424767508531)) (node (lf 7852466259) (lf 891802894427799588) (lf 7852466259) (lf 7852466259)) (node (lf 16577896665) (lf 9076843000750429503508) (lf 16577896665) (lf 16577896665))) (node (node (lf 10330573011789929414664) (lf 918841538044854318) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1466539) (lf 7084369473998944649260) (lf 1466539) (lf 1466539)) (node (lf 1827027) (lf 78074452492296) (lf 1827027) (lf 1827027)) (node (lf 3408153) (lf 127557308317776) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 1062968266563715120) (lf 11074084997)) (node (lf 3825508361) (lf 1144037463741677664) (lf 3825508361) (lf 3825508361)) (node (lf 44535120453701) (lf 9371864823832450269238) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443613413) (lf 675616913140924428) (lf 16443613413) (lf 16443613413))) (node (node (lf 918813498284261508) (lf 819744752043212816) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1071961176664227982) (lf 6346391613663047041048) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8117504253868195217548) (lf 1071941932995690510) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040960209) (lf 8559964871516177481748) (lf 16040960209) (lf 16040960209))) (node (node (lf 99516071190661) (lf 878307491057238046) (lf 99516071190661) (lf 99516071190661)) (node (lf 135802102669463) (lf 6715398556030482104350) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426915254343) (lf 1107976778201088038) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007723) (lf 11006246948) (lf 1007723) (lf 1007723))) (node (node (lf 1302683) (lf 900827139937992756) (lf 1302683) (lf 1302683)) (node (lf 1548461) (lf 8265060173910305767468) (lf 1548461) (lf 1548461)) (node (lf 8523604055) (lf 7969669054559328321544) (lf 8523604055) (lf 8523604055)) (node (lf 3375405) (lf 135256305746036) (lf 3375405) (lf 3375405)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 7969930296323065118788) (lf 10134560903)) (node (lf 15772016811) (lf 7379409277394614468624) (lf 15772016811) (lf 15772016811)) (node (lf 57730333810761) (lf 9371864833728054919240) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 8560027917512914272268) (lf 16040911047) (lf 16040911047))) (node (node (lf 96217938911371) (lf 1008913528579162128) (lf 96217938911371) (lf 96217938911371)) (node (lf 12282405043) (lf 7895981166252251250712) (lf 12282405043) (lf 12282405043)) (node (lf 12322920488879407054862) (lf 10067337238) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 7852564533) (lf 9933160468) (lf 7852564533) (lf 7852564533))) (node (node (lf 84022336846697872777953286) (lf 810742494416699427) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362543157) (lf 7527091324072197799966) (lf 4362543157) (lf 4362543157)) (node (lf 9076798002144061571222) (lf 1071957876786708536) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203706269886) (lf 12348489776) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 999886538786652302) (lf 900827140072210486) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292335) (lf 8264961095818015064110) (lf 12819292335) (lf 12819292335)) (node (lf 12987084341976450662480) (lf 7969732104954111623176) (lf 12987084341976450662480) (lf 12987084341976450662480)) (node (lf 3424565) (lf 7969822192339821985828) (lf 3424565) (lf 3424565)))) (node (node (node (lf 110510650499207) (lf 3252619) (lf 110510650499207) (lf 110510650499207)) (node (lf 95119232770189) (lf 7084333429808762830864) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 891797947497889800) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040943819) (lf 8781587004781436207116) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361882121) (lf 819738699561877528) (lf 44531361882121) (lf 44531361882121)) (node (lf 93091568025198314593337364) (lf 8264952076524132401176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15101206733) (lf 13288824902) (lf 15101206733) (lf 15101206733)) (node (lf 13798732086115580952630) (lf 7674674278363839266836) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 7895918115861830975622) (lf 1008900880973979692) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 499763) (lf 9371909846634584522782) (lf 499763) (lf 499763)) (node (lf 15101272279) (lf 1098987171132375110) (lf 15101272279) (lf 15101272279)) (node (lf 3211529) (lf 12349079608) (lf 3211529) (lf 3211529))) (node (node (lf 88255274414894044026257412) (lf 963877535526600768) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12953567420) (lf 9371954891426951331886) (lf 12953567420) (lf 12953567420)) (node (lf 827427) (lf 74775381016584) (lf 827427) (lf 827427)) (node (lf 3408193) (lf 828753594659766310) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335435) (lf 3490125) (lf 1044936275599491120) (lf 1335435)) (node (lf 3825524773) (lf 1008918477656555596) (lf 3825524773) (lf 3825524773)) (node (lf 1026932878448541828) (lf 9371954894725486215220) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 8929278100447367282850) (lf 972852294893371400) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 42334217707533) (lf 734173610343907344) (lf 42334217707533) (lf 42334217707533)) (node (lf 91277957880799342247591950) (lf 7896071233846752313360) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928820162573) (lf 698139315632504846) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906480301) (lf 7969732108252646506510) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 774708756708950046) (lf 12013723795) (lf 12013723795)) (node (lf 65424633258007) (lf 9371909843336049639448) (lf 65424633258007) (lf 65424633258007)) (node (lf 7852417045) (lf 1107975678689460260) (lf 7852417045) (lf 7852417045)) (node (lf 16577667257) (lf 108861718052886) (lf 16577667257) (lf 16577667257))) (node (node (lf 119307280507029) (lf 1008913530592428078) (lf 119307280507029) (lf 119307280507029)) (node (lf 1548349) (lf 8264961094718503436332) (lf 1548349) (lf 1548349)) (node (lf 1728667) (lf 6124985639985762959368) (lf 1728667) (lf 1728667)) (node (lf 3440925) (lf 127557845188696) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221601413) (lf 3473751) (lf 7674728341350577111096) (lf 13221601413)) (node (lf 7046897713) (lf 6641512492847125954576) (lf 7046897713) (lf 7046897713)) (node (lf 48933703852103) (lf 7527172407557188288576) (lf 48933703852103) (lf 48933703852103)) (node (lf 16443547813) (lf 101164465455116) (lf 16443547813) (lf 16443547813))) (node (node (lf 918828891648401540) (lf 878307490117713936) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941189365777) (lf 7084261376612771282968) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 738675560972320788) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15973843176) (lf 675621316556144660) (lf 15973843176) (lf 15973843176))) (node (node (lf 810731505810817156) (lf 918821190502998046) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9076653869361651925158) (lf 7895990176750040891422) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426780905495) (lf 108862053597232) (lf 65426780905495) (lf 65426780905495)) (node (lf 16376365244) (lf 114360215797796) (lf 16376365244) (lf 16376365244))) (node (node (lf 156134677839884) (lf 963869287243235380) (lf 156134677839884) (lf 156134677839884)) (node (lf 4362592287) (lf 9371954890327439704108) (lf 4362592287) (lf 4362592287)) (node (lf 8523603999) (lf 101164197019656) (lf 8523603999) (lf 8523603999)) (node (lf 3522861) (lf 6789149506826970382372) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 8707836088069808390212) (lf 11208351879)) (node (lf 26941055131661) (lf 9371657637358869921808) (lf 26941055131661) (lf 26941055131661)) (node (lf 99135164195684672269221896) (lf 8265105227498765598796) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 891789696731316236) (lf 15503777959) (lf 15503777959))) (node (node (lf 783705509597364358) (lf 734173610880778264) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 16308953267) (lf 6715398552731947221016) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 828747553654112278) (lf 5436448841) (lf 5436448841)) (node (lf 16443662517) (lf 747678905225494548) (lf 16443662517) (lf 16443662517))) (node (node (lf 87421443301511) (lf 819749701120606252) (lf 87421443301511) (lf 87421443301511)) (node (lf 106115288719541) (lf 7527136360068471586846) (lf 106115288719541) (lf 106115288719541)) (node (lf 1777753) (lf 936856485035114564) (lf 1777753) (lf 1777753)) (node (lf 211114890362944) (lf 14496235568) (lf 211114890362944) (lf 211114890362944))) (node (node (lf 303139) (lf 1008906378532118582) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 7896071250339426730030) (lf 17114325167) (lf 17114325167)) (node (lf 1585337444088873040) (lf 6789149491433807593480) (lf 1585337444088873040) (lf 1585337444088873040)) (node (lf 3408183) (lf 882795695508586532) (lf 3408183) (lf 3408183)))) (node (node (node (lf 684626317392527492) (lf 3187075) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 130303739076749) (lf 9371729694952907980816) (lf 130303739076749) (lf 130303739076749)) (node (lf 8560226109437932765320) (lf 1071941932593037320) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1639370194860933164) (lf 9003083041655174840332) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 10035389073414974177288) (lf 864774695835664408) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134702322573477) (lf 7896026202248525037592) (lf 134702322573477) (lf 134702322573477)) (node (lf 14027399313) (lf 15570526312) (lf 14027399313) (lf 14027399313)) (node (lf 17114783975) (lf 7305793440084505690132) (lf 17114783975) (lf 17114783975))) (node (node (lf 7896026205551422750854) (lf 1144021519279570988) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516139) (lf 7084333445201925619756) (lf 516139) (lf 516139)) (node (lf 15101272265) (lf 1071971070926241872) (lf 15101272265) (lf 15101272265)) (node (lf 3178765) (lf 127556503011396) (lf 3178765) (lf 3178765))) (node (node (lf 125906229436549) (lf 1144019869408149568) (lf 125906229436549) (lf 125906229436549)) (node (lf 565315) (lf 8264961099116549947444) (lf 565315) (lf 565315)) (node (lf 942147) (lf 7969822176946659196936) (lf 942147) (lf 942147)) (node (lf 3522881) (lf 91268055433254) (lf 3522881) (lf 3522881)))))))
set_option maxRecDepth 524288 in
private def p36054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x144a100c1e70401075e0db81d683bb06dc0ee41d5836e075220dc4070835105e2038416a2af018c8ab510d87b64432866c0672199439620390e4a16316a4858517b872e0e4c19f5179804e184410b428b82b6009a142c285071a0a2a8bbc46521bd45d602d90d0854b16341c382a51095428e09c801d016921de32b90de8f470f5c85142ab8f460e1c152c85b0fdd086602c81e910ee196415282ab0431202642985d8891f123c25d421984320cae195839c8cc31984404515f82f6007406f50f18b6243c23c9d15f0f2545ce3b1880c901f0c6c407433583d20cd432e821490db07a4436454f8cb6153a8b8c52922df214c417c883105d456685683e68d9b10048ac41218d9a168c0908512a2db019c86751598a72109243dc541107b163441e887d108d21b632e915890bf069c43646f58ca210be204805b085d001632486710dea21cc43d88810fe6217c3c98601000a0562433c88110cd1a06134862509421a02436c03501091f9e2e185e88f1f221c3f383868ef71e3c436877aa2d70f541fb50c583d243128b4c70906851076203841ca2cf0f3c19e838b07e11e2e43f878aa2cb0c6c37a46818ce21a028b1c6110c26009a8b0c6f90c3d457e3f9887aa2bb220442f8600a2b707a410c46a78e8e1a9a8acc33504311bde3ce87a88de7095c1ce45f98dee17e437951578ca643ba8aac3e10f67172c0ec46618f6619828a9c5990969218e32a87130a9b1854359454b8a9a152c2d147b3909e218a2adc40908ca1eca2acc5590b2e156a86cc06721b1203e1ff8053087614fc325880f02b1038e20380e2901f4534407464b8c9614fc21243458346015c042434386860e441a251518eaa1aca8a7c00f001605d2215c40908554536436878ea29711e4043431180c210ba186c31107160c32862c067218945260b185c90aad153e2a7842a8ddf1804377885f110221ca8a3c58f032b0f6c3aa417d82fa3b1c0c88f7082fb063c0ca8ece82f305f400b8178a1db1c0c876514583ce00f41005143877e16cc8805141a2823b3c7b881851e4545068a08ec7031a3ab28a0c193030e3c6a89fc4fd0afe17aa3ddc86f0f751efe40087bea27b0924150513b8c820822048c09101690cbe197839ca2732afc55d834b157942ae1eb833c8bdb06dc85585a28bd717b42c785ea8fe30e1c40087f0a26f0c9c89ac88b0fc321f43f0513385060a2c12880b6a26306ec05b4871910221c2897c09101b944b61e883f0a257006430f512985ae0e72893c1e90cb2187a892c1210a96144a43bc65900b2085a3e6c8770f99202e405887f0ee9448e00b801d01b9448612782ae906321f441847b3807210720fbc1df0f6607da88fc3a507d110561ff8414a23b21fc405511ba23644747a8821d1e85447611a82291e69446e79b8f6104463d2a88cc5950b4212da88bc057010144561ff8623089a1052366c6cd0b4503ce07980f901d63a42079ce2501e6390a08ec11d0275444e24484a4a223058c2e481dc817f172c1f08756817702ec00680bea21f13bc080509b87b2426a880d1010bb544362e3870f0ea9442e1e28149039d44261e480cb03a1441e33684f30d8d44161ea86f90ea9440e2ee910187d643fe42c885b0ff907660db81d8a1fb170c87c50fb8ada175a87cc3d50ead43de2a290f58ed61eaa1fdc5a90e81050e39f87410d9618dc30f413d827a003c0a143f983ce00dc31f8305040d02261fd838907f1021e044800b010d1d9602184188ec700243b287628867019421950f38df21d542cb86d0a1e317743a68799910a21422a8c87d0f3110ce20485510cb610ca319c633082d43be0f48333043143b61ed8752a1d70b7c1ce50e9880e079c0228026896318e42588416a1cf118c870486b90fe21aa65bccb70b45439632080450835438e4278808a1c3194486f442d881210b286fc409085d436620490d88ee31ec42ee877110b943561c682b48f4f43543d350dd8d420ad286dc4d5212f1db43d64829a12e20a210dc21b0cb219743ac50d98cbe10ba86bc1e90435208e2d784d50bba208c86ac88710a1434e12782b4a1a3102421950cf8812197c21950cd83d2197c10d50cb900e1e0e43b8782a1930ec41fb50c7910e208a44bc877112d20164408804a18b197c10c4839910e20e2861c79d10a51db63b688288f73220c3dc47738ee6208c26c484190b621023b5c76b10791f96420885b0fc91ece404884f0f6543063eb887d0f3d42fe0db81bb01b942f612782b0a1770ebc1f850b986d6421285bc347072e0ae285ac1eb03da0e72859c24f050d42c61db869f0e8542761dd909ca15f1db43c38100a15b1fdc3cec8830f3942ae09081d8a1530bdc3fb87d591061f52853c40b081a168a852c5070a89428e16b90a1849e0ecc1ce509f841a3d2a84ec2d3064d426e0db816103b1038e31e841c81c3038400a80e28fff1dc43ff509985421f2e3b887caa12f21bc44650958542424e44687c790de1f1a3e0c8870f81424608e802683b706dc0ed508f8fea423644387a6a117223c3d7c85b0f5d22164438884a1130254143508787160cfa842c3ad07e1420e1f59081910a221c3fa507f877a0e9415e83eb01361ff40e2876f8ede1e8a83ec09b038a41ee08090798f3a220c3c243ef8b5e17721f6c3ef06ea0fb283bc3a5038541d62d983bf039d41ce1a983bb07d9) (ReplayFast.packedGroup 6 0x1f5c17a527987aa0fd293bc2a10f96135a93ac3d1217149ce12491b4a4e3097417950dd818243723d7c7af054149be1b683f4a4db18ec10147c98e061d523d7c7af0f9149ae106829aa4d30eb41f85267876247ea932c69507f5498e1d8916aa4c31ac487644a78912129a92fc5810bd549762e1925b8a0217a292cc20f2155495e349868b8d16187a92ac3c10e95476627c91d8a4a710842a9524f815a493a920c3b7248149462c0922aa49f02a4013524d8eda135a925c5990975492631c841c8fcb1f9419352478912128a922c5c30bcd490e3f087aaa483169c911523f8cb2085291ed0c709ad48ee35883df056248e602f82b4a46f22143a6523584423ff241bc7a5106d48ce1ea85c307ea1c643aa5231875e45aa917c3af23e948b61068324a45714042f552298b4e47da913c48909ad48961b880888fc71f1c3f152238d2e1d028efc113022e0a0402a91dea4431a640588286a12f425c26b521f8b8a426a3e8c2d3041a1f4490ec7c70539486e1e7836707e948661d891f4a3cb0f748f25217a116074290ac65b0855484e2dd848924154846352874ca41f16f40aa842321b6074a906c12b0385482e3a6882909ad482618783970505481e1c98282a40b19f425152038d4a47cc37688410e9d48061b68088a3ff20e440c51fd891216ec283883d23e547ee371873ea3f31fb444751f78b8215dc2f351f587a20fda8f9c5bb08461bb42b191f18a0e15028f7c6ed0e950bae175878ea3db0b4c3c751eba3c212928f4c3a7014a479e09981c6a3cb035443251e381aa0ad23e5c7cb1055478640e87a0a3bf00dc04248419082223a8eec65b085d476e31f8202a3b312442d147978f3a1e5a8ebc33303b142161e7835f2109475686082faa3a70d9c04451d1808208028e7c145239b1ba41a051cb8eda13528e4c6350405471e032842c87e30f3c1f8510f813e030c15f81d1221e47163c387aca38728f40658a38a38318d48dfc03704092136236884ca123017484851bd905a14ba8ddc2a10f8e1f428dcc5c30ea946de3e5858c90b7017c42d51b58f1e1edc13851b3807a08128d2c6412349467e020919ea363002c10351af8c8201148c050ef80c643ba8d6c5ad0a0e21ea8d5c83b0a8146a601f8418a34f1904022841e84b319e412c51a5808a10728c2c0452309468e28391a1894e2074421519f8c6a0c0e1818206a1cf019c873519d80ca43828cdc48d0cf5466616b8340a32f197c10b480b901601d213dc30104f5445e0d19116a32b20c442251938c7e081a8c8c2d707ae0d028c7c58f0aad46361d990b282bb02c425c412382ba048a8c5c057034202128c4c03700b246128c3c635040909ee13d8200a30b194c31a9181a2b6085c10387a3040945ce3208206a19f0af451d50cb8c820812029c119011600bc200917300a53f4e01b82009e5f00e42398082897f0d240d744b98972164c25f485b855a216a796cf2d0a723cba366c3d90681198608c818502ad188e311866080a7014c3664fcd8db6187a1f8c36507e121f643e8e849f8f1eec3e84f3d8bb62da63f5885290fb2da479e887d00b2433a7e0c3d307ed21f67428b6910f930b6312808b006209a405390cb082921f679f887d1f82016c7e3487d90fa460479f8fcd00b6132c61690d10452195c7e9518384523fa28c0c46d1e7945fe2d3873a91031e7483b46618cc22202196c32d02f544563f7879aa227195c86850b787c23fce2e581da9f8f132c86886571f8d30b626590d10cae3fca440c03111012da62648f3e96ab2d545b4814918592d560a7814b16a93fbe1c483469e5f14fc7f74f2d9e5a14dc797486190c23f647df82291f9521f643e8e84a13b17140eb487da10e21f479f508780b610b2426c05b109941f62e581dc9fc734542d14fe187ae42da7e6cfe31f8208a47e64fdb9d0a03b471c4887a10e0fca441c25f05d21f3a440c49d222921fe39886cb0e5d21f62648f3c90df0f5c19f48658b8a076a430c8611fa208947e24861845a08fc7de485b8cb2085a42cc8591fc210dc7ee4859889610fc7ed484f8cbe10c2426c6510861048685381209097015486f4849875641f210dc1e90435192e200864a908f1384889480186964272212c40108491d3e399874e8e971ccc3a547498e661d223a6c7330e991ec640087b08f4b20043d2478990021e223f6c85b0fd920d642d8858903f216c41a47f390b6207a3bec7f30ef91da642787688f23213c3c8481d90de207240bc86f102d1ed643787b48f0f21bc3c347d790fa1f5a3f5c8830fd51f3e44187ce9037220c40d47ef910e1fba3eec8870fb90b5644082d48f0322043c0476790fe1d9a3b0c87f0ec119ce43286728c032184300458d909a1632422c8470b19210e424858c8fdf210c2c647ed909616323f5c8450b190e1e3f783868fd31fac1c347d18fda0e1a3e7c7e9070d0b563e882d48ecf1f3c16a40098ece00223b0c76100111da63b48008a2fb195c215514b8352452a188c409062144ee0f3913aa24b10348925111836e4442884c5bd22111d962038764a1770f4485d44b1880e12c2319c4070c65048e0dc812284b307ac12c421783d2085a10ac1e90429124620584908413079c104420783ce081a101c1e7040508160f38204842707a41094419880e106220fc407083d10c6204843085c707b41714513881a)) (q (ReplayFast.packedGroup 6 0xe540dd81b7262e4c8c0148d6b03f235fc01582b101ca1344658402ba62e00a463c93231ad600ac6768c99261e055c02781b9037608cc11e8f3f1aa643a48cf915710da357c6668ce31b0210f44054029859e00a4676930f262e4c8c0ab92ed009a012c24e8c97011a00b2026c2cf19da4c5c987932302ae4bb42d081b90b3616542cf81bb21d21ad402684c704663472016c1bd192d00ae0dc81bb005643a4016402980520b3e9918c7703f2131c63f41f999da4bb4987931726461ad40ab402999da4c8c2d081b90b3616542cf81bb0052110c2278d5b21d201361198fe2805333b498b930f2646055c014804d192d06f62638c9c811b13248718c84809b4bb426393188097356c35a82ce805333b41198ced262e4c3c991815725da16842cd85950b3e00a47f184c703f100a60258ced262e3264987932302ae01340dd81b921d2356c6338029044e08f46958d510ca6085c8ad9157233e0a341898ce1011a3322026d317009600a46768c99261e4c8c0ab804f009a203440887810efa4bdc03a8227047a0604263812d261a06f2212cd67084a32b20dec1bd1986216c64f404da62e012c6768c99261e4c8c0ab92ed047a0132212c85b1a5101360268425098e132435a85a10736166c1ca85950b3e06ec0db82b125e510960dd81b921d200a4329821722b6455c14683130d6a0b3c26381bd19ce31a404642cf898e359a026c04f0052089c69382cf0eee01d421288070f060132212c181037606e48748d4f036e10542f78425261a14cc66381770306337a167c781009b4bdc655885b098e355a025cced262e4bb4987932302ae18bc12d826500961dd488e804d059e1ad40dd81b921d24bac02085f3098e35446ad8cc925be149c6bb45f39ace06f46ab852725be3622167c5a10b3616542cf8fe31a22013c638915710da33643258d1e83f31ad468e404d847a33b2025cced262e4c3c991815703f2013c026804b1a5633848ab82a5847a35420fccced04ca00a498b8c99261e4c8c0ab8075044e08f40fc8d2b1a2a35448ab919f19c2060c66441f999da08f42638ced04ca4c3c98b932302ae4bb435a812d037b34746ab919f19a5055e2d081b90b2a06ec0db8c9b18fa35f46b880291932110c200804f02ae06f41328d1b03ce43a425b847f140a282404b80270082333c0fc877700ea089c11e8181030634cc8a78d5483f304a43b141bd993631f46be8d7102ae110c2d081b90b2a06ec1198d1b03ce43a425b847f175a2824013804103f2333c0998c0c82af06e40dd849d1aca43a4047c2331a3502360258119030601d43bb87750ef220143c0878b0f9a1054053815902ae0b3c2f985f70a3a04cc047808d037a16e41df876705494c8e987931f19fd4c8636d86d0a63f19b4870531d8e3a155a98dc62f0732167c33a861f0e461c7436853198d6a3272685cd2f1a52342c24e826517594c5e98792fd19fd453e8a78ce4992b34d469584d1194d00b6014802d19294c56119823d1a21358698a8447087a358298acd5b08a635b2015c02b00523232989c56111a512b631c84ad082d4c460528a60a61f33b41208c6c993303ec07a8c98884b013c212530d8372010409d530b8cea449a984c2231a1d4c1e2038409090134f669e93050a463312982c1b90275202e325818310154c0e0fc8280a60312b420d52ff9a86101c69e87230a4235228b1c1b90376458a97dd2fb1a7d4bf635d92eca5f735042648ca88ef71dec0ac41f7886a04cc0fb8414a5f329a404e8baca5ef022c07580a6a5e34bdc01b92e510b64bc403c80f314d54bde01b80350e420e3c1cc830f02662e3a871c1bb036e03941568227191d30b62508c2c90d321a48718414a29f0ccc8a752f58b664aaa979c0e5196d4bc60968ad4852b0a5414b82931a690a562d0859b0b2a167c6538295196d4bbe0dd81b701c94bae0dc81bb25d54bb61c785950e814bae10281e70c12009a974c3bf07d14b9e972847318e34b9c10e823318e14b9e685822718dd4b9697282350452342a972cd1b043a34ca971c4ff12d54b860a581cc863b1d3c18e829ca35f197c03391aea5bf0c1410152dd814a071296dc6af21bd4b6634486910c3d478627080a5038a478425352d78b921c240b985568ff31f843fc52d583d607a4157417182da05c401352d38b621ccc3f552d18d1e1a1c30f52cf8dbe1b9c30f52cd859201b408252cb87b217240b981d8a59316b42d88c4ea58f0f640b081d4a58b17240b181d6a5871354960c76d107d4afe2e4816303b14af61ec816f03a94aee34a84bca5734aa495bd0c30bb54ad627485af25674aa4958d0c30bb91e263c4885ca55f0b24956c07102094aae0e882758f4e176a137c27506f209ba954c3ab01360712833c5b10b662d9270bd0591c2e10f483352a7889e11347105063a0b6382c22d90628a37146c25452a5812a030408952a38a0e1594296529987460af494c52a1906214c294fc589092a14aa94ec3df056f1c042e3875485670adc1c982b2a5370aec94cc24904e14a5e34a84b4a52b141c3f752918d624a42949c5c325230f7c3ab528f8b4e1f9a946c0cb25171a94150528987aa42e2943c5a70e81425635290950e9d4a1632e8214a4670ec42d392330e7d0fc61d883f0a5070dc41fa528187621d0293fc5910aad49f602f8212a4f70f342df874c85eb) (q (ReplayFast.packedGroup 6 0x6c0158c6d03ce0e6c1ca83990b3e0d040ab805f042a0ad433a861f0dba1b420abc1570bde34920abc227045634ea029c6d10d1500b601e802c809b00ac026805318e631bc1188c7522ae00ac1188c75190631ac2cd83950b2a167c393871d0aae31ec64087550a761aec35a8c790bca31fc2ea874718c9014e015804d0b36167c0298d0f262a455c66c87270e3a155c68c8d1f0a763464690859b0b2a1aec3368f3f0bca11642ea8c5880a708dc1198d3b02ae014c1cd8395066a48e44364053872a166c0ab87571a9a351c8ab8cdd03be194c0f4862f0732167c6a584690e4619243a38d3f0aba352436884010a7e1b24315805282af194c0f4931b0e4e4bfa029c6ef146619bc30f404d98e23494687822118e500b631d827f040900ae0168ceb00b200ac676802902ae0132016c02b19e20894676402b805a069c0d48053005607a41678cbb19e6148c67d404986d2456a015c02d034206a42cd859f009200ac98e884c8057014c024840900560782024c053009242fc0838028809300b432581a10b36167c0d4855507360e541cc871d068e1ad4157804880a700b40d081a900aa016402d864b0b36167c2aa839b072a0e6425b871d05720d1c024c049192a014c6578d791aea35b414c83210a762f52029c3950b361d6468184d1196632e429c832117aa1a9461d40499942014c670402d805a012402a805900b6015c66d8cdd1942338411481bc809300b40dc81b7005200cc042916302ae0a5466a817702ea0cdc024429583c243bc66c8cdd046a33920abc27f02ad06f667284b700a7134467340498b36167c23684790aa500b6016800b006600a2016c05300920a54016805500b2016c0f081bd0e4e05142cd859f0aaa4c14406821d10f906f625b805b00aa1092016c29500a601240a2859b0b3e021403f802d020e06f40f0846d08f21554982880d10fa087469e8d42837b458c0a2839b0372166c1ca859f037607a44368217004e0ad4204855d10fa4bec11a86b503790a56029804908ce021416781e90529119e0a2859b0b3e015402c805b03c212dc38e855d10fa109410e8d2f0ece329a212cd410ece32a20f0d2e503c10a5623992e703c335149848d2480a7012431d820504fe00a402a805b072a0e6c02c82af03ee078423384b700a60a5403b8a3d0b421092233c02900b2192a0f0c02900aa016c97d405387360e3c8ef808680930124085802900b21aec3254049806a021c03f843508ea11dc233804900aa0164982880d102218ec102827f00a6359466785231b05014e0f08647045232a46488d431a7e014c66248119022212c2918d190446360a425cd1304463592408cccf044632fa406cd311a52148c661480b87360e3c0dd80b7017600f41414807821600cc0414805837206ec0f48067004d00ae0dc81bb005511a68ab86530b36167c033886d21be434423485568f9b16fc0e8478b9a9a089c69c47839a8e089c69a4781a11e0fa23bec4ff01c116863b385a08ef3019c8cb47778fee0f9a3bac5790aad1d9e26584c91ae916862d0859b0b2a167c6588cb7098e32ba0deccb5037a35f2325cced19fe08a4675462d8c5a34941208d328c5b089c1178d448bef2fac62282c11a4a083461845f38e4a1cfa2f7c23d1a4d12de00c801b0c9a4c6a0fcc7010aa507de0148ced191203ac07a8ca300aa31b2025c9ed059625aa01ac639007211c49804029806a33b401481e703d24b92014c02903f200dc02581f719d907e6025802919da06e40dd8027047e08d411484b700fe18240fc44b7809633b40dd81b9004e1824016802909fe08a411a823f010a07e68b18ce919d633c4103836122b5012e67f8035a5fa00b6976804b006a00b435a8d7c805b00a401680350096196467692ed22b607e431d8037040e08fc1b18d52884b04b49868ccc83f300d467682351e7d00d60fc802d00961a8401481e9059e082c01a8d5b0992109201ac1bb037200b40f48035004e33b4025885b191203e42d0859500520b3c25b849d0226233201ac1f919da00d401680290096216c01b8235194a132468a41f999da00d4016802903d206e40dd8409004e00dc0fbc23519d100d6976802d0b42165401481e9059e12dc02586b510b633b4644839b03720e3c0dd8d65093a00c40fc8409004e00dc01a82811a36333c132862d03ee4bc45d6844b1b0507e665a81bd899235c2025c04b0d89055e01b92ea809f0da40b487090681012e1cd8395005a194c0148217056a012c67c8cf7098e340a026cce9046233c2025c46d109500b6025802d19da4bb40268ced009e0e541cd82af02ae0e3c0168281005206f4309895304ca029468a899522ee44620decced02ae00b401482cf03f210d497285a10b3616542cf90e103790b3e0dc81bb080e00e401341f999da013c1cd8157071e00b414080290b42166c2ca859f096e4b940fc846d037b06f469541f9a5ca16842cd85950b3e438468581bd843a3f8a027c02d009e33b20abc04b19f21324651408d954a0294534404f991e0874646404b873600b49768ced072a4bbc02582b0809b0a54025c6b525c900b667c81bb037243a42d08595096e079c0148037004e00b46768c89037606e40f38037004e43a4679849d086e28246758229044a33fc6788479233e33ec2918cba805b102467b402b83ce00dc01340298736) (ReplayFast.packedGroup 6 0x1562706c43b1c1938866f48df704523882852c2d70679428620890609ecb09e41ce405380a60a0202ec1d900ba076a14ccf4b1d120a647b24d759aea37a283ec65d00be085a69cc5b9079a1a2c0aa8d389b7336e411b822b1e6936e66dd821f1b71401e803822d04563722803cf51048636ea7f9c7dd0f353f8e2be8d769d47401c6f482371f91015e02b817a9d1748fc94287528f2b1f743ca4d998e0611a26c4c55f033931de3498c769b0f15948524d838e1236060b983409aff05241934d7d8b7e442a6bcc00b042535de94290cd0426018c2ac4d759bb6088c7104d7187760d4c1f4421b8b960f8410d4d6d8e1e1d626b5c3b50dc60e6466dc68f19b51a161da92648d0745640df45f18d0a17c43414d6786f20f9a344c6892335359632a87129ac319b42414d5f8e06451c39f4d5b86a20f9a6acc6970731355e34c828484ff02fc354827e9aab325c6a9c0c51a35354627692ae9a9f33c41824d4d8dee0c126a5d0a70285352604d8e3c9a8f1bdc64b4d45a2b20c126a1c0c51c49350667483e69a7f0e941824c8d8b764842448cc8d112134f62768411095534ee1df8c969a73422c0e74d378dde473c0e74d358f3a0b2c3fb83ea9a6707b46694d31849e0f7c35882cf197e197485e4d2fa4f643743e64d2b8b1e492a694c2530739349e1d981fb0dca0c22654c5bf19510a2e0af828a9a4b01540414d2188463e2268fc3e101823fca68ec6e50619346e85787ac99f71f743e0820d06a233ea68cc2d10f1d34561e481d09a2706e416c90a086530a6c1c1832899c303646704d119e3e3c842638f249a1f3a2c93e8f4c9a174a64680c7bb0f4133fe060827c99f748b41c1829a99ab018c10b4ccf8b96426a026c3db05ae19b466a90ed0e06333c397910d0d521ab4234833f0682160c0269127004a05da679c5bd221533c685683ea99db141c2334ceb8cea0a0a10dc21b00be3fca674c7f519cf42348844ce5841a0d447fb4ca188d21c0c6504ce3963a05545634ce181ae009a2f6c1d90bda05ea66fcb011872052c5ad4cdd85b61b4266dc309061601041024cd992ea25e430f4cd585b61b748794cd385b2009a667c6e50e551ebe88483c90f5d1c3684681d08e171c343854ccd9936002c01c90d1090532fe1588cbf0569331e06285ee998b0efc1dd8b5a99870b141658b8499670ef46594cbf80be456a65cd0ad07d932de2508ea281e703cc71e8f5d01da3a2265ac66d0d8932ce1dd8bd6996303dc71e4caf87be434a656c2db073932ae203840908f532a606181d098f731ec1874ca783b2076c02e80de994b423c1f34ca18b960f8423481d903b61c0402e915e803b00740bd4c9d81ee373a64dc48522ea11ea64cc0590425325e06285bd03a1325617e839c99231a84647c5cb07c21d62385c70b0c3d129e27184a6991b1ffc1f44c858d4202fa641c3d9073932060a281ae98ff05542dc81ce98fb187c3838211067d31ee1cb82888e0f1bf4383861e98f30a843e087f48d9b0b5c3664c77876631da639c4e318e531de0fd8c75849e0a0a639c09f25991aae35586af0c3d31c61e2920e98df0f248874c6d8e6643c2635c3ab23c111b62d6846c98d30ec49414c6789c2129a616c5b925c12eb60758c2c954b16a495d432d8752483208fc11f065919ce39b867285ab079416a4a0587564b72377c5bf0ddd1a2e1e3868a87330ed41cc487d8c7e4b7a427c3b124f121362d3924484f700f413d454f8812153a425c3d310c906f631e81bc900b10244024811808a432a406c3b1250d019e033884e8f17011489d478387a64afa3b3d15925b91bd61f490ad25b91bbe1e6874a8d1716dc8f741958b860652337c5a509ee1792333c3a305960f9a328c5bf211a22140e7831b0e95192e3ad85b10bb5191e1ec82d702c20d8438183408c5f16b42ed462d8d6202fa315d0f7039d17de1a883ec8bdf07448e281028b4316e40a581ce8b3f15a42ef44b78bb611e63cc874a88db158485244698b960f843aa446789121632212c16107b20cf21ccc6e30e790e561d883d325050cde34f83fa860b02740e242cf87be1ac43a942a58b7a1d543a883b90d42425c0e842958dfe458213fc3e10b9602fc3aa86ad22c109f61f0907c83c316d428392c30a85077e31d827d040906f6021841e82af11cc37a408f9d3a3a841108d9880a71a6405b404d803644aa016c133025a28fa015cd01009a00ac3168053005a00a4033804d0056014c01680290c5a017c0478241196a35c426884c91b0e1adc6be408f809a00ac3168053005a00a402f8d3f195213442648d470d6e3502029c0531a8a08ec68740538482023a015c02b18d9013635a802b18da014c0268d47047a355a026c02b009a00b463680530052055c03381df00be13440de41df854a34fa0deccab047a32a2029c71d037a01340168029001618bc103802b18da014c6a5823d044e356469b84b70ca60d8c0ef41bd805601340168c6d0052018c032805d02ae12dc3c181bd09a234fc1138d2a837b32a41138ca680a7014c1cc83950ca60d1c2cd864d0eb20134317802d0052002c103802b18da194c0ab864d0f060e6c1ca82b10ca21c9c333836d24921e2c6b087470bed014e026802d0052002c8c3862f040e006c0f383990b3e06f4182805283bf0e6c1ca805f056a08520dec62f009a00b4014800b040e)))) (q (q (ReplayFast.packedGroup 6 0x150200ec01500394eee16182bb14cd4ee699293b78dee31fa00bc017001605029dac5b902aa074a9d9ca05215a4a0a6a5c3e11a954ec61e083bf16f14cd6099933526494ebe15d824905394eb6408926d2757451425c53a9a3aa4c929d3c13325cf4c5c9924ce385a64e0a66fccdf25ce338a9d2c3e11b320adc0bd47f987761fe29d1ce3d1b7a03a474453a1a326081c31d873ca50b0034942539f801a002c06e539d840e005c30382e2a70307b4011801902ee0d1a34ec69d26631b8439e4d919cb236441178e649a9706dc85a8d4a864f0b4c1d4824907860a843e187c50f3a1ee43f081c704da0bb41935243878a490a961c5bb018e4e0289ac3c70dda4b0c89a922ca3cf0ea48f3513782aa44da7e3d3311f8e071a9cdc6d30e753ffe1178ffea7330f1c9614ca9879632a29cbc3af24354e56369930e85470f5c1515393a3b649b439e539185a64c3a9c7c3a105ed4e3613182f2a7170e841d18b9286471b4c394428f851e0c8a9c4c4ed02094e1e09792a2a46b092415f9234a70b0f141e68c3ca70709241d387ce9aff0b4c1a78d7ea7031a949ae454d8c1e15329bfc34f05ed0cde1db83369a9b353464b4ca586963292966c01f00324b329bec3b707391fe61a587f8a61f0ea49879324a6f7007c00c80da867b0e0c168833d05354de61a78326a3db0f0c8f653778f421e1c8af50c1a1820cb29bac3a902564c5c19653738d2e4c3439e537185be0cfa448c3c11121144628886d0a6df0d3c17952c38b6e4b0a6a7c3a51a9d4db62088530a6d71e7499253698016107a9b3d0ad26494d962db8ceca6c704cc763536186b2453c196535f8afa1c24397535d8912138c26b530f82664c3a9adc13d025a3b1a9acc0df03b94d5e01980b6a6ab0f4c9a9c3af07ed4d4634a873aa69f0eec1e08c3ca67b1e843c3933c85eb0bd43f452f3880e102c9798aa4a69b1ea43ce81bea68b16a49a2534b818a30b29a4c1ef05f14d1e86081bea68b1a6c7e6c6e10e7535b61ed8d6c8d1b16a41fd873f0d1a1a6c7e6534387160d029a0c5070a554cfe060919f87b2467a7e3c2ed05d23f1c1365331874e4cc299ecd1f0201465e0639196a6771f5c3f44887879e1c0c4435339a4961e7a851c03b21454cde1dd8666854f0e74049c2a701254cd63cd879f0f1e1f5c938533384ba1e3a998c79b0f421e3c3dd82e787060b9c136516782c2459a89bc3c70dda44dc345532f84ba0e1a6c4c0691b1118de96381610c6e1092996c3cd192d4cae16e839ca65300f4697c635040d0a8e84688851a6e0e5c697429f85460dfc14f53278e1205a48b48779215d1fe640087f907cd4c961d4813303854c8e3ce87f7263b0eec1f44d2f879a34ba63fc3c518fd4c6e3c78247050d4c663ce81c2a2e701148b953178f3e1f5c179524382aa16e41939243039d4c5698a8bff06ae309a98ac34d06a23022987d0c105ed4c361438283007a464a984c01f002202da87bd0f71ee54bae6ac916185ae0d8c6b544b38dee281212cc6e309660ed46ac921104b238f46ac916125d54c1637b92a8a2c34584980c3d125f94bfe0968d9aa5fb0ed493752fb8dc6478297bc30b00820c22897c2b50562017c89752f38042004c05a4651878e19443cd52f18b7e0f340e752ef879a19423e6c3cd0f9918fe2c18484860f18fc01b8306a5db0eec1f352eb859a0b245d452e7829e05245ba52e58d42030415952e18416051419151578cc6455a448c8910e994b7e0f581e905614b769218322a42f49ec1e685bf242d4b3606e92d48c7f0c1c31f82049ac3160c6b052c38dda1d3a0b7c6a124f505ae0b7816b004d4aee9458063055d4abe1e28c96863f0f1c2df86ef063e073a945c2b5055e19648ad5287876a47ea942c00b01bd45861da8d5922c21b8c2598e3d24220962259cd5901ce1b8c1da83990e7e12cc05d4259813602745db4093812609626a5c5a907f61a346a54cff828a33fa6c0c2d707b23602941c3a307d50cf6105833ca4b31eac925c5510331360e1ec8d82943f287c5118026a36718fc8d983069a6f16fc1e6908d110a34da3e4c3db0f9118fe183863f061548d61e580c70d4a16ec271848924ed320e16b8c829987330c91a8be0a19716e42b290caa12b16ec84a52498cda13cc35e5239813e38f2908c5a9242148d616282bf1751484634a8742a41f4aa4906cd0104e1482e124826ca3df17240ee45458b6a431c41c84d70b1215128f0c58323bf19b439851cf8d4243b28e2c3cb018e4a2a8cfc5c902e607728cbc4e31091461e3b7888ea1733404136507d87a642e27fec2391ff918de83e83408c6318dc31886bca2ef377c6e882391bcd45d63568752a2c71e6c1e5908d1951401e8038dbf1e9a08bc7b9516185860b245c2515f89c644aa8abc65d0e55453e85683e8a277141c315c5b90c5544ae06381009fa319f425347978f2e06726e9cdd31fa248d46fa4dd39ba608bc11d8fbca23b16ec9055119874a443e09681c2a1ef088c7a6416582ca496217fc39705fe0a0a6a5c469017e172c32a8d4a9ecb0b341618be09bbb37dc7ff82211fa90bf61d982fd1ec9374e6e982231bb943ce09692a2a1e3004c012813aa1df0ecc373869d0e790fd61c883f4a1d3005410950e38d2e1afa870c09d038137861128de0a1bb1a9474b46dd8a1a1bec36e8cdca197141c31550af8afa) (ReplayFast.packedGroup 6 0x20160228805235d402e0d480848c4719143114ff18cda11ea7efc66d19553a8e42884cda18e4b0a181c4cd0fdd010602083029cd74b8c4544e1f989e1a945ef4d8f87621cfa43ec6b910fa140427b8e1e90fb21f428084f70176363c735850109ee02ec71e850109ee02ec1148e3a9cd713f428084f7017638f472b82351c7139561338e549caf016401b80829c3f02ec723487d89ee140435b86b90176387c7328233047a395c735887d22fd387e1208e3c9c331d6c92a4e13825a4ce48874e0b877e16cc8814df7818a13a49e44de1876a169c8fd4ddb87aa1d52340c5c507a6076222cc14922160d3c92c442f886a19a4327871b085e004c00580111bc200e4340943b042e456c22c87070d761ae412b919b0c651a06340842f1bc200e438e80451bb511666fb845920da110c8384459888e11648344df79c3e386421f8e129bb73a8c115821f1bb537a67f8906920aa112c8364de1885e10d4340871b1bc200dc6f4943b1fbe08c46fb4de9885e378421a80370e36002c3408de920163f7a6fbd039206210e48154de98c9e437a6f0c64f086a10bc005871b1c1637a486f8df6885f19a421a871b085e50fc830871d1bd237dca1d90151bc240aa80ac453202a089c81c4df7a0aa114c8364de98d02384c6fb90d9044a37a2830c435083a382e7058e1f087a4182705c439088e382a217c71b287e10bc7d2905b88723e1a7f8cff120c210dc8384ff1884210fc82d4fdf9fbe3fc2805c21f0462402c7fd442f8c9e10d42178f94a87f19a421a841ca08f123425d486980aa0202340c71d1eed00c6250803110d21a0281fd047087240fa82dd05b087241a2678ccf120ed50f62b0862ea7ab4f5492a500fa6ce0f9a805d00f0872402a23cc5b108f150ee0338709218950e60e08fe7a18617627efcfe708723f7a353c3b10e79192632486a6a54716b4951916f0bb150de0a483c504e950d61b891e0a8671bdc0e75431865a1bdc2d0542f87624992a16c3df0ea550ae0659096a8530ea40e15427879612da707ce0f08aa112481151b1842a084c30191b0a76b0804101800b0c06456a8b3c36522cd01361b1804c8d3b0edc34e4c8d878a4ed2288c3cb19190b86170851087370e6c015867d071e0a1a3e8c3c30fa11d9e1d58766a84b15b42b78b04a8470f1c5e74ff9874a3fe2a10cdd727e548de2d892370bb5507e1e083bd07762f62a0ec3ab0389506e1dc839ca30f461c83b54198ada158450749d7941e275c50b8d39127545e60f49178a00328145cb4ff9a29e0712091c135024537c66f882211ff137866f09001044e37e26f0c23d1bc1505e2d885b30b5a2ddaa0ac0c32781504e2d885b314bd4e8e1df85a0a23f04940d5501d877e447a70dcbcf17c634e45ef4d15818634526cbc8530bb903d67f485dc81d74e8c0758d9701ea38926fdcdf9087637ea707d029087a40ba6ffcdff206a37cc121901c8c871b94321441980861062321c1fb0c8537be8288dee9c0f16c48814df5874a440a6f7ce071c1e386a6f6cdf51bda10ec6f754118756070a9ead3d5111d11e623c85dca46f48dc428540f857e2eaaa06c2c505962e1a6f1c21d0466378a9f0c1e727c1502e2c18482a8130f046365407872e0b5c65f54059b7a3d841178f4a990706dc64146f587561bd2a01c03f083941ae04a905d874a0712828d05120ba10f483553e183d60a0a707c43b1c1d4146224845520a14f169e282cd27c150068d284b8a7ff2abc2758aa8a1cb15bc52041238a1e048a825d0e5082e1d9431e830c9bff37fc11e823f1c3537fe6ff824120954eee9dd8a9ca7fb423c94153fb9896027455153f98ade158458453f794e229fc15e8aa28087011402153f587922f6217fc3b305fd32c61d582c70ecd1d0e1da92cf0e8512de2d884b681f703ec65853f39f9e3fec1108df2a7e316a425a4dd7a7e2379410e8dd6a7e308cc1138fc2a7df029472153ed9b8a3e5c11d8f3ea7d729345028a58a7d34f9c45582bd11494f9e16582c512a54f965028b28815f02bc01342d98c7646fa091c2d902454f8e1df83eaa7c3293416393c4a1ef43dc79c400d801a002c06d53df89de30fa9eec82f0a514f6e05e8112a41302f408b51778f3a281264ac3b3241103be31c841681d703bc0758d8e81d332548bb8e4301d237128bbc0ed01e2363a7f4c7a7039d32567488e2501ee365a13ac5b304ea073a180c30119293f667ec93db1fd2088c11d9176a7b73f64121822d22ed3fa66ea822f1f7d3f667ec8fe9043e08dc8bb4fe9a00a08847004fd99fb23f141158dd898f731ec7f48223047637927f4cdd7045e3f0a63dcfe91c3608848094043876600fc0218c7aa7a74f3c9e953d982963c8a07dc0fb1c8603d46e240fb81f203ec6c74cb19eba32c46de457b82c615ec2aa53d7843e3cda9ddca79057a29aa7a9c2bf17bd298653093ba99a742d4669839c85270a5c1498f52a7ab20d42ee53d396522ce415f8a54a7774eec5bf82c914ed29861668a60a7a34f4c16693d0a7a7293c1608a54a7a30b0c59c53cfa79e2c8c1628a4ca79f0af41658a4ea79b40dc9e5ce6304d63f3a9e4c5b3077e4f1e2ee87a703a14f1659482c914a94f0e1dd8324a7830f2497a52ab89e213bc5f2522d878648b2798c5b3077e4aaa774cf311be6060c7744a6185820b1c53053bf858a0b2c56553bd8b5a)) (q (ReplayFast.packedGroup 6 0x4c81e82f306ce085c4f0820d1dbe08cc11a8d9f1dc219b4042503d9232480486089c6a04b4cec1794209a4021824009922f011225e410483712402271c0d28025002604e47d4c1f11d813e4635882b498eb1a5c63a4f83875a50ea0d2c1a5252d3dce39087251c013cee1d6943e9e4f0f8495f4f1d9ed641126fdc6e3068b0ed418542f19bf6112422a903c834b069491289fd28be10242be8583145a284c17881a31e3a51241a28005084640947b64345880e3dfc1a28f589e3b102420387210e363c9c2938f1d1ef214fc7c242f1a8be160c509857d145a102420382f108463de2178d45f034a160c509922513fa1024203852705e21c84a2480051e760f946f64f3b9eda36fc2248f72834b0694a2f4dcb887a3722178c409080e372ca328f90834b3e0c17281a50c12004c203857d0b061c945168a131e4e081c29382f11e753e0e1b789c69e4f10242038f271f063e4421d853f1f521c6c7db5465887a3e0a1b5c36b0111517e0248a13024a04cc4e3836f28bd518631683e1194d517e8d7945d80fa06d2a2ad0ad0385513e2c7909aa87f0b5c1af830aa8770f4c93754398cda1b1a7d6c57f120d00162048f95000a10ec7d653cda186177a4b5ca09014a25aa94bc12d123148e6096890ca3174d74898d0c70f3544867d290719f0e148c76b5069928244244cb505b9146442445750598bb617748389418a09b16ac2d885b30b5a50fa824c4ef0bb9410e98e83e90782279a820c5b11c3140fe09694389a87122496947998f32175a655c0491fbe27b22bdc04913da10240098407004219b423d8cab09fe27cc45f80b7013a22fc02489ed0b1e012c4fe8409003610340108e450ade158448089f70af624dc06e8d42a04f102c20392968097409c336804aa04f17ac2d380490812006c010850109ee409c2f388c7141241a42d585c10b8a122450b8a0f01ba24ec39980c5079a325c7498e8f0f5214d43f540b98b4e102c20680b8a04f006c009913100513bf677e90430a4641327f6c5a70b86179205cc1b71fd9012e02490270bd6490427e8501118e13dc5048013004202e44b5804b2471409e8138088a05f08d410e9012a04f0db430886090036004c10383672047456c88d40498092513c21a9225087f006c00980848093115c024843f0ada27f221fc43f289e10d400d80130a02020a6f4c1630aa9112e1e89120887f012422584091bd2012421f943a9bd3101c7bc44578092115c81190271bd140961f28f5a9ed73dac1f28f58a04740948115027886a513c00d80132316020c02484090e3a14042ac9454a04b114421c84091f19408e20484071efe11147bc4de99bd201242048f95080e416a6f4c049081237a47b6840708723daa6f4c3e51bd140468178451204537a62038de908723d626f4c4091eb5115e02484570897102421c844b1f11115e20484071bd2012422b90110026513c21a80490812462c38e85590bd65152808d01107ca408c21f902488af1024203902720a6115c8275027888a10fc82c50118812101c81f843f20793fb62e285a29f3f0f7495f4859882227ca024c0130c1201241038d590409201e42c902c809310247c584070092201c42cd0350876409a403c049080e3e7c42c84350026006ca278083080e201c35d84fb050a398c813945f206d3e7e21a80490036513c7cf88070d764f327cfc40710b340cc21b9026809321647cf86bb00913e7e2038e9f9f3e10ec7be4859880e2164a2e8f9e90b33a7c35c80498026006ca278435010a18442048407009210dc42c8fed043a0da48ad90088093184400d8f3f043a08c4808804920913a7ea27843500361b0c40382851d3d3fb67ee823120813a7e21a8611080e004c00d944f010a020c08484fb1d3e08741189461201201248204e9f9fda134474f5461a8c2099ca31c2651cf95186208896ea8bf12844b7545d887608d47ee516fa2de14aaa2dd325139941460a4814f128d114e828844708ba114c8295459887211147045457875a49e2a2ac56d0ac628b20fcc5c703f1514604e896ea89f101ca279451088e10e46e0545388a23842a28d44f28a2102420384531ef151462048dc2a89f10242038f7d1f1610f46e3544d8812101c336858300fa1202a25c57d229103d62d983c501e941560a58eac9f770f740ed46c9898e3eca314c0c512750ff682a84091f2a511c21c90611f490d1620381a9047e3daa002c4091f2a415421a83fd0036004c21e84391f3a3e946e7842f0e421c9c7dd8fb91eee18a436486b90d76020c04283451f6a3ec408481811e563a6c028831b0a7e0012a24c409080e51247bc84411efd512621b844d1f19511e20484071f0e10dc7ca5445825a3b3a706c4551c19510e0f181e50f9d147628e87eea0c341847ce54418812101c7f8c4ff1fe107e6204840d03f150fe204840d128e07e44a851eb813a47aaa1dc4071ef54ce63cf88310a554b8e1f092fca58716bc2ed51fb87820fa28d7c8d704b2271a838c4dd1fbd41b63d28466a0d3170c85350619a0e17842f190a6a0ab101c7c350398812101c279847c995713cc65543319cea3cfc132903286570cc4195485f80b2217a707c5c50bcd37b67078deca0633a4c74885d51d353b5676a8f1f0a763e4a76ac5390a6e3ca2292c5251d92148476a45258a4a148c7c1502b89923a6280ac5a71b1d) (q (ReplayFast.packedGroup 6 0x6c06e9045004a05dc2048ea50296055444e88f9018a1c0c747853f1d313a962048f1f1d06134406280cb1e4a1ac445749138c52157c40792090b5e023c82288d3128e13a406283bf13fa0742314c08f208a203c9048629209a13740248025003605dc0108ea509e60374489894712821584790c507091233f45b485d892273c8444e89131edf03142b08e929e433c842b493d89e43234c062856f1d253a9650789071d4a24ea314c049101e006c010920901ba40c47ef8629118d203e0478409080e3e44822880f009220dc7f889bd874a26da4cbd3a503b1203e2e78f91101e41142c284ff002600844cb883719b2243405e88e909c24fba4cbc08f0b9e3e4440790450b0a19b430886090036004c66c8205132e1c0c38f915b06ba43da4cbcf91208a173c2c2880f011e0e94204840709fe19b423f80690abe1cac1a48797a21e04b43cb480f9f2241142e7858509fe19b4878808f004a006c392871708d20b3c0bb880f09c2265c41b890c932f20dc3718a1d132e25044de83bd2861203e20484071f123c847b78f971ef63e6c7668119030a203a819c6d319b13e46a2681f9106e023c1d289b7283216bc27285d910a2214c3ce8f91143a281499289731ab2270a7c8c837084620e484685070a821ba423482cf20d23ba62048407091210446ae87ee936f50645078a090b5a13842ec88530f3a0714992896b1ab226da0fcc57d03f13aa640e88569d4f108c2694ea58ad227f49d14ea187be3e4274ed0ff07d136260528e4e996f20dc19b92f2946f13842ee495589fe21b603e8114887f15bc2ec832fa186443a080caa51201023e21f9225011e040427f89ed0092023c08084ff13da10fc2af857d011e16bc197810109f613fc4368409080e27cc4fb84890822141c2118d5d235a1fac37488250ea61a84269486d87aa0f841ed83df13e627b44fb893713a6263c24480cb18e110fe047810109fe173c21f886d009241142c2494b87c20ada436c4ff011227b221fc08f020213fc2e786110c12009400d801310da01240fc89ed120e506421f836706da05ec0a0820722b6375c774486d8e3e16142348a368203023c197810107aa489415b83b123a649e41b6894b0e4a1c7c436873e9297004c30482070c22006c8ad9441010a50646eb903290db163c6ed4217802600849a993da8203040449b83e10b96076423486e9017e1a841f082b713ee023c2d7832f004a006c0a293a508da513441f89ed216e1db421180c109b10406655808f042e07241978409020227dc436944d1a4227b2436c1c9020227dc2af85af065e173c2c2804d0bb2274c428908d18fd085e047832f106e085c4f9440d93fa442210bc1c90812101c655810113ee085ca2689ed08461044827421793ee26c40e480250036004c4808177027e04bc0a58eb4820315f451b408f865e1844304801b002600846c4840b01ba0404206886d042e249c16180c71d4a3a8410689331296081c74e808f0446020c23b8ea6881b006c01080dd018a006c43683d526a61034744486d87aa1ac41678f91056621b41c69278881b0b2416189548203102c2d78021003603746c48937065e04044c786b10c22006c15990ed22b504060628407058644241e487ad211a17bc3c3885100d201c408089ed244640e420689f3196e3aa2911c55f0bb14826012801b0042172c31683e1274a4d62205c021081546be2ec9027a6d6214a6f4c12f08b1362693188be954b1764511d0c3065927f63d385d893c30f6c1b387032686486a4cfc3c928610cbe197942f09d220dc45f48d7829e384a1d6c3ad07aa49ba197c4dd0c12004c23e83d509c213942748a09119a235c486832f12de08144cf89db138e4bf44de49c786aa07c41699374933f24340128013129604e44de812b1f51252e1af9456865f0f5426e84e9119a139450488d7121a16bc1d7935507e625044a589bd065a1e6c846910b2212276c4cb9291049e0b3c2cd832e92970f541d7926e923304ac0cc48d78026008403e9353241111f627089f288af442424480cb09c2425a206c409080e11f435d93068817172ca304209881210342be85c91bd106964e388d7235e115c48c81a50816101c10483a913fa252c1ac899f0fee1e740df8305012a2a9451149c788ae246410489fd138e0d2487889e099b30edc34b873c943f15c49b64a13876e488a4e3c1a5041227f41d281c30f3e154422b8d89123125e60f882c71f9520de27d85a9204d115e012801b0026008450989c7235e0ed46ac926512f2082450f89fd140a20dc22b4a2da64a20dc2964a13875206940e1879d0fee1e7c418820913fa252c22b8357133f08244fe899f07cd115e0d2840b080e513450984570abe15f451685070a561044511869509f64fc24cfc20913fa185c30886090026186c01088d7058a199c4cf8cd9049e0cdc1db8697016e0a1aa1fc66d260d36260d28409080e50ec50984ff0cda11fc6c4847aa87715c499dc07303394a5e2088ec8a08b0adc1f08a378812009400d840d221a171c38081750ab9252e1de83c1077e267c51b862d129540f612487af81961eba770c025002605024f0c35306b227844e38edf85ae37ea104c08924020094009820906e204e2104c0892402271c1b389e105a60dc41044d9f8d2e4a02104c089069208244cf9201138e0ea40d286110036) (ReplayFast.packedGroup 6 0x234c46648f59f422472466c101034a140400d80130042490405e8085022d22be08088f491473efc7e582271ba90ab67fb8223203d05d61f0899681b704040d286a10036004c01080b7055a036c10b83650d62037c85b8175119a22bc82d88a309121eb406585bd249905d608081a50042006c35880df216e170c0258025013a25043e4858102ea276c48681491d490d96514809d11b9036e156836509ba008400980b702020694025801b11a6138c51486b10afe482406d808101d1234e08088b5834a11f62c0804a86cb04040d2804b119a137c23e42ad8202069402583c106ca0ab405c85810aee3784451889d11a650c445a497f80960ff423ec57f118d0ab608081a50096160408081a500960ab448684ed1f590ab6080847d0042004c05b8101034a012c00d857f01022824878923900de0ab46c5447d874a1ccc0d2804b0abe13b4182879b0f3e20c447a857708fa283a47ac1a50afe012a23ec12d0b6e141c1fad29f0fdd0d960108013016e04040d28217055a2334052924111510ab608081a5013a026c920896e842f012c72185e30bc2322485341018d4232dc080897f08fa085c82682ad0042004c05b8ee11eb627ca156cee1117d085e23e897f0b62040465b808f0c2e184415683650eb626c41fa83d30d66035410b43f5996e04044bf85b108fa0ab41b2875b13620ec490d90f11eba23d41b683f51bf53d762af80491fbe32ae2b7890691eb17644288853211a1e74655932511e932ae196892d221626a24d8c9f31956157c4808aa5136240fc6ac80a512c921661e990c886cb11f490342ad88fa25fc3508ee10c22185c04786b306ca0ab406a80c108fa25fc0808cb70d42400c93a860900263d747bd8858a00716c449b89f30f9a122484b4f7b843a08c41b8900290b3081c79f444b8c3618a482743658c22185c04786b308fa25fc0808cb70d42101c08a807d06ca0f447bd8ee10c350d9665b86110c2e023c3598101022611f44bf86a10026008422583650179186e42c89ec86cb045403e801b049e4a2c1b28ee113da15f4024444b996e0404089811500fa112c30d436586ca42ea225c6110c2e023c3598101022a11f44bf86a108123e2422586291dc31d6ca04461b8026008405e447d996e04047709217143a40c43088617011e1acc06a83dd0c3625fc350821708fa0f0491b5217996e485c50ec4e11439485e30d897f020232dc3509031242e0f3491b521789c22502770ccb709d213844664ebda0a213bc4f9461b92fe1d6c0808cb7011e11f491284e123a643c491c861b139a28762728a08939b15e47ef461b93b6243430880250036186c0bd8713143a1bb40a78ebc92ff040465b808f1452488c27086c7011e19b450b80490e4228a400980210732336405e89cd1dc225fc0529216a447023c65b8a290cfa1a5c635897ea42f04cc71852079f3a040608086b7073146b61d7920726a5040608084dd011e1a848d68ee12446214c3ce9216a447101c83885dea42f516c6368375078e070c09989b123a626a28d6c10109ba1a84a0484dd011e2734831d3250f3a214c1f749bda79a0cb2080c6b70d72137465b808f209a0e644de84ff20c601242af90230afa46b42d8875b020226c28d6c91d139a45e62d78aa4a047418c7708409080e408c3ad8a29139a28cc208813308463bfa811c409080e27cc4d88629082204cc77f49bd9dc213743048013004202dc82885af137a408c103828522f227cc4d88965013a04cc1648e2ca2f31d6c51489cd013a04cc1ab8e2e937b414487b875b123a15bc4de50f793e6240486bc09d20d315bc81f50238c22182400d801306d2081c811506393da1d6c50b5051917e1d6c46e504d811e185c30892190d6526f651488dd123a16bc4de5045859207c472850398182485a7ddc0d51f7540c62af8fde9fe302540894fa1825a4a5a4cbc581132d3e5e0968e289f23259450289f299f30254088444b875e33e42254f6f877a0faa7adc09d1c853c8695390628897112c10c90ba9e3f15bc749c12d1e2938162d885b312a1371668d81d0937b027481f492781aa42da489d4490812101c7bd8f8908763e5a47cc12d1d59238e1d28e0a901f0f5463446298c5227da002c407000a3e1a314c42313d9102e2248e0483f310242038f891ef610f46e2408f811e203c31481f9081616bc47188d3128e13a406283bf03a242344289223077e012450788f9287d102e407840a91c718a40fc880f011e006c01080dd11c6244c21a85cf081213942118f89196e140a489c3bf0b5a244c2af8583118e325c27489fc922710242038cb7137a19b423d84dd0b5a3dbc9898f21119923e603482cd0bdd238e40788a30042006c06e808f0c5207e401288f911c643b40bf48e3811e203c010801b01ba228c47c86290812238c4898f1f1d06134479249139266023c40780210036037445188f90c520f8c204891325220b3c2c789271d264a1c496834b1eda1c6466c93c51eb53a4e29c842309a224ec2c18fa0924f1024747853908463a4c2c1893a922724cc308801b124e435c063820d1d0d23e63588ff091c7009400d8013004243b438183690d6245e41a14629901e023c012801b00424114904817701ba18a448988f91146238c7c88ff1924e3a2606382c51d113e4635882cf21da1c7c499835320a23c6a47cd2090042))))) (q (q (q (ReplayFast.packedGroup 6 0x69401080250eb60012024c2cb2505009601280b9034a00840098951077e381400d8a17060651347ef943f11ba137403482cd198d009605c81a5196e28a40098e05003601242b684eb0afa1764519802510a100a61d284e92205004e02580210036082405c81a51152004c65b875b145228cc24484e1074a158428385d910a200943f789b7060633f2009c0b9034a006c10488a912822144442802110a61e7442e87ff08fa386437483c10e9a1ccc1d2861720ee07141f58349024a025401483d902c20d048cc82d107160e5c3f8825f00260a04992895c802718240098206805300843ff83c1074a0fac30b83490e66036c308932500521b8c6fd82d107220e5c3f8829104be13243458cbf1311132666c897288fb008400d945b074a41dc1b783b50dc6049418582d713ce0d44821432f87b205841b091988053270c34589a8804b141c2118ee88043009400d944d00520cbc501801b08fa24dc1e689ed009216040d2857d13ee141c45487330abe008479e92f5099e48da23ec01b005227b4024857d065e16040d288a913ee280c2af8021004a139408390fb0dda21444e98885258e144406a898e86cb0354963432f805227b4024801b011e0d92010c01b00520cbc4f6804900420d962c081a4804300a419789ed0092006c2048013080e008465b857d13e6186c1b28d5912ca02f405286291cd90d96014832f13da023c65b801b009215f4811432f91d20092181c5830035041e2db87330a0e175c428888510721d2418185408097012c00d40b988fa006a025c08f1169009665b8029117e004c01080b713e60274014801b004a004c2038e410c36160c722857b0a464a1c0a08e28803700a4083889d003606940479051196e012c2d8875b1d7a43da025c107003606940478021002632dc05b802502760cbc1b28e288037012c083801b004202e448385e10991241e2d3810701b6102400d90a719ee340c85f84d11945132606e84c8913b22740d2804b20c2244c44e81a5009615fc4834913913a0694083897e920f22740d2810709ce138c504924125e5240632590ff0c2d22760148025002604ec44e8901025a3b5a44ec025002604ec2039071004a004c09d808f113a0cbc76b489d874a041c2d883c10c964404429879d22320b3444e48f59102214a469c0d507ba434a311c6a5246d15d61ee91e288ff430c32543fd9e62450c14b923683f317247dd4107820e10d40148409004a004c203813b03f224040968ec91d96186c21b84fb1d9907e60128013027607e40d2808f020e101c1fe875b106e23d451443fd800a041a0fcc0b903f10cbe096891c83f3041c02485770052009400d817703f224044fb8937029615d447c41f9820e012421a83fd0b4e496c2f089130e4e102400d8013080e02147b581f9089e10dc6e141078052036c012801b020e0694025857f0aee157c4f68907141e141c05c893b02ee0efc0a5862b1e4a1ba47958747142e170c3a8410780521024203808f065e280c4f6899709fe19b423f81070d4a234c4c7410781b610242038f8f1f023e647d381070c46392a4cbc4ff139a00a449b890101b61024012801b02ee27dc0a58d1092df214c4b5c79d223125062ed855f20b1234e06a84c8865f023c4748a17120e0e94469832f0c9523a606d85e2800b511c0024617874a47ea264c4c901b6185a149c0c105250d7e2e590f885330f3c1af429385260a62014c0290c12004c044836d040e1a5c8d645e389fe32d207ac14901e9085e2d89048805300a40d2942f244a25ac10b84dd0036004c03f896f0b5e1764429879d128223a42f1903e92df157ca1f88d292d700a40d282170b5e13ec073922509ba25ac2ec88530f3a206c4a088e91cd625bc552848912ba0e64208920492d700a40d2821709fe489446949418756281491c81c2921b0eac88748d38abe0124655435f86be4662466c3cd0b4121866ba82210476405a08fc11f07390ab643082ad046208d410e9004855b0ab410f8ffc915f19b439748a98b6216b4519475387aa1d4a083c1070991185e30b8f9909a23a42264c0db0c2e131c2648e968a7b3e542638fb4842f50bc01481a50a7a287410b445b89661f3210bc029034a14f422d88a9042e0122454c013004202f404780db0c12285c4b58e611cee39ec3a38e790e3a39a410282311e7d178ea2888a880631894018453d8cda116e06d86c4805300a402585e30a79112e220845b1c0500a6025844b0bc21404010801309ee02dc014461781b610247c48e8f09963e3a225c0db0896012a2bac04b004a004c2c0813a8a7b036c225c6c5042f1c9c04441759e7e378c6f840db996e036a080c233043a08d46f340db81b6185c30883b123ea45ac35940db8202069402580130042036c4f98175016e22fc04e821709da15fc4f6417581b604040d2844b0d62263c0ba893722121ea43ce88cc82eb170c0258025003605d2225c0db115e24dc50189f30896234c1e685bf0e6604040d2804b0d421e6c3d2908d110a073c3a784df091227b42c685750a7a27da225ca03115e24dc1e685bf020206944f9804b0d42234c3cd908d110a431c0e7874f089615d424484d30a7e27da469c101034a23369208f90889704040d28501009610242038577089522be08081a50c2e18448f286b281b722bc06d4029803600a485348af915e) (ReplayFast.packedGroup 6 0x47dc92288c88a7f00d42d3924523ee26fc29f88c9945e0ea42d391f70bce16ac2f59245079a494427b88c88a7f169c8fb8e0f248a184c30e8713004600640bf90d11daa3e2c7d1853f1e4500d600c85a723ee184c2f390d10b3617ac9228e0f19a626fc0f580230c3a07b40f38943129a00d41ce83b7123e33dc1b4892f02fe1c4c0f886ed1e5a3f9267bc9bf19a60044011814126c500d64a1801100460e2439f8741028204cc67b8369035e06d477a8ef9067600d429b8efc99ef25344a1861303d218740f3892f19ee1c4c37687231dba3c5c1118ee2939f0d341ab89ce99a7494466985ea99ef004400c802302fe05040d74cd383d2079c6dc8019002213f404148c999a62324670cd472649334e6a6848911b2233c99287330a0e4452655c16922d126fe65583490b4e47dc92289c90b4e179c2e285eb0b5626fa663c489234126fe66389bf0a0e24a41e687330022008c0a081af028a073c3d8846709ee26e2663c0110032008c4788177027e4502655c019004632ac4788cb9125248a44df8177029615947914cb98b4e383a655c5a71956383c4944cab8b4e184c00c80230c3a07248fb9245137e32ac4e48369134a1c4c0bf86ed02aa3ca2655c5a70c2600648fb89bf21a23db4211913f13651dde3e7877698fb0ea49b0407f81ce01fc63e8cb906ce258c1668caa9973331c6694c7d99720b24519ca3318f9334e0f481e71c7238ec10f8e3e9973039c65c4cc78022007c05a4cb9859232aa65bc6b10561322623b8f4504ca3d8a23bc26b04d23cda07dc38924c901fe23b80e700fe0b246558c7c80ff025407381e9002207ac00c81e7223631f465582cd058632244b1895307b2459c158807f0d7203ea655c1e91e96079c79b81e92236004400c82211b7a452c03f8f2f1ebe069c651cf590a463b12644c0e7059a0b0c4b1895307a24b3263ec1e903ce28b679c8f4d043a3d5a23bc0e703d2004400c81ed03ce0d246dc807f084a039c008801903ce07a46dc8083012a007c51680e7002200640f381e91b72020c00f821f04723d4423b8f4f01da03747434a3383d2079c9eb8f4a945b3cd41168f4308ee3cfc06e8fda9453026c4724a1d85a64de23abc687143a1d5c2c785990e820e3433d4a1d87120e4c3a085930cf5285e1a59390941f0d5c1f347598d621d620c1c1831b6a3ccc0c78eb48307060c6d481891ded060e0c281831bf9282615a889d055d280e2708a5893ef096455349f3a8b2380a4f6c57b05aa193423d40b7856a4b7c4544015802a002c05b47818f02073a4f3c2d706c20c2a2c4c12d038210443d0879f103a20c425285890a55276e1de82bd276521961ee886493af462c182468999ce1e6a12bc2570d11274e64b84e91aa5273627885de9387052c2b48274936f0b1489541d587ba03540ea40ff8912138c3c3881d0eda03fc25284d500d2103c21084809203104425447a7a65a1e9c137450f92021d52002c0cd000905b6287816d0aad1d262b4862e89831ccc26084c70fd622243a4405780ae003c88b49b18136483a4d4c3a5132f026c69a941c928f1d6c4a343ed849e434c15790b307da0a024c9c5c31bb5263e1d294550c2d26263528c6c92ff423483a49738cfa4a024b2c3bf24b2073a4aec5c30b4e1d54480875692a350ac8844947878212da4a0c133145924ee0a590ca926f193c367857a92671cfc2c785950eaa42d414a492d8baa3d0248ec70902d242ba489c12b13651836306836305ae183c30187f0920f0b2c65c92a8920319543a08675028523a63818194862b018421642d58cea195c2bd40fd81fa41e40e2411b82360c5416a878d02b123762d284f90bd1231e2d98fe90bb1001600290908e8700143a148bf800a34ca45ac00519a505ae002816a85170014145468d800a1a32454c00519c109fe002827e8e1700143854295800a0a5244ec005261520de00292568fe3001463e46ab800a1aaa383c0050e0d05c600281708c530014968461f800a4b6230dc005259d1846002924e8c1300148934143800a050a2bdc0050c3d009e00280268993171c38087508213042469244bf806e081a24fcb7b01962c9223ec34b263910269c187f684df13a41f741c1825a0702057c1f104dd02ae00280ab015d101e78d8dbf03063b1a0d2d3f903490fb6002863b26150c0e35d873c85230a441818e75093639c2181c49f0942415a148d06f1cfa127482f41a5989a159458541a18ade2b6a06dd40501b637241138f5081b709041148dba81733b0c1148ed0811f0d5c16383ec80972bd4a1e8af6800b02e40d2808f00090096288908b221100861b0919080370d241514013859a0fb2002c01b01b6012c42887f50f3600140108025078202e40d2875b002638141d281c50bba0fac07c88c7106e2872025c005004200941e080b9034a1d6c0098e0500361024846888520821d34374804b03a241d40a290af074a068450789d70a760da488082970546264a104d0770c2e049425f41a18036036e2c180b9034a0084012875b002638142038fdf09ba1774429879d1f4a3e1c29190768097221402580130036001449d8583004202e40d28025110a41043748409215e19b4a1f81a10e5d012e05c81a50026001449d801b0b060084012875b1c0a41644a388530ac21a2c3ce8901126641dc9928349024a3b7c49640058172)) (q (ReplayFast.packedGroup 6 0x221a63ac851211a4d2a287c50f21f11ece1ea82b6800b1ecc00290b6945f3a742ed498183da07a464f491f99ce2142079c3b701e5233e0588d5683d707ac467869703d50e761ef839c83d707a4149896319920b044528953122614fc48f897b074a07ac4c083d706a2257a4c0c98125d107ae0f481eb05620abc3509038852f1f3414b927a93431a947da499b85a644da4c5c1e903ce228c10e82331bbd26162b0913a92db0efc6528c7e8b371b4c50b428986960b4c9c740f38d2e4f8205ac79d10a609ba029c3a5026633c2014c053006a039c00881e7003e00a403f80b501e60a245178e3d03ce039c008801f016a28bc71c853f0b360b2c1338c6b13e1166e4b6896312f613bc69f875b0b624ac2144c0530052079c03f8cc9051114fe0f481eb19690a260f3802900fe1a5401a805301e607a40f582891912258c1d284e919a632d44bd428981ce004400f81e7005201fc05a8e3c81e7039c008801f016a27e44ba80838596352203fc3b718e900a6073859b0106014c01a828900fe03cc06090b70a7e16bc063898b130a26849f383bb0eb600a229fc0c71335087e1a5876681e70a2404180e70032007c0798a2f01be3892079c28901ce1864309801903ce007c34a80df1d2a42dc7428e2504d61acc4bd90dd12a5020e0738011003e14fc073937b00a6004400c821f051228bc07980eb09e6020a144c1eb03ce0edc34b8288843f039c9bd81e903ce38ec7128e39043e4f4471e421f8186262c1df83a5059a087c8ac81c480a7039c02982929977027465d4d15874a33c2688c2c51975340e15f8cfd818e212267bc56d13d1334e1e08cd2939f0ea418249a5939e26b41a889a499a71d6c7034cc9859a0b244b140359bc200d265dc9bf0186346a65bc369264d32d61ef8cb6993f4e041b4833e99031e744298748945f026c04e896c94531c7c38b830c84c71fd43fb878f0f3a098ca0e4a258b864a424c0c7f5211a22144c044779912392423b8e3904ce38f2505c5b32215278e15e83e693930e948a7911893031f34972927a92cb1e6c50249438b524d4249ec2bd0ecd244e0f481eb07ba244a497c5b10e9924a62b785da92471dbc99748ed8ffa20d41374293a40224f41e883cf07a60a4c48f8929125e0bac4914293927a0f441e783d5052627244bd89e313420bae0f481e7057608340f88fbc85270bac49e83d10526254c91283cf07a226144c088ed0292250c3d492f092870f3c1e88985069e0b4c1d387d502560bda149c2930f3a24f41e78a0b244a1e7449e83b91286259448688f094174c944d249ff85761f42149c93d077216fc3d481d107a20f5430c861303d21acc14949d983e20aec7ea49bf8b6634524dcc1491e5526ce4448510932b0aac8f442eb8da6004400f893d07121cfc2d480bd004605041e883cf07aa0f4c1dc894305d627244f189a1144a0e9c169824923d20294099879b190e1e3a175c023002205041758929134a26e4052941d0f3642349128d7d11e125ce169824905550bae1d3873303ce25cc4c289d9049247a405281330f360bac7154973874e1ccc0f382d312ca26549928133014a1e6c71593331c59259616983a70e662566124878f129b1e6c9924943927a0f3c1ea83d312f6256448f895f264a1e6c8468d7d244a239249ec1eb03da0ec41ce859512e600aa489c0d5055d243e8c18fc29213228c481cdeb04423fda46fc4fb022d233e1db93e09193141c4a0486f8ade511230ecf151e261d1c7884053875e00440f581e7003e014c9f0451383d207b4437443d99024bc2218c6ed248504fe27e8cb481bb1bb450e40358c26182c00880190046187401a855f0b0215dc2bf8513083a10c406e843d119e243c4788011004604fc2d381330846332477f88c9082217a448485990d2a4fc2467c0350b0215dc2bf80dd0abe10f43058011083a18740118513027e169c09680190c2610c446748c98c32007c46448cf8c32007c7648ecb197610dc76688c98bc2476221ec011004604fc0f389b31206282c0978507087a0ea44a08ec105de1e5a44fc5b90296259221ec90313660044011813f025e07a40f38ec104423b0a06ec035002215fc0118581027e006404080dd1206244c461806d1b35037601a8581004615fc00880190102184c2bb84310c16107409f81e701ba23c4099843c81bb079c06e812f087b227c765843d1d91227e6d38da51b3a10ec6d687270e42368c1778dae81bb22c403792fe806b26fc0088023006a04e444f83a9026648ac06e88c91d9d03762cd81330392006400f8899264a1e6c84680dd119e03141db8a291c45232688785650f36423446448cf83d607b40628c97193e506a464c5a723ee4914467932d145d227e46485a70bce1714915889e9193008c0088035027226fc2d388c91c1e237a464c8c90b4e250c04e8e0f1279250e09580e70b3638a2464c0e70b36169c19b8e0f11be247c095809b1c51166e008801f0a7f02d419b9308806b169c7078cd303d607b492285e70b3600d429f836907e223244a183d724a20e7445d83b700fd250e4ff86190c26006400f898b0d66039435280cb1d55232601a83bf137e0e842d38e0f19a614fc1b488c9003247dc30985e721a216ac2cd81eb03da007c7b88f6d0a7214dc78d81cf1eea423419d87f524a20e741f380dd076e4b549f448c98b4e) (q (ReplayFast.packedGroup 6 0x2ae00880aa844b00443a1416b802205aa0f6c011051507ae008868c83d3004445441e7802209fa0efc0110e1506a60088294834f004441b417180221fc20a1c0110d5504ee0088706827300440b840f3802218a2042c0110c3d0156008861a808b004430840358022050a014c0110af5009e008802680470e2c39c86d0803f2bec56782bd15bd0066352903c8023007c079829303d2004400c81ed03ce008c0428233005206a40d182ad0e360d0c4d28a2c8053008c0798293008a00d44fc8019003e00440428cf70c1610744b181ed046626b40f889e9005222ec0f481e71f9e3f0c7ee822508223f5c09d89f0808b01140798035027228ca022c0f3006a04e400f860b002201140d381a900aa01f409d841b02ff328c7af413b8b521a5427d823f0d8d0156079803502720152022c045003d04e616381ea808b00640088085004719b416c401f81e60a4c01481e903ce05fc00f88bb11320bf41ae8dd3008a00d4336872711aa230c2b98230803f05fc0798293006a08a400f813b11fa004401181e7135a07c409c812b1d81007e079817f006a08a40f481e7058e374c33681df003e245450880731b79077e0f68d6b008a0d741ab88f0803f079c0f48dd31bba03cc0bf80350452004400f8727046217540ba84fb0d7602f40ef423183d2079c9f94229852607a40f3896312ea07ac4728dd306ba19b402289670e4e01cc2b98df282ff03cc14981e903ce08a46ee803502fe258c4ba875b12f614fc1188953213e257a0bfc1e903ce08a46ee80f3052600a40f6817f117623543ad88d90a7e08c411988ab116e0bac458417f83ce07a41148dd302fe08f435d81de847b045c0bfc01103ce07a41148dd30cda182c20e81ed01e608cc30c86130032008c00f80bd028216a434a926509f612d439d86c3071216742cc87210e2a1c8c86f91510aa6144c0d8891302fd08a6079803503d60b1c079829303d207b40f389f9046626b40f8823d044a089c114898b08c6376211ec1e903ce374411e824113163f14231c7270cda33dc6eb41eb8526258c0f5897505821d6c4a9853f12f50bf614988bb058e229216cc1e903ce446a0efc1e708ed04ee07988fd0022008c00f83b524ca04ec05e81df1f2d0aa613183e684f7171413c423187b608c213cc5a724b508fe391873a84670dbc6b54231a21a1c0c6cc8980845f0e844b6422b86ae32c210cc0a51a1628120efc963014a27c20abc8611aea3f241178ff48213171427b85e880bf032c712405987ba4df202ac029074a0d241b4836f116e22c41dd900e808b07a40f388a31316240a01bc6c50cea1b1a018cf6700aa3eac0228f85006211546e6843b1f26016c2288fa3086a08c2018c0370062373201bc05500be3eaa018c0551f5608cc0188faf04563d5402c81091f6601547d58d050c7600dc16c8f67040e46040ef8279047e197c7ba8f9305fa0cac2688c9905523a62084cf6700aa3eac6828241045208d411f8dcd1eaa3d1c7ba803703be0862018c0551f5601147c28f67048208a411a823f1b9a3d547a38f75021239345d680311d32216c7d9410987f23edc08480451f0a341413d82191f66118c7c9846b02ad118e08480451f0a131c7cd847502ad042602a8fab0212017c6e6410980aa3eac084823384663d1a084c22b1eaa016402a8fab008a00dc7b3823f02123dd47d183f910be1492118c235021200dc7a3422b80aa3eac1148f6682af14847d140578346015a02ac1571eaa01541158dcd097e35648e0422b84563dd40228f8508c6148411844639b5e08ae0ab822a84631c8c7db415782ae01147c287270e463e8c2908fb682af08c40ab8dcc846334148c48f471eea08c47b34233846a3d9a115c22b1ea9055e7ba823d1ecd017e1208f6680ab36d47a340459ece01547d580451d3208cc2318f9300be11c47cd82291eaa216c3644109847e055a02fc05f0211118e119805f08de3d1a119c4631b99017e02a82351f55011602a8fab008a08d47a340458c82011468284631b9a08cc02c880500be4602119c05504663eaa237c6410ab5118e02a82411f5508ce1148f5480bf3e4c32c805e80ab3d9c02a8f9308c6439c7aa821d021346947a3405580aa3a6411981091f3508ce02a902a82131ae402fc4d11f650156084805500be37347aa82271ecd055e8058f7482133d9c0848f4702ae37346829185044e3d520abc473234904267b381571f3611bc1198dcd007204220abcdb51eaa3d9c1198dcd02ae216c3648f929b5f36bc7ba4db5843a3d9a6d7c7271f4536a637e82df068110be396842f0e61369e27b85ea9aff003c005817a9aaf046418d818502b106e60dc86110735083e1eb92d5041d3206640832c9aa7093c7504d51a2e612e21f6c125038d083e1eb824f055e083c1db83ed0c2206e499543ed876e0f5c127839b21d60fb26a3c3a5220134d61b78dfa9a670d2c4c74d25874a1fd43fb908d0f3a41d40c381c299cf0f0c6734d0389d2340a223c44728b132ae2268e0c98df16cc637493783da24da3acc369195505b62e4816c8c6b0f7c3ac44bf8c6a12fa67dc3ab266933c61d58fc68bdb01742f6433d86fa0cf2194c3c306511fc61eb87f099cf0b0467d441981de10623fcc391280d0dde1d087f885cf0ddc1734cc9813e354265ac3cb2129327e1e28d7e99130da49af488786ce) (ReplayFast.packedGroup 6 0x18ec3bb852b0a520514376812502661b4c34089311e7624aa22fc5b70e6611bc41d805b227e24e434081450c76184c2b289d5243e241214cc2fd0b6e1ccc23787a911321e6c02d913f079a168414c890518fe4c944ea926913690a661e682fd0b6e1ccc23787a90b4222644168813032a016c1ff84050802158c22f863b0eee14ac034814502aa1ba4092829906e206aa17ec733032a016c9148401080616ec237882509aa134c06086a10d4a26641e890d523e9065626e913f032a118c50a9229227e28342db82fc88c748cc02d419589ba016c2d387e7032a137ca178a26832b13742d385e90b8a06542f485ab05fb17ac2af925f0e66016c17e877701020f3c1b3921b0dd205149a142fd8e660ffc2028403108a1ddc41886ed0a5604b447b419589ba016c91489450cde065214cc05b11ee04cc14c88f2832b497c488405ba452016c89f84050802100c4f589f50ac60bf447f819514021ccc2db8463126a487c4e886ed10f5118e02d82fd11fe139c91489f5032a28042db8733227e27ac2b183ff080a100420187eb0c76226440a846289cf016c17e88ff227e27ac273868c88c705140aa882d08be2744295806906d2447a0cac05b08c624d494784dd245227d489f89eb0ac60654065898d07be4a4c8dc84f98d421ba441e4195a452016c4fa8463126a16e494784dd227e27ac2b184050802100c26a8c71104e27443b588ab0329118e02d928f09ba48a44fa913f13d6158c200840322aa42dc0f0c1450182078217ec05b245227d409683ff227e27ac2b184050a5620b444c8a011066205c0c0928f109a137445288bd11d2378423184f913a226bc09e82fd069e3bca44cc40508061ccc2db87ee907b101420084030b6a134c96085408eef101420088a88d1b494445e466f879a16fc39984050806163430887a502920cb44ee9085138118ee39985b70101186e1e487f08af7101420084030c3603142de83810af5187e93d853f89961f32040c405080218ea02dc05b24a2016c040853f0d5518660aa8c7f21ea150a2e1c695268a45fc2d2c6c30ad71b6c0a14109a32223ca040c05b0102242c27c85a5080a100c92e810911ba246c47085ab0e661fbc3f5879b0f52417495287cc8a7f157c915405b8102016c2af83110b021aac4854311a27e038e27b85a50d2a4d142f485991a56500c9f8403f807e038a02dc05b1b4e0c4229dc611083714ec3774311810244fc5038a1b0ac6106a02dc05b01021704188866f119624fc2d385e509ba230a188c5c1227e19bc4858e0f02c616442ab85550622427202dc05b0b8a020489f866f0eee281a02dc081227e016c46288cb114219bc2e0853f11a1016e040913f00b6369c503405b8302020489f806f09ce230c49f84f70cde016c2e0856b1289016e1ff84011c2a419402d905688370ffc2008f8b1efa10ac21686030016106a040c68d0c32252c30c85c32522020489f861e8d1b18642e19291010244fc41e861fa4561a3430f88b7114222b426f87f0907b1864040913f08d21ba490a922b1132101420084030d1a158c2da85411ade20f2346c68d11892266468861f14191b2644c89388c3302042f58619227e140445146198c3202042f54619810232e426e8733227e490428085bb0d92235445384050806186246ac3c10c3514fe2b5853e9147228c50a48c3877e186a188c65b0621197e39984050806197a45dc5a70bcd228e30f88da90b745242aa870506211b2636489388c37031430d46c98c3e2282040c08110b6157c2e192910b02378445182790d9122de1de83bf1249228e89f861f120a228c4c889b5057a22c61de883691571ba42a048a988de46aa30fc4ed0c3d22961ff840100de117a2add1950a550206040855b114a15dc2c0855f0e6610142018a050d921e6c13d87ef0b6e2512452c5810abe1b24920827b1241156e2c0855f0ab6187a451d13f248225a22add13f09da1aac48240818e6616fc20284030fde1e6c41685810ab6490450288e680b700e402d808091331fc44c8453f8b7214fc87a93a290c31ccc20284030b6e47e4345485f82c6283242dc55f0b021aac48d4837874a0d64402d15906591fc6065861a8eef15c4355474386a6272238fc70912611c2e2bf92448e0f1b4c4a046ab87fe101435546c987fe101444d86ab825a4ce488c468d89c6187a32fc5110b7647e231dc46f1076150a314c5a50211187e1ff840323d634fa30dc401080616f486d81d08c3344545024613880a100437685488c231014201858d0f62073a306c2c51a9d182e1df85ff0bf622243d487f70dde073c8b292e88b3b0e946a640ed880a100c2c687b10f4a074407681c48af7472c421455b8abe0ffc202812d0a5514fe20284010296150a292c6d32029144e1da86e31abd143e2d787fd098f20d42ec44bfa05e243a25ac3c10e6609241d18776852f42344428296868b0b5c1a24217842e11de86189ce88eb093c9864473865a3fcc50e446f880610143f5446b8cda13cc24244638b4e1c9438f873f071246e21a1cb870eb62dfa17ec5a7095a3f3420b42eb879613a44c442d9869e0b4c9ca42d58746334a14ac6970d8509fe1ea83b10b5209fa149c9f718210a2e2c08e0e837304cc0968af0802300440dc427f8022143a002c011000908fe00882d4847b00444f6423180222572114c0110c19)))) (q (q (ReplayFast.packedGroup 6 0x1fbc41683ff0a4a14a409686d319b21524912890a8a93281491288e6853302041c2851314021ccc2d8829913ea21142a487770dda27422a4c403080a1fbc416879b07fe14949928529024a04b44d786d311fe0ed44f34299880610143f7879b05321494992812d135e1fc447f42998a2622a499287f1135d020628985af0f5e0c4c1c28299010215241c086c88a930e143a287af06260a643ae889310d6144c2fe854911ca212c419892a8bfb19043d488e50f3a1f222a4c5130bfa156c63f85490baa1eb430d876d0c921e42040c405080616343d880810f660adc49a83df1131020620184050b1a1ec43208c7f126a489428988e11142053c0404641928a27d4885922512210a662008403129611a405f862d03ce1bfc350821b0cd209f4320846f104a0a62320c3ff080235746b986411a5a088c68b427da1a210cc030827c8a93144c2d68405080215223d7c3850f5d1f2699289c08f5f144c27c89d10f6623944ee88cb134d13e638187c90b2e117c8a390ed0d5a1aa40798fcd0051117e16f9320870b144c3ad838507760ef41df845f07760ef41df84f9126218b44c344f99b321c0c16788b688bf253c4d189e50952467c35580d91236322498f891c870b144c3ad83a5080a100c35584f90f5e246c3f889cb10664c9409985d10ada1e6c3cf8a150fde1f5c418866d070a231464486d313ca33641a5845e8fe315f436e83990dc60dbc07987050e591ebe27c86c9856e0f7c1c4894b0e02144c47292650f5e20cc992855f0baa15b43cf86c9106219b419188c48f5f144c4958983137613843f844f98a261d6c35584a909f21ebc46c88d512e24c9466c879f0da620c446248d58f5e158428947af91ca144c34085ad1066256c509869d0b1e079c3e4892b0ab6269a340c833138113e647288d511b2270447285130b5a1a0427c8469059e24ac4c1855b04920af44d391cf0f5d13e628983ff080a100437486f90dfe4ef4079883b09f21cea340c5130b5a1014200858f0b521f244dd89a7140a156c3cd8681125523969438399076a1b8c2c8858f0d1e1a1c49981a907221b443a886ad01e5236628988a30a2615842b689c1141a0dbc97d48d58a262354488932510661e7c2b68831141a2314369894323c2286c1a48cb091ab144c465c56110674c94099879f106220ca254c513080a28c42b088d512fa12a451385a90d2a4a1c465873a91ab101466c8d5911971b4c4a089ca89530ffc20180a5140a1e843cf881d106212a4419867d02660e644e547078e0a1bec01446ab8a2615bc35545b989f6044a289c70700b6144c51a873307fe101420185b914421fbc3cd8819105a232c4e283991ab219f44bb80a50951232e02d91e912ee336436988c48b73016c2898a350e0e1ccc20284030b521a54943873b138a1b4c3f785b88e0f016c28985bb146916e641688c48a27016c2dc89fb07aa235451585130aca31a448b451380b616e44fd83d525fa016c28989df11aa28ac4e2932527721e6c46c89488a27016c2dc89fb076210142898d5f0e0e27122dcc05b11ca25241df88d5145616e447e89df0a262714992879b211a073c88488cb133923f647e805b11aa28ac47289490b724ee42ad89c50abe1594371872d06de245a47ec05b11aa28ac47289490b72101420086e90e0615244ef48e580b6366423489df0df21bfc1dd88e5144218b40f380f3133a1a741cc8977138a23c615e821e91cb016c6cc89df017e11a42d49345250e06a44e2867511bb4e6c50b48d98b6a10142008403218e20e42a1814504fa150406086e91922136a46ac7010b8e016c3aa838907aa0f7c4fd899d11aa016c39f85a914421cf402d867d043233644bb48d580b61c042e3875507aa27ec88689df0da6285c37189c491a31aa43ab460d877a1832465c3df00b60adc515815524c2277a462c3ff080a04cc29748c38b9204e40ee454982aa31fc87a8548915b1ba46ed48a38ade228a455c56d127122a62b788fe914f0ffc202852e914b15bc48d87b31147158448848a191c215a44a2400587c2001244cd109131918460038003080a100c1df87ef0c221fd40ac831b07d121ee2b08a3090f307b40ec453b880a100c8fc83cd0a75212e2b08944908b15844fa460b880a100c3f5860a8a7f14fc3a6483d89f60442419c3ff080a14aa40bc3ff080a45bc2ed4815877628ba409c405080616cc79e47918802100c2d784d28c6b1c042e3863508d2249213fc5c704fd1a3635684c88d0320e49de86e908d119be3c888790de118ee37483710b0622ba30cc4e10bb1184e06880cd004d156e20284010c3114961ff84050806156a27cc6d327b9139e06892bc88c7101420185db08c621441bd87ee89ab0ffc20284031ad23cf2231c405080628bc1c08f3c88bf0bcc0f8897c868b0d8c1a242fd8eb60fa214ccd1f09b506562198f9480b70a6402d9229032a48cc51841e1826614aa0cac299032a16e40f0846305fa117c0a5891a88bf016c14c819503c2118c2dc82fd02aa0fc44f242fd80b60ffc20284010a8620ec41785250a51078602d913f0ac6159450a8905251223a44da93b913a9065602d913f032a24e40f08565244a24120cac299032a016c2b182fd03c3065402d84010806212c0f0868085fb253c87e84f913250a6602d83ff080a1ccc17e85b7113220b414c845f0ac6) (ReplayFast.packedGroup 6 0x3ec46358695155510061df92831c161fd4265870c87ff09a48978e4e870f0efc15e93fd22110c7e5369265021109fe536810f24662ac42d99233156250bc555827d940a08268618a3683ff47d453d41b183920a34065819581c23a6a087cab3021e009453d411b879a1ccc8468885063e1e3a087cab3021e2a2490c8a9f02664c944c7879b06920d2c08d410f9ab2043a08dc2a31529043e53683b50dc64844084caab01763622078d08d01db221429f4081879a3fe4328905c800f160442640038cb609f2000c0010212001c50086ab1236144c2d78405080612a43f889cb264a000c3cd407583fe3472000c00122aa01d423440038a921fba000c0010a26000c42580ed021200044a78007126a0e940408635221a0ef42fe40ed821200044a780810a261ff441a85af146e24fc9328389056d000e000800301da2512001c001000e24d408480810a2617fc00184050bf610042d6862f08c6214442988390f3a150c9de9077063619bc33040ed800220cc49583b50102144c9618001000e24d4084894f221a24c41dd883312560e9404083ff080a214c42e879d105e1ffc83b852907d20494369834906160e4415b4075810210040ca4007a44a001a02dc20d2019001e28985af00ea001c040851300b6101420084031e7a13546c28d7b08c21ecc2c24075800e04240408513123604b42d788168003144c04080011a12204a000c08108023e5404083ff1f0e144c2d980810a9211bc42985dd09ba100c202858d0f6210f408d846500020dd41d281d10182373c07881150411001e08488a50a25000608d84650a2616cc040854908de214c2ee84dd080610142c687a50ffe1ec40e281c3012a00041df80ed0361000628985b3080610142a4858d0f4a071404a81c30236119421a808108de214c2ee84dd0f6210f429980010a2616cc040854908de214c2ee843d193a0822000c0e7021e144c2d98081000e000c00080c103a207346e783c5030e1dec03a420984121ecc45e41b1824a157c28985b301020efc1f4907503a20d240c98145018206c4088889a8237144c2d98403080a15242c687a50ffe1ec43f6843d0a6602042ff80030af6156c1d58a05038609fca0e83bf07d241d42fa819304be0e1c174811a84ff144c2b68109142a27ac13f8a068beb02049f1457b876e0cdc20b80ef0c7a1cf22adc5130ada25a2104c1090412236a21ec0811a1217d421e85130b66020420284030b1a1ffc2ad83bf07d20d5c46c455b8a2610f42ad857b114517d621e85130ab6228c1d2857b901e21122adc10910f6144a2a4c0811a1110f62898081102616cc2ed88530f3a20bc4288839021217fc20285fb080210f42ad93bd0de221cc43893250bfe0ffc20285f50db214a221ec0810a2610043409287073213546bd8d8508c212c2104c51309d215ea084c081080a100c28992d3111216c42a487a5087a04940e183750e961ba4104810906e21ccc79e855f0fde20b439686d3114d10f6104810906e2144c2d88081080a100c96987331e7a157c3d483950c1610f4455460b841204241ca860b080a100c28992d31112020439985b11e7a1ba4377874b10960f1c38f460b841204241b88513080a100c04087330b623cf42af88ae8213020420284030a264b4c44485b102121d2c374860b04121ccc79e855f0a921e94992856d11e624141b688ae8213182c10485490f4a144c202840301021ccc2d88f3d079a0f2c1e388e111de23dc1b388a3264a05cc38481088c17144c202840301021ccc2d8856f1e79082628985b10102101420187331e7a082445485130b620204202840325a6214c2ee84dd0e663cf42af87f711120e941e0904107d21d3437483490a771a84292c72d0e5e1b0c36d83858cc603ca104c181041214941c28513080a100c96988892082020439985b11e7a0e9429d86110f26182a1c2c385080a100c28992d301020f043fb83a50bfb0fa41a889308a4b144c2d88081080a100c96988530bba1ea4444861f12690e1628985b10102101420192d30e663cf43d48385028a05a483a884a870b1014201851325a602042d883c10a921e9483b81250fee0e941f483490e663cf42af81ae8413144c202840301021ccc2d88f3d0abe15243d292d30fee14940b085fd03aa082404083848bfb14941ec81610a260204202840325a6214c2fe826f117917f628985b10102101420192d310a617742a487a50fee22241d283c120820fa482e83eb0dd20d2407c9199264a22ca292c5130102101420192d310a61fdc292826f117a22e41d283c106a20fa2292c5130b620204202840325a6214c2ee84dd0cbe1394292898713aa035443645258a2616c4040840508064b4c42985dd09ca197c4308525131a07e44fa45258a26020443083c7080a100c39985b11e7a157c2a487a525a61fdc1d283e920ee0d24092945d10be06ba1c2c65f13190a660ef914681030a6404085250f4a15243cf8831070a144c2ff83ff080a17d43ae84a9112a21c42fe89cb0db21fc445285288bfb144c41988c50ada2294369943514291526289840508061ccc2d8858c8a4b0204992852513960e6494385a9144e281434b897c8a4b144c20184050b621ccc3f78819264a0a641ff942f0a4a175446c856f0a92128c33e8399244a23ca2a4c90b0fe226ea292d42f0a26100c20285b10e66)) (q (ReplayFast.packedGroup 6 0x13a4330933d20b9170e28e81df0eb6001c509858f0ca2170c94885fd98c200242ce8b768b87001c32884e919b217ec3378d590b863184a0b8b770d9e02746e245c38da613e42e18c15142e30ca2e1c3a50bf613a404e8d3f0bfa1e841628d110f0e170a365c69d0351194666c8a130b2a1a5c1db8651049e0f749be82ff08e919463658c610d9e19445fa47afa6ee34fa365c469017e1b2c35686a90dc200a23d1c0c713ad077e0038c470f462d840ef8c4f079a1ebc5d3866b875635320efc7a316c216cc0038c47013a13bc3e480bb174e390c9548c6f0f361e843ce8bdf211a214c16786b10bb2140c3ab855f018a4abc07f866b03be30923e4ca130b1e4a445ef89bf0f521e744e78d59180d1e8e0038c47013a13bc3d18c4f25921ccc3d78ba725521e6c3d0879d103a214c2ec8489108e1ec628a87ee8f5f0edc34b8cd91ab2301c23a89cf099a2f7a3d1c62d017e2f7c35086ad0d5216bc68180c7174e275c66c83a900aa301a3c9c09f13a51dee2fd8bbd17062cbc5c884f922120e846528b9c895715b420885d91d5212aa28ec77b0a391e463ce92a88ef7001c1668f688eef250c23480bf0d961ab43549345005102ce858807f076e1a54859803d0166464a3b4c1a928591c7e05d86611c9d1476003851d188e0cdc38f47639a762dd228ec51d000d1d8606383a913ad1c7e95a8ba68a3b09bc1bdc85110a61e7440d83058b5e027418290e1108e12241bd851c82b30564000d14d00011c361df8d4c8de30d8c8c846d9859a0b245d346c98cba1c4a232c4650d911b3e62782c517e91b265c182c5174d1336266879a8d5713bc65d468186921cc22fec5fd17d9129620884a48a270f042894525877a1492305c3712259180630586008653083414f83290d421ba43a9466f818a031c59f4661813a026c5da465f81822192328cd3f013a4dda29ec4e3018a14f2324c0bb1c7919060438fd88c6b0f041dd8c3a80130f041df8b7680030004004461b80021d82300c0010c011846000915c8c1700043b445ff80021d8a2fecd4d167d17ee1df83bd167d17d65c18511177917be2bf91de8b87457c59f4589890e12ea2add10917bd152604e84ed09ab15c42c440b387ba06dc34c83b3049e31dc8c68cad0166135229fc06f271114f668d87cc88f711ec32d8c9a83d30b740f4452587762f52289c3bd17e913560a18d13016d0a861de885110ba1f043ff8d67054112be16283bd049231e4333417b9a261e8c0bd44a985a648b2237cbf51a062ef2232c2cb1ea5118e59f8d03165d118606183c900da0b0c2f744358b024912201c5a70515100635284e124250a3e33e821883ff1ea43d587cf0fc20a3a003c007248207fa01dc3b30cd21b940fd8693050a325432186c7007612bc89941ff94da001c2018435151210040ff8a9f000e100c4748a9506960e941dd82bd201d10d66f08006810b02143634403800e49045598a6d03fe2a7c1e08403086a29ea21eccfb0ecd10d60038de1151229b41ab8cb1155613dc2e1440585a633ea201c007153e378454483c10b4e0af4201801914b5100e003828b106e291a132c2bd003107fe0038de115124c943cd908d10b2296c1d8910903fd001e0038ab304ca100c54f88e509f23364544859b1529100e0038ab3246209960038ab314da0eac2018a9f11ca13e45448a9502664c9450b83bb06960b4c3cf879d0da61f5c3fb894305e60f9c05d8cfb04ca322a201c00715660eaca1788e509f22aac5448a950463281409982d303e20d3498b40079562001c3ad8a9f04620e54523840314da356466c8a8923a61b4c1ad93911529100e55880070eb62a7c1188395148e50bc55585b107ff029427090688463001c558875b153e0ec41188a6d1ab21a5c66c8a8923a60fdc36983a9264a04cc54a83930f3e0b4c14187d7269108c652d83cd000e2ac43ad8a9f285e2aac1d8873307560294502879b0f4242343dd8231148e0dc41ff912d14f50ffe523837104921e3c16883ff15120b4c8e98a9487ff0ec41cc86e3061319f418481ef04e508c652d800715621d6c54f83b11afa486c54a410f8b621384029c4892212032c3529096800f043c54f80530462001c52383ff077a10065128a7a80a7014c2dd8ab2821f043c42c8a5a8463014c2d78ab080a7043c52d80531562216454f84011566001c52383e104620ed45448359144a29ec1de89c88803043c52d80531562169c200828b148d10060298ab1021e296c42c8a9f07820ffe6f08c7d15110ad61e083a30a220af4841427f82860ad2029c053066e2aac27080530d2e1774429879d264a0e64544410989c21a947704053821e296c5368109153e09fc55980531556276c3168a7a80a7042454f8a6d021e296c13f8ab31a960ed4544862d14f60ef415e805284ff042454f8a6d078209fc55586f5140a0d243cd879d110a214c18fd2550e9a17742ed86e90d4213742af852484ff042454f83c114da0eac9328695076a2a244a688850e9a1a8413f84dd0d8509fe1638cd2821350bc0848a6c821f09fc920810f156106c612783df0d620b3c85e912f0d9e19740d390b2821f06c453d810f04fe093c1ef86b1059e48ec65790bd01821974868831f153e14f49e4431f87be4d4a13fc5bd04fe2a7c53683ab021e072418f8389071a0e1c53d8a250d622ac47da840107fe) (q (ReplayFast.packedGroup 6 0xef453a441984a600a2182ca9109d62a4a112c4170c7a106205ac0b520b9049e0968b1a814f356405340b38b520892053c0b3014e2a0c2d793250f3a214c51b83371539029e09390270166029c09385af146e4c943ce87f708fa19b419b87e719122a4a093c0b3024e29441828a8d004a2182182c337056e2a1c1ef84e114e6073606593c8824f02cc4a58a8d08c60cdc5398109150d02ce3bf80a70af2155c27485af0bba214c3ce8851218e42340598b47018a4abc0e6932d17f2051442685c7024d02ce2ab84e90b5e177442888530f3a206c1828c051296302c17580b317851c3e1628f6e824f1c3c6b681270ab1216e0609110901f0d5c00945578aae1dfe813826e8ef70eec63e45578aae37dc13788530f3a34fc19b8b4a8aaf09bc429879d1a7e252c19b8c1905d6118c4074131a21e2be2093c6a108421362053c85b014e2a6c54184e520c5029e42d886510d6155c2d7877b077e31f4053847d09ca290c3ac8a90814f0efc12d87f50fee42343ce907503a2417483b8051011604c409384e109ca029c460861b0efd1dee2728a568aaf216c432886b09ba17243bd87f708fa284c66c87e70af616442be81630aaa155c96b91dd0e2a3c84548477b8f3a13943bd486b89ca2a12432c85b10ca16cc2ee8851211a41d442e87ff10a61e749928145074a41dc974812510d60d240c281af147d219642d906310c921b681385dc90d715f4016486594a216bc2ee8851110a252c546851110c3118c539485fa64a2d1a42dc4e90b9e0cdc3b441678aae154c0b38876909b4c94605484b8b624f52422d325180520ce0b185c910b501661278058902f1ba48a44813951a04cc83b480f9a7e2f1a3f6cc4b139e302a3f3c13d005a3b5a0efc4ef03bd1ec658d89cf15f11e462b78ac08ef74c94542444988921dec21d8dca8ef73e3422a8dc288933de47bf84491b811dde1d0932506964c8a3b8c133182518568848a76873b093c1ce460f8b664f1a171c60f05c64542307c60f0c2a45423b4c5031f391d6648e90d90eb11d8e1e0885110ba4bbc3ff82fc8eaf138452246d98b22463a367c67b00511a0e0638be2808f021c023440b9c2e32ac205904e8cdf0f04330c3cb2845197e3288b0306962be232dc4f109de315a0fec1fd050919461a9835918010b8e1718d288bdf13c49ef41698a1a1b42010c169004111f61d0847c8b3b1a5c859453f85ba4df224bc4eb21f511ee2708aae88030f24065840088cb0f2c200445b99b2284c38c927e865701b43cb431199b2002434b83b11ab20fdc148c39326190a2e1d48d4c83bf16cc3b889be82e30cac8758143056101ee2b78b1e801305c418881712482001c367828b00f6077c1658009176a167459741df96c2031422d407b85161b3c00381712482198405d846500121a0c3ab81df00f62dbc9828c9680f71ccc92086610eae1d9c69f87a1103a0d243cd92410cc2160429f82910cda17bc39786e108f6107c666807b0cb6502a148c5a70bca16ac253867d0e761b8420b829109c639bc24b87b08a7f34fc3d0881d248219842d384dd10fa2124060866f1fa21d041c490d483bf0a2c367800702e2490433084650176197c0ef85ea88cb311c5b0853d189d0a2e0b880070516490436c428b82e2171436780072482169c232828b000e490405d85a70cbe17940efc57f03be19846f0813d1a7e1e843c3865107821d8c276853f1c6204cc57a465f800e490427e8de10cbe077e63081df162d197e330865f1a7e1e843c38651078233243b1cb11106e303a328c651163d197e5de8ad717220f0441b4465988e2e9c23284e30cbe212222dcc47174e2d8422d8c4e8d9f001c0b892410cc202ec51286cf02e249042d380bf10fa1f9a232c465188e2e9c8cb8bde8eaf2ed429e8b2e8d0731845bb8bbd013e138c6aa465198c214fc62d45c386b204ac341447586a60d645fe41df8782378441b8c1482e3077c626800704b2306c23a817116ea0efc670451da6d61ea20b8c259183614745f980b30c5a2eec63282cb07821a542d4934524ca1cec1c586d30db6285c0a188371872095c0b88b1c8a3b096460d83a1058a0ef406383371776092404d877718ca1ccc35291c5237612bc3e187b905cd11d60ef8c4d000e317c271809d1a7e1e6c3d0908d0f0e26dc5f9847518ca18b43b14475813a34fc3d084e30f0e26dc5f9825918360f042318bbb059611be1ab876688c70edc34b847519b1077e003851d03be0cdc93283b508de118c2e1875b0dfe2ef40048b77013617f616589d28b872e9c5b084e9018a1b64424446388c6119433785c3077e16cc0e8875b0f521e443bd446f8b521a5439d86d324ca0ed41c5833708de18b42fe875b177a30749a286db0b5e13a404d8143142e41a412b8c3b163e05c61b481708bfb11bc3169265073e16a434a873b066e2e9c964809b038a13a43ce8853268a1b6c2ec81430ada4924620446f866e170c3ad934503ce11ba2e1cba71a062f7a0efc51d000e077c3ad85c30176198432886cf0bfa1bfe35887572522163c16786ff0df21da43e4c0f31f991b3e00380e10cde3892328c00709d214742e186610176077c3ad86510c5a31845de8d3f059616bc3d0879d0f4a207442988470bb2145464984668ca3001c27485c30a3a077c3ad84650ca22ef467e8bf48ca3001c0ef85c308ca) (ReplayFast.packedGroup 6 0x2c1c8858c229133028c44c8b390b662b842ee8851211a442c8868bce9133243c88680a3113223f45af80f5184523f605188990b5e17744288853211a1e7447e910b27c924461968b46921f336434e890b8db622a247ed10916a5226655f83c911310ba6502832d1715028e051894b05d21d6c47e890515d523f605182e90eb6252c47e8b1b120b16bc2b788d891fb028c174894b0eb6029c47e47898bb21e2428448fd91fa16bc481c37911ff068446c48fd877a2b6c63582bd0cfa1d9c1cc92cb0cbd029e3ad80a70b5e23ce4798d590ade176447bc8530f3a0e94098c32d026123ce34b8d59015a23be57c88af162923664b785d891ab0ef446a42e99296028c17488d915ca239e2d788e192de177246cc5af0bba214442988850f3a1444093907685d3252c05182e911b216bc51b88530f3a446446dca05159523662d78109146e214c3ce91191189235615e9282918b276c56d467392de24a2174c3b71296028c2d78a3710a2214c42e879d0ffe1a5c339911915d60e9483b905d0e660f0442582fd012a1ba41a48287048e1e3c174831715ba360456f46738b5e0ef41d282c12205142e1d2931c8a13027c15f915e8827221486380a987961a943a784d30dd2494a051c0a9014616bc2b785d9154a214c602879d1ab224345d240a38152028c2d781ef8ade41a455280a502732f0c6ac8b7e814702a44a585c9014612fc09c40a3814607ba1bcc0a520d107be4a585c9027315bc24485af0bb22a944288853110a431c3ce881b140a2eac5c583cb0d4a4b4c3a7839909a61414374867d0842491c2a98411019315e45d140a39296356434b8cd90da602b4a1285af0bb22a9405188511816467c86386a51189028e24485af0bb22a944288853106a302c4d58bf9110a431c3ce882f025a070488783cb0d4a4b4c3a783010a62028c04c83790a12142c37580c90942104c3398600815b13fca1c40a995c202a425f8a411a062b42054d2cb15f62c1c570894b161a1ccc35280a9284a13fc33680ad15a21a5c36340ad814a2352054c5af160e12249658afb0b9207bc04a88d515a2356405680a915de04e48f381d70f36030491e48d5878609241d5851f15de0e6433e8c6710421efc94d451f87560b4c4ca41ef8786147c5688697076e356466c828715de1b4c142824705a60ea409981ef0f1e1f4c17c451f8b5e2c1c24483c304920eac05288d509fe2c142088847103220843f7878f0f4a0b4c0e38aef0a3e0e6437186b71cfd23565838e750af22c1420888471cde2064077878f07320b4c57747998f321442465cb0715c22afc2008b0c918b030418048c396fe027c5ee48c1a81e2f8a45ec4e1153922e636e86e5005122de9ce928a83ef1b1c36186631a5e07dc35948b39496297ca1b8a9890ef4d4c1c983af26e51c3693e870c9027204c53f4873996e3f8a19ac13d1dad0cce3bc833506661562409d10914bd1c368cf90e90e1909069928a50844f090411390169017085491f86530d7d0c062d7922683ef094c675402b805607dc33e880a85030c0414047618b1e454a2aec5910ab91c368cf8d7911851a0e60c809d03822be225fc0a7011212fc3928cd8897f029c044869d014e0ebc1b681a71b3e1a5c66c85910b1e4c3436d87230aa6094c01486570d7d088e25f8fcf1ff6088c81a41a78df61c1438c81a70e7919860638cb48b2746742a941898312366a0bec17d1b3636fc0c98dc68aab3a7c7c544cd8b6627f44df41bd8ada2b8a053cd59066e029a07fc6892649029e07f80a70d3a336423186db115206f42668a9d14ee29540878aa2899b1d6c53f8a5f0d12204a0dec0ff0d3a336436d88a91426164423181bd15062a7453b8aa3079616bc27086a5264a1e6c3ce888510a61d3c2ec86e9289643920dec0a701fe1a7466c86db11521b4c3ad8a8d142e4b2c54c40ff8b9e1c346ac83370d2e336423186830b6213a4266887710e603842818e950af219b42aa932502661e6c3d08e81211a06f43e68e8d16be128407f4555980a2d1c0878bc2899b0cdc38684e90d0616c450985930b1e16446ac84630d3a1a5c266857d02c6512c96b85550dd21c1c330842104a619ec350874f111a1db426c84d3018e12245ee44cd89d216c4266843f20d20ea404e8c048d471a943b044cd95de2c1c57084cd139d1a0e053869d19b21b6c4548d5908c60cdc386825b18964fec3ae884d17c622543cd87a110ce431c40e86830b5e4d7442384a70d46104c33f48af8ada46ba44dcc890cda1d623d1c2d302564dfa386c0a70eb6356419b869d19b2118c36d88a90f46038435583a11d122fc43868b428d5730645a886ab17991e8e053869d19b21b6c4548a130b2616443698d5908c61a5c19b875b09d2226c2be944b25ae1c1c129867b0d4222bc1d085af142e30dc3d18bd8915f30645e685af018e0e944eb489b8da604f4965865f113622ac097856f1d8e1c9476748ab942e2c0a44dcc1911362be2454c68d11a200a2453c66d01fd22962b988c691471b4c9c748a18cda3222152c48901960a9244dc5af21ad1aae16286aa9133032c307489381964bd243bc0e110ed21ee6118411184121de7488873818a031c59c48658dc6219201cc039090521c635f8663005121ae16b870907ae0d8c010919910cb0c2c97b811c90c318248bd477f8dca19a439845578776)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d2c596812f074e25cca1447578ade069c90085b1025a1a8c6be84590f522e3c386c79d12191a8e8e984e5185518762068aa51695164e15d801887e713ac452436d86da04f430e4175959a253c56940a989d613bc5344053800248041f980530b9205d425f85b101522b343518a3a82eb13840ba429183e238aa0bac0010762014c1f984bf272605d2111ca630ade2a920bac00107a6474c38681750af219b411140a9940a1e6c3ce87a5110a431c42980a8844715bc11141758b9e140c043817480a70fcc25f8001076216c490d92010522014c2a9c4ef0ead0a461f984bf05210fce00085b110b2474c0d3920105221384029c3cb0e660fcc1248a0507561e6c846878f12660b4c0298abc87e7014c55b40398af200e2148c56f09c216c42ec8aa510a61e7450284890d4a254459241a78762336434b8d59015a0a4466c86db1b3e163c2c8869d1ab20ec41f99373034e1c9412985530b26195c01449538dee35f24a7c4eb115d25361e5873319c502a62d88733091213842c685d90a0a157c0544949a262135a4a2c67d18d524fe1968b8e927324a4861890c926b027472745598b5e08221c0c851218e0c020e7d0c7211a122426984210aa6156428281450fde0e040e7492b92562b22499d10915751cb65028b7c86db1b8c1b6872c8b27367c87185910b1e164c36c423d847a35645a841bd8ade06f2498c56f0ada2c52495c9bd16a124965028ba08ccb1994362441f940a2c8a11eca05166500e633684ff015a178c347854d047a08fc01c841e9243246c727491d813a4c4248dc09d014a29c2489c5af146d23d65ec94371685232e3d98000917b061447a484b86a6384a3d1c4e91179069e1db81a68cb7196c9ff46fd8eb6212a17ec3c105f919d6165884886670ccc6bb430189c20c022cec3a90f4503761e380dc88c70edc2ce445f9ab2118a188c4bf06210e6e37e845e84530f5c114402b81ce00aa140d0bb049e0f441cd83af0501098e1d58262898316ec260423d8cea08f23c0c3bf0f01041e2b08106911f15a495140dd829e037205bc3dd016d1e461d589b08ba70ef41dd8bd2839b0ef41e083bf1685029e1de83c114fd00060e680010f22029c44785d30baa1d6c2728b0f18ae252c88688e516ce30ac6f48c0c911f0734000879109ca16bc5878be5111e2d9c884908d10a224a2447cbe50b5e252c62b8511111e20d449448b9897e29aa3c8c0a711961d6c0e685790cda04e43c888b916362fc460c910907421ea43ce81308f2307343c888b916e5232e0e68791014e15e433681391172241448d891311962b9248dcac3167a188c5b948b98cda15e42e387010ea21ca4397910d0d1a1aa445c8372922f430c49449158eb611ee274847a8f2307342e480a70002252c2bc89050f2217543ad8bf1163619b4093813920ee04f460c879f06b220dc2a88ef903320af40a2845b17711e464a58791129624142bc866d0272244e63e8bc71832188e2b786228f2315e45728b1b0a2219b444481390f2124161de83c117e1142e1d28a2e89970d4c28542a589c2139461f429b853a132c14d41ef8ade04f4a2240a7814e073462585b117ba0f2c583800109ca1a9461f85790cda04e42b7812d180a04f4786832d07521e6c3cf88850fae1d3c374872f0e520d24369879704760bea0e6c4e1000104e637186dd07321ca438280f2814f00044a5910d11ca16bc04c84e116be308c60280a38ade37a204cc4e1160d000600080a70eb602640518139168607bc5754139814e02640518139039a07be2b785b311b10736472856f22f22cd209cc2b7071213248868adf11ca04e456e40a78132028c5ee8ae1167216cc0f740998002028c04c875b039a0a94482856f014d24160e688e70549029e3ad8b1b22121ea43ce875b014e23865028ada854b241456441cd839a238415248e78b661032152c7010b8e239415243238cda0c8a152d109054a1ea43c8d36b15e5073647387011226157c2b987910cda073439449138b5e2362485c85311d716bc2ec48e7a21a2af426482b711ca0e2455d8139827a285c09986d31d9a1adc39e40998146026409c88e18b66442484688510ade17622aeca05175504e6051809916be04e4833856f0bb2214c3ce890e8273028c09c8098839b1b8448541398ade23948bc8b4681332afc5838099021e2c3204cc5c7157e1c041524001827223841df85b3039a157429985dd10a2214c42e908d0f3a1ffc0e780991132000204cc89915d500061df85b315ca23ac42585dd27922144429885d211a1e743ff81cf20ee417430b811900a2355c01780990001238609c81cd0aba028c55c8b430b62238209cc1cd014615748338bdd0bba214c3ce8a05264a04e244cc3a520ee061497441cd9132239c0e6490f922235649f248998aba22640519067123e177244cc0a30aba419c2ee8851110a14445b241cd8aba028c44c81cd1586042456448cb804a2c6a44cc55d0146232a2aec90f0aba244c572910d01ea2f4a2aec899121e16cc2ee88530f3a44644898899121e0efc2d985dd10a242340e7814510ba1ffc86385c70e0244342648adf0d4211f42448add09a64a1c210855c9227243c0e68898921f2264051890f1572443459b874387761d0a487c8990146243c88684c911ca0adc1c48f9d0d6e3da439e82bd0da62c9c50b8b2491fb) (ReplayFast.packedGroup 6 0x117c94e8175114a242c2d786729217419c49c8ba491970d4c5fd486b92de192a357c5b10ce518e695a8bb886f30cb45a54175914a05d44358001253a18e4111c9150f4505d631c84bf00024a740ba85c907ba088c45286af15b62c341bc8a4a8d5f088c452886b0eb605d40008639097e16c41ee85cf14822b4404f85c90176076c7218a050182140c3d08579114d088e48c822286f3076c06086748447088c31c84bf00024a741bc85af11950de631c84bf10d6000494e89630b621aba111c86b0446242c2e88378921728143ce890a8447000431c84bf253a088c48d85af20d1088e31c84bf000216c498090d7044524662d7837892070d3c48c48e18b5e09f244cc8530f3a34fa1c0c5af070228da435c4e10c7212fc05d89350c72173c7ce87e70a0619ae3368579027118f602a830e8c7305d42e48fbb000117f61a986f487ff0114231417580020ffc0ba88a5157e17f43ad929d1591183e1d193b306fe24ca2fec001253a0ffc0ba800109c22b242d885dd10a61e7422f8553940a2ada23dc6390c7a1a9a0bac001253a0ffc0ba847b149612fc56d809f0aa617f4586455387fe05d423d8a4b097e2b6c04f91d316060b241e289d288f70f3423d875b02ea12fc1ff88a515a219ac520417587fe05d42d9800108be2b6c2708a050f3a214c2ec8553126105d623d875b0b660ffc000845f02ea2b4404c8a050f3a214c2ec94250aa72514056417589c2000498085b30aa617642af817509660ec489692f1028a251494086a70e321b620bacacd07624e4c0ba813d09fe19b40998ee71e7e08d4785455390a61e749808a050a1b4c9456644d18a1a4c8223dc3ff114a11ec25f85530b661774429879d140a28ec6fb8ad088f716cc1ff800108f613842ee88530f3a117c470447b89c200041e68c6d0c1e1a842f180c1056643642688f9487ff000494e847b11320ffc25f88a501761c1404e886b0ade1524722857916d921ae44c875b0b62240a382ca5f0eb6295223dc001253a11ec2d986ae8bfb0efc2fe46af89de435a23dc89907fe229425f80010176259c4b686dd0dc60ed41cc80f310d61c1401889710d5e392c3a3847a92e30e6436e80f30e0a00c41da86e30b66390c18186b70272392c2af874709aa17624b6c02d12d304f47144967814a258e533875b14e1257e1eb912892bb24d472780a5149923fe27f86658d5e19921ffc00111324a7445288ff08be16bc481875b07fe2cca481c00108be0ffc59448ff8002257c47f875b0b664a74270890291ff257c2d98001253a23fc1ff8baa91ff00044af88ff0b6625743cd908d22164bc40a2896307fe2e5a4b1c7090de204f409684e10bb23b3427f942492bb0ba436e83990d1e03cc2b781430cc6176426e86c491ff16cc94e885110a642343ce910b2002157438492f1028a1bc41744899800222944af8899253a23fc4b7891291ff4f948338916913316cc51b885110a62174846879d0ffe22642d98851211a442c429879d253a157480082a306c623fa0c6c3a512ba3494974879b031a25fa4afc45f0001257683b83a51a4a064c97448ff90ba1ffc429879d10a242341748899913241d2473ca0522322eaa465c8ff1755229690c80009013138446340a38b66028a3c2c85110a642343ce910b065a28145c4441f8f3a107a396c4e1101113564288853211a1e748858924883f0cb45028b2487e70cb45028b9485232144429908d0f3a442c140c32d1801045604a82808067044c08a8033017906f61e1820d275d014e060846480731374363400180021ecc029800100722b945f885b124022f1c2b7885923a62cf46f48bd280730004029920100722bac5e6856f10b2474c5a18bd90b6637a201cc0012402014c01c84bf037a28f4565809f15ba2b2c1d880bb027a4e4c0998290837b014c25f8001240202ec09e891d1f2d00e62d880012402014c01c81a710b2474c0de8ae3129e2b720dec1bd0b620fcc2ec84eb16762f440dc845917890fce4288853211a1e743968d7d083d049e50284eb1fcd014e00087b300a60fcc25f84d517722c6c557800108f615bc12482bf25521e443cf879d0cfa20c442986a70bb21b4c2c381270a5913561f9805309aa1e123c4c4ef0b5e1e2226acd0309a91e16000805307e613541d884bf014a02ec9008a8d005a04f49c9829089ab12fc5388adb12361354351c2c322bd13563c2879d03810fce465805307e62294000885916e60f242d98b1b09aa00e490086a31bd23062452cb1b0ae600e462b44d58b66231c55281491832421461b43f38002498c000885900a600e40d383f315922db459984eb014a13521f9c93107e6239c2758b1487e70f242d98931240222940a483f31bd2304a452d1d31149256e37b910a92672814052920c914b16cc27091090556423435088510bc617642b98c308eaf1a24196461d89c23f9a22bc4e115490aae2d9845680a70004029861d24021d5c4528249076212fc1e58733027a4e4c4998a4515fa2bcc16983a7055524ce25f80bb1266256c5fd856f00da0d541d5879692b704bc04d829092672a1c4e38a92914b12fc45c8ad517362e3c2b7834f07520caa3abd1d300010aae15592a88c3b014c3a2800110b2474c90081a70072187456a8ac315fa2bcc4a687a9221118760d3920123a621641e585b10e6615bc30e875716ae)) (q (ReplayFast.packedGroup 6 0xf4a08fc2990229024e2e583e100ba455485b81b707620d7c4278093023d0a6685b80c10b9643e43508380844b0454000822505321bfc3c24299980e04ac19a4225a4c604520bdc8870e0643b44f08659059e33520bac85110a642343ce83d081eb431c6428300819f0a6442a888f022a00040678009151e15a4a1b8a55036e0f842e5915500ba00740bd8ca6819f045406781e70cd21a4c32180ad0449033e08a800101ea0f7c689824f07663a8491d80cf0022011498188b481eb05e407a8175029e3caa447c3ad0229215614c8115000218d442a4175979e05d45a940f589c203d242ac8990fda223c2d685690bb6214c3ce8855286e2444459c6b111a522660048c811505223e3f685ad0ad2176c429879d10aa214441c8785029e15a42d681e708d21a4c37480ad0a8e0cb42118c0290ab0cb45fc4651865a2d1231ad23102290f4688483d0853318d408a88d121de0a6450946358c6a045400093970fda16b42b485db10a61e7432885690b5a176c429879d10a242346a980c101aa30b448847ed8ab217f231ac1150c6a4e5c6cc87858b5a15a42ed88530f3a0cb43c24635800218d23c2cb4702ea2f0a38fc5b3123e28da366c0cb278119461968a828c6b244c429879d272e17f61968c068beb09544af44d5974223545ec43f387460e845ca4281966623545a14115822a0f8c000828101ce13bc00488990b3d0a0626a811500020a041f983a50bea1d24429885d0f3a1ffc6b889248beb18d461d85fd17790fce26a811500020a0432885ad0ad2176c429879d0bea0fca328cbbd0b5e245c50242818d9a3564328871f0b5a15a42ed88530f3a142c1dd82808e3f18d438f46cd8f0a1fb42d685690d9a176a3f6c18d16ee0a4616b83d9036e4df412883b31a520a423c2c7850fda16b42b485db10a2214c846879d27462154432886b01aa083a435c32d16a121961968a8c90ab0cb45e647ed983a15641964785877a1c7c2d6856911ee176a38fcc7d1839004e1ae80128d9b1b3442944cb89962e72366c79d0beb41dc092823c89ab04542b7886a83df1ff441a8a3683370e0c1794115800207bc08a80090ad24b240cd8aa309de1764429879d0aba00040f781150012066c5518d590ad24b2427785d910a61e743f64499940a299a1e9c5690bb6214c1a2c79d05d108f63718344833700040f7811500124b242b485db0382214a08ac1ef047a045405d8920822b1264188856909de16b42ec88550aa2214c3ce811507a64e5c97e8089069201b40cd814f139e300208ac499062215a42d684ef272e480408a892a89330004003874910a61e741968a8d0ad23e0c84288b2875f04bc447423d83de216411e41c1905e1e742b48507025a070496984990a5508f60008375047a0ebc05d895c875f00041ba83af0b6215a42ed8851110a1a2c429879d047a486c529809d03810dd600383110e3d03d65b080f518490a461b186e31a4e4bdc09d816b233104562b485db10a61e744e1817509aa0a441ba88f5022a071220fcaa517910f461968b4c8453035495d81d483df00040f783d12592117c20f874910a2214c442879d05d21574345900104524a1c1cc8591073603ca20fc27d174d0f461e8841f01aa474c0ea91f5071a4aea20fc45f282e4c048e9892906db214c3c2841e847b0f344e141ef8002173c0f78859047a313c3a4856910a61e741b6855c847b07bc42c85cf047a1d242b4885110a622143ce868b140a0db45cb8b7f05d2509c1b183b505ae1ba443286cc86db356434b80ad027a1614749423d83de2164964836d047a24a21b6c5cf1ab21a5c60380ad27f204f42c2812b1e2908f64288853110a1e7450285f483df505c1b6890f23a607bc3a4856910a623d43ce8175065a08f20f7c56f03dd243e5b28be302ea313a1b6c90f06da1d244288853211a22143ce88cd0d160cb45028b451ab22c9a1b6c90f02f20db45b089b918490db62e78939167e0f2c2b7812d246e12dc35086e90bc616141b6493992522144429908d0f3a35f41968a0517fa35645ce490fa3a624e43a4885110a642343ce88cd121d24e68e98b6117be24a442882971ed122963978341067e198c66a41ef987650dc5bb41758792270a000c00102ea22940f78b0712721d6c94e8b1a92cf0e8c1e089968ccb02b433280370d1e03cc38386db0e5124e60f781750002117c56a88a5160e24c61638f6891fb0f041dd8c3691970d64465484b87820efc5b9467387760efc5ab46398fea423469d41ef82ea07bc25f86730176000431c875b253a2abc0418bb88c7305d40f784bf0ce6063442588fd129618e455748fd8d5e19ca425c4bf14b24ad45964673914a07bc25f8175174a0eac3d185af087d07be0ba80010ce64a740f7875b074a117c5dc856f22321e6c84688fd16e60f7406a919f23de30dc0a2884a91fb16cc1df910b20ea30dc0a287090de2306445ec2c7106d07be000929d02ea2294625845f0b622e942b7890d0f3e1e742a888530bb207bc1ee80d5233e47bc611814512060a943358c0483df22940ba8001253a15bc62585b108be2e94486879d10a617643cd908d16be23f497882a50e1205142bc86f103dd06361d285b3077e06342ed8a2f117a09d248ac32d180919ce0008175114a4a7422f867301aa467c48586af0e8630da485cc4b174a16c449c46738002) (q (ReplayFast.packedGroup 6 0x107e56c8d5919b2166c57b42e985d22c84206841595ee0a3c1cc440d857a0d2c16984b485d3239457b910906960ba21e9cac7163213e459083d3149209646548af707bf1ea43ce89ce87a72b1c58583d31ab21a5c57b80ad027a2c4c2bd8133252d0f4e27c8b2104ca2b621e8c68914090ece15e822e86f32b7456f93b915cd0c56567822f15ad067618a819c8557093c1eb853e854f124409041fb9bde114c4f941dd82662bba0cec65721b20aca0ccc09d014a28ea0a6c5632275051e0bd806b008600040a3814d11ca11a4374862d00760f4c3cd883922aa05142368c4718662fb460a8bb5057a0dda0a3c06b008600040a68179028e0664472813d11f1051e47286ff028d05ee931806a828f2dbc5f687571829028e0bd85d88127028c03581470b5a024c0a784690dd21d241d988508127051c049814d008607ec611414781260534021800118661d0c62340a381260534021800102f206740a3409381260eb40354093829a01ac02180010146024c0ee85690b5a32045fd8c05074a232c40a41dd986630543bd8c468147053400081790086028c0cec1991e55028e6198b6f014630520ccc14f02962d5a0a6c4f900d5051e623818d16dd033e1d4834f1c2501ae03580430002033c3ad8c610ad20e940a38c191ab245841558c36828f0d64196879f1062051c5dc81f1058e4dd41be8836828f33643699386819f0004021806b03f61abc630406b86f216b4067804300d63e0c6258d5922c22e9461183d1121901ae1ef83790ad216b4067804310b2312c60289150f361e7c41887d70aa204ac1d4873313de07741db8ba506b607c40cc819d05f6051c0a6806b00e6141c36b87ef0a561054401848b0c35077660289150f361f7406e8c2307b21e7c4188551025606dc09e93870da6336439e873f174a1a3c343926d0b1e04ec1ad81f11dba06649ba8747028a0b4476d82a703b90f7e1bc80cf00861d24429879d07be35647c1890a87bf216448a43db9526026c5cd43af84aa009a1bcc0cf0086000442c8c46819f010c067837924022d7a1bcc0cf075e15a4021814b1ab245849008c230a0e312c1e286ed0c55033e1d78043019e2d7c5b9837916961e6c3ee91d301ba2d5a067c043075e15a40009417019e312c60c91d30256116461b40cf879a2334a1887a9180a1e7406783d3921a24fa1d7c001282e010c6238b6f0ade04b48e98c33141611643d48c150f3a35644868bb4873b0d641d083e68087010c0268001073a16b42b484e111b10e76472813d09f20f8c0968475023d0db615e8836823f0dcc763404389c20134021875b00020db42b485ad0bb2214c3ce811f07c6239a08fc001008601341b685690b5a1d6c66c88f31ab21b4c08f436d89c21d6c1b6891917790db63ad83e3001233644798d590da6161c2e8894118390ba684782e387460ef44f142ab86a6235a0bdc54510a1024e9aa8092822b1874502404d809a045442c8469017e1aa400088e50d964fe40bd85ad05d105ee2d782e2809b04544728001009a0454931817b0b5a15a437f82aa86c7053c0a58b5282f72d8461285fd0b66256a026c1150002173c026817a868b1384206404d85ae0f6c381804d06c60b3c2c288a483830aec905417b82f616bc38190ed059e1a840e08569055718644288853211a1e7448885a107920cb45e141c196c20aac5ef4115822a00041a2885925920db41ce83990cfa07046358baa838315a40e0872c873b0db40008115068a2164964856905d318741744381928a0e621b6c001022a0d1442c8ba7140a1e7442992c907390d7e0f8835b1db10d1608a8001282e0d7c1a28c4f070215721a2c3af068a0db45a993e507a31bb40a7879b076720e46c3436d879a23343d4879d20021bb449d43458ad21ccc8b0834527ca2d1c3cf87a502562a94418836c868b458446683450f510ebe5d38a050f3a214c1ced3f90c310e062b4861c86bf0004a0b920106bd0dd63ca890286db141c94f858c86bf474c1b6856f0c310cd60f88e38822b04540008d5926aa4b249fc82e309c21764429879d03822132171c457180d0a660a78472823f047c27788c91519047e2d685d910a61e7443283af0d0504560008115023d07de1c99372822b15a466c845f1ab21b4c06781ef022a302c4cf8be283df23245a341158ad20452067c56908be3564a0b9397001e13742ec885110a6423441c879d03de033c43541ef919a19440bac6ed029e361a007d39719b21b6c22f8d59142616542c783b70d2e0a543638d6526e607dc3268393001e0b8a08fc6971ab204f422f94170b9e0c4409680ad0af616142b78f0f1e06047c24d8175083d047e7878f030936176208ac14b079a2022067d10b27ea1682021c043019e0454000811f1b3207ec47084cb0b5e07ba08fc18d023e07ee4b78748823f156408f4043822a00ee4688a1319b2163c34e86cb0db61d443568028800b079c37286930cd2190c02181fb0076001464a41b18d6243b469840cf822a033c0d880e7044b18b465041b1819e13bc07383350b5a15a42ec88530f3a08940d893e5019e039c14c83348363033c0738225066a04541db80e71a0e06c46ac8784844b18d4112433580020dd214cc56909de16b463a85d8844b039c05d8934836306c41ce40cf819e239408a411f940a2cba067c0cf0002089408f87ed0b5a) (ReplayFast.packedGroup 6 0x9c600f84db08660e94013862b0e660ef415e8249014a17441b783990cfa09c48da87bd05a21dbc1f68dfa8ba30af41de85d08c9306f484993988c8716dc31ac507095d18ae5df8c1f014a0dbc371839923c219f462e92990f7a1fcc245461d89121292219c4db08660b041de8537173d186616987330fa21fa43a387e1245914de1a583a1201d136e00f802709b614dc8b08b928a6f0ef415e82490a6e1ccc1e89161169e426c96592c70b56306c06085070d4a42642334537983e0b5c1b083d116f20f6431b44db877a10cc5df80ff1662426c96592c70b562eec060849d8d4a122439981330a0e12943f5879b105a222441291e70e9e135c26d849d0a6e14aa29ec2c1062910ce1de822a804f13e40138b850a7a32cc115402789f2009c5cf86191662455423481450dd210cc30dc801026622043ef461981fe10ce4728b92804f13e465982bd049218641e888e5169e172c79390b722aa0f8423480bf00ba079c2448c1b018203340ad84330d42009c33485b500f249dc26e84df2816304230cc2bd05ca17422fec8010fc644f22e8d3150ecd14f64728bca849f093c29e4595824a04cc11e8c088b0f1ccc28391f92731151e16393b2862b0e9418a453f814a50743cf87d70ede0d2c16982f3265e1d9a29ec3650a5b0f741144135826a04dc013450d96f230f45df8509a76e28120f2c0a51751078e0f181e50f1d132e06380c5157112d63b58546895f1224421881d120112962da92948917122426f84a4876716d424484df1d4d0ba646886cb08d106661d991e8803f0ba4920801e815f1a941699134803f007c17492190a1202bc56a8ae509962912057c509095e02bc42c8ab7096a2ae2057c1991bc2203433e848b1596236c51e8add05923404057448b891614348b18a3a8a1348ac04487252029132e05d82bf1a9112d6406867d04920eac49982bf10b228e2245c2490756122a257d233101a2b6c5758a4b0cfa0eac12482bf1265122e15d8932803f0ba4920801e88eb0d441ab8aec88df339c3fa82ee88b319a434986c685df0ef41608d5a84cb137c4a8401f85d2007c1328b0715aa0bbc52282cb08b109962378ad105de2904164826488df0bbc2378a3b033244fc69f8ad30f4213b43c382cd255911be163826584ca0bbe1778b07144a47944258de115e62b54218c3a3264a1e743fb82c7141d0bbe1778ad1144a2c348f28abf0b7e1ccc2d391f7140a2c241d9c7a519d906760ce842a85df0bbc2d38de123ee2b3456b8a2515b6479455b85bf0e66141c836932485df0bbc1e091e50b4e37848fb83b304562aea1d9cde107821ccc2df8a050f4a08ac6768af4803728143cd83c100361bd21bcc2d308610bbe5128a050f3642348f28ac9077e14042d385bd03a20304177822b15f10bbe1da873f0e821b9c36f814301e61b1432982b2803f0ba400f837915aa29145838ae505de2c6c482809b0e660af41d18249018e1a948e284af23761f0c3dc8de105ce2bca1bcc2ef06f22b845658aeb147a1ccc1e093bf013e236c3d287671bc22b741a58adf091216ec271853d0b1a19d455c80c1233e141c004437985de0de45688b0d246a29021bcc3b303320bbc23782ef1bc248d41bc87b088df0af412483bd1496169c10c87670e6619f46788741076a28fa177c2ef15ca2c1c56a82bd148a116605d8d4885df0bbc5688ae11482027c15f864885df0bbc5658a3d277e027c32442ef844a0bba1d9c19914760b143d74379a0f21422177c2ef156e28ec06180e10176066471242ef857a099605d81991c79007e174827b05d2007c1778b0715aa2b94561826516350c56992835722b10bbe6f082ef157e2adc5648ab91576073412482bd08dd0bbe6f082ef15c22b2c20a8adc85df37841778af915de099456642ef88b20bb616083a107920d5c6a0401f9bc2169c28088e91fda1c2c8fb855f003e2c1c56a8ae515862bcc57e83b3162d007e00f8abf156e2ae455e8abb07760af4176401f86f20bbc00f8afb27722c22177caed15e22bd424480cb09be31c200fc2ef057a007c9dc8ad685df0f2418a82ed874209241e98a050ece107c2c5879f05de0bb4418852c88df1ccc1e9445987a22b4221ec3a9049210f2174c2e908b248bc57482e908b2216456380ff1ab22bda22cc2e924322b6457482e91632115c9008af688af0e9c12482bb087b07c420fc0a521722812174c2e908be107c58082e916162c6456c84570c5a2c8421e8af70e660e6433e80a5140a1e843d2881d091216ec23389010a0e2c4c3358b1c887b0b4c1a5862d087a2c8222bcad9083e2c6456384571642116457b8399250e19f434786870b22163c0528a050f361e84846881d09124bc4480814519be2c4c383877488b3107c5858ad908ae2c8458c8b0105a60d2c21ec733077610f222bc6ff05d1107e1748b0b1632117c56c841f22c22bda20fc2c724c22c841e0846e882b0efc11542e985d22ba2204c3bd06960b4c20482e285d32c2c58c82e908ae2c0420f83bd057a11645908733082a0af412483bd07a51166472821f15ed115e58584f91642115c6ac869715ee04f499281330f361e94863845914920b1476244598e6602b458984890d4a16ec23384df0a0e135c99f8b1c88af13e45908733077a458456c8af704920af41e9c0a519e21d9a174cb0b16322b1c1e98b0105d2)))) (q (q (ReplayFast.packedGroup 6 0xe0c17c84890a36119a10ec6cb03a7033c91281d30b521a5439d86d3053206a410e8c50835316a434a873b0db649941c4934511a206a48ba80288533033c91284f918a24ec421841d3819e489413886ff09f20a645b18c4917c2309c1e485bd019647a43cd908d191a074c62681450afa1c0415b868d0db20e441c484090e810a661d380cf244a06040138b7117de04cc88493190f5109c60679225030231440138c6283f31e2c9d541598f821a0a06ecbe109b62fba067c15901ba2164a17801f03f22e4c5cf8b31069e0b4c0a483c50ca211cc067930f17621ba42af832283f30374a17801f10b207e49318271169e307c4a9890c84e303740fc942f138e007a0fcc0dd285e056461a885916b628143cd9219211a44245eb40dd83f22b645c98ba902b22e7c16983bb06b20e84992879b211a1f741388299177e1ccc06e878f1776091c35480d507ba0abc97091ee8533252c2348bbb0dd20a62138cad904e22cc20fcc15903f230245ff8af7077609761a983a3121a1e743fb82c707cd07e60ac840504ba2c2c61382d3069e0e9c1ba8c510e660f1c06e8c4d03f22f84124878f0a3e1f4c62486f50b390dd637f894b08d245545f08c4d0dd205141e185b50fca361a12ec1590a5e0d641d3813d025618741dd82d30c8624343cd879f0fae0bcc12e8cbd0f1d037606e814f0aca0dd230ec359264a1e743fb82e317ae1bfc2d2934f0c3914be00f8b010b521a5446e440582b210145b18c27078a0b4c585834f161604ac09e869b197a33ea202c159198a101437f85a5003e1b5c1698359027a04ac34d8cbd0dca1c0c3d48d7d0a5e2dc2381c3a70faa49c43e746e58a5e318a36bc3590b4a0564662861d996230d2204c6870d1e03cc38384d0880b10241ac8cc5027a04ac65e869b057a10145eb440988122ba415e8cee82b3474c30e8ba9181207c4585835b074e056409585a5189228140f287a10f3e4dd43dd8551070609cc33e80ad0ceb50ec621461d82b2498436b8bbf0e662e4c56c812b0b4a2edc83b879b0cea03548cf861d177519d633a8b308b4b16a434a84fb268a169439d467595b22e4c09583c107420d6483b82cf0f361e7c84685510f9a04f4060943b0cea2ec4760866d046a3b4236bc3a302b249843728af7183e0b1c1ae83c10dae0f9a37ac5a90d2a4e6a372c15924c21b94163869a8dcb2c84365c3c1086105660ac8b0b181204ac5d481f117c20aec1ad8249074e107c62485a90d2a1cec36993a8898b0bec3e987c1094a131489e41598d5213e4365835d02b22f2c36b82e282b30b1c27c86d7073a0b8c0ac46d78e1a1fda365cae916420f2c2188af68d5f0af418a46a997262e141de853c8d3704f40958ec48d070f2c9464675a28a3f4c086466b97ee083461e46518ae2033a326c5a924cd097e12f878e8c870eec1d188048c574874446431d8b761a9439988850f820c743c7458b85a2473225ec78b24da12f20acc3c117ed04a6094815888132c04574840915ed15d667c81c48a7f423467940b38d3602ca297c3a3025614fa167c3e712d61fda158c35921520e72138c5bd22162e7a119c027076e1a5c00f80ad0076284c66c85910b1e1b4c11982b1196609c41674413a73220a41d942718e6632cc099848904e22d045eb82890fa612942868bf284e316ec24486a504e215f41f68b5b16d60a2426f84130fa509c62dd84890e660e8413882d30512161c3e987d918b21e3c40e82472112122a138c489185e30e420882708a1b15f41f6c83325890b3e1d08c3d18ba0b4c1a5813308220bdc3e987d90fb6207440f848b0a5e02542c5931a8563426c3ac8b7916d62dd4399813308221224138c507094a46f2119c23304e21d6415842658d4a122413242b1942e4c943448bd684e31ccc992879b211a122488484a517e508ce07f8bf684531f4c3ed878f0ede091c84491e6843b285c61e4033802e084a013c01f004e09c437f821d00662e7c5c98bbf06de1b8c3f8873323c22eec8fe8bb08067029416783ed00660dbc371839904661a3c1c8839705b603cc0a19157056100ce3998b4f07ba03547cf82291f7616ec60d838d04aa163c2448741006619f426e91a287db1bfc1f68b79250e163c7dd42cf8dfe0724502879b211a0b3c3e680c10a1a4c541cc82330d1e0e441cb82db141114de6768c388a1b1bfc9a78cb0859f307c28687f118c9087613880270dfe4d3c00f83a10aea2e7c5df82d30e66087459881d51f3e05145dd86ed10021f7c3f087cf1116091c1679398843b2e7c1a582d30dfe2efc1d0934f0a6e0de45dd857d0266285c99286d30f361e7c84687dd0fae4bc43e682f3028a030410e93c30dd242bc36c8729218a1cec35a82b28ba347a409993168aeb009c13886ff269e08aa1f6cc1f0c5a2d3a184c2d107060ed4184873c859f1a842ba403591a20b3c948858f006909c6013801f24c245841388c1f17261ccc052905d0f361e8440e84890916129460888a1183509c69308271177e1ccc992879b0912129444d8bba84e349841b293b10455009e00f802704e22fdc5c2873307da029426d8bcb06de1b8c1cc87f123c219f45f9864317d1136e5eb8b8507460b4c1a58433a3d204cc3cf87d703e20bca1f6c3ed22c22f2a1f6c3c104562e12138c01f09b610cc1388b9f17260dbc37191e11762412c20883511e39) (ReplayFast.packedGroup 6 0x4eb2072d26d23921afa06ed1450979034e0aa92dd1919033e060833c817337f4700844d1bf101de1c58fee80332cc40f88b4e801f006419b800e804f0edc058869f2166233c91084fb04a2057408b8113234a01dc072400f8032356405c9219003202e41f180270302474c09e93550d2e00ec0d380ad001e05e466f857b025a1a5c1db825b1d623afc75c8eb30ebe189444a88670cfe17c433884a11d76389c9b9880b0d7209dc08581011d5d02e600c845f004e006405c80cf18123124613834f05a61a5c1d4812b19b202b43698c4305ee10442b887db103e14c2067c0270032034c60b8697074a02b466c8c11025a443c36980ce81a702e40138019076e1a5c39e80ad02561b4c196879f0fae20c42ce8c35143e30ba05cc0270302006434b80ad19b204f42bd80b918123124621812b0ae21044781872506b63bca05cc01919b21b4c34b80ad004e02e460b8c11223204b406740b9803202e401340cf8ae21044950879e8173060409e8cd909f21a5c1db835902561a6c067872326e61afc12986b30cb202e2067c18126b5009e00c833700320edc00f802706d607dc1fb40278032356400c801f0d2e009c399825b08be02b466c8a130da6164406e866f01a62f846048c271892310c1d482d3026616ec24486a509be104c2088c4d0afa0fb406780cb223a135c3af8825112a1f5440d87cf10ce0be4251824d0c4e19fa069c0dd00321a5c5098591015a117c00f802701a6033c08d8c1717962ffc60886a50826143460d411b8032117c01380dd0cde336436986970e660edc1d08233186a0d2c169813304520bda069c0190d2e02b422f80270b7e034a06ec0190d2e284c2c780ad08be007c013909b0eb2033c2dd83cd01ba2f846048c49189a03fe065849c81bb006434b8027015a007c2dd845f1426163c84d80cf01a7034c60b8bcb04ca3042069c01908be08cc07f8bee8023083c06983ff00220aaa067cb6316e208cc5a74027803200ec0138b21244a3142013c019066e009a057d2c50246184a013c3e30032356422f803b183e08cc631401980321a1401340a18756092446a87f502360eac3fa87f7211a1e743e692f120ba070c02880a1012e04a2013c0192402009c057801917520e648b088e5173e0e945df835322321e6c41c817517761b7407986630272157c2bc879700e62ec2013c0af176e006400f836b004e2ea2057c0192402033c00c88e522c202bc6248c3511fa0972057c0cf015e02941d5814d078e04b40e3879b107205d41d580a5003204b40e3879f0aa20e6434786870dc6037436e870701e6198c3958729069215e4658867481bb037462641758b6e05d20a6c73300320e6433e9161184e446410c80a50f421e945eb881d0b7605320e9c9532231053629b86dd091603cc47f8c2e819f02bc00c92870b1e4584371801f0fe20dbc1b591e1019e0f1c0a68fbb0b76074c62f8c5524062fba0e9c027189a310c5f086a508250536057801922c2007c1b580cf078e1b8c1b791e10fe2074c5b88c5f18aa0554376814c83a70064057801f06d61b8c1b791e10fe21ccc1cc867d014a009c5b18c4d188616fc31a40cf984e009c61a40af803223948b08c63187a02941d580af025a071c3cd908d019e2164628934f01bb0d4c65840cf91ca458461e8cf316f102be00c88e518c6007c1b5802718a100ce16b92c702c2139c1b080cd026a00ca027c3b50ff218f201ac0350cba0aca019c30703550066067922500322ea401985a50d5100ce067922500322ea40c08027176d006606792250066302402785a524ca06a45e5838b0712307c16386a500322d3c95f8159183619245ff404f819e48946048181004e305a019c0cf244a013c06e85a90d2a13ec2d2926503521cec1c583890da607e495f8159262a00cc6138be118a202bc6264033874e0b1c65980330e66074c5eb8bf305a604cc0f882f31e7e1f4c44284a509864e620e9c733074e09240e982d30fd21f5c099828883a71ccc1d38c39026607c435284c51e7d00ce1d38c3d17ee19ac1698249026607c417a8cc1006634320acc3690c6d0376067804f244a03746248159184e074c6288733078e147c12382490a5a2f820e9c0cf244a309c37f80bf08d242dc8aa8be103ca1a8437480c1028a0aec1934159a44a0d94963909b2596333c5f080c10b56313462883cb09390376067804f074e48940c0802702b230d41a582d3077604cc0e982710e66103406e8f9f03aa317c0a286ed10021f7c3ce87d50f9e4e348f341d387761bfc05f8469216e45545f786a10dd203040a282bd0bf905660678181244a009c1b48365258e05841ec8ccf17de2414060827104920af43528cb50e66162c8dd404f874e033c91281d30e6608742d486950b4a1cec369804f0cde4c540ac8c2717c20b4c12481f105e90566912866f0861013e10e85a90d2a1cec369926507120e2c2d284fb03a61ccc1d380cf244a013c3658b6317c231342ca83cd0b7e09240f882bb0a0e056467880950976121c8db868282b30bec0ac87d284e70d5c4bc421d874e033c912821d04e6312461382d3262a10ca139c21d03a61ccc1d380cf244a06040138673186a0d2c16993a719f60aa210ec1d30e66033c912821d16c631242ca85bf03ca47a43d0879f0f4a1eec40e87d703e209cc33e80ad0916310a139c3a704e6)) (q (ReplayFast.packedGroup 6 0x2a624480a882631a1404940a9a5a614d42694033806604c4054819303f22f348aa90b7019a07b403c8ccf0436079c33480da83f31d6c3998033026207e45e3829b05522f2214dc75b006604c40fc8bc70326058c96280c109c2122437e88230dd2108485741f9826200cc0fc81a9179907e61e0875b006604c405485af029a2dec27d829b17921a547d881f91e9215841338d4685370f043ad8733006604c405485af074a05345bd92cb17820b1c1a885f71a2a351c6fa88910ffe1464261858c832704c40198add028e02a412383a5015204c40198add028e13ec5e6875b0782064c3508add0d2a16a435e813d0e761c8478f4131806602a4098829b22aa42dc06681ed00f2030466783bd074a02fc23486a10dd206a42d782ab09c20c04412882b0eda1e743ff885720ee1764092855f036a0d2416083e6855711bc5fd429fa2aa42dc06681ed00f2056c1f085cb00ba02ac46f429b853604c4019829f0eb6306405480330b5e138424482ab183a0b8c5ca8697015a15ec60985610a0e10442ec8cf516d10b8e07c8a0485570ef42e4816325964b142be8c0101820b041a8820d0ece343c22d8b94853f0a6c01982c1053d0aa62448913094a214214fc5af074a0ef41f58df50fea1384442851118310a6e0548131077a00cc14f875b074a16bc0a69265172a0e2c1c482bd04924afc0ac8c1d18021584177820d0fea1ff43e088350536176214fc695015200cc098814d09f60ef41d292651f6207e41c583891e92056414f88d507d20d445c4429f8fea1fdc442879d0a2207141358b94826300cc098829f028e2bcc6cc83bd05d22b3415e84750ecd0a7e0988247015104c6019813100d62be40848af282630e941de8033053e1d6c57c833702622e543ce82bd0fee0d741f3429f874a00cc2d7829f15f2245c098429f874a0ef415a86a503260cdc566429981621a64a0088ce806700cc054868505320a7c03a83e305521d6c1cc8bf11ab219f4635834285530dbc1da86e30e7e1cf48f08fb909623e1c15482ab055f1e7415042ab8a4e41da154cbed08222f9a150c85328790a7e14c814715ca0a7c4728aea853f1d6c57382890c5e214c3ce8d5911b50a66057800080eb0f842e58074851315bc2b08ae684ef130c4974271940a2b5a132c3d905ae0d8431b403391ca00ca03ad0b722aa0174066813503da079c1b78074848f13ec0f386690d221b1a019c0a91ab2099412383b524ca1d6c01987f10dc60e641b7867d23c2412c1388bb9176610447b54271843230dc6308c570b5a141c2b084e508461764428885d10721ffc2a193bd06360b8a132c24704ca1a14371836f1f7247848258f8704e22ee42088bb284e30ef415e85271a2909961de86e3073209944d04247848e1d6c1da9265028e0792123c2470d0a024c4628b1a848f1a14049824702122b52132c3a50b621a8435a92371122157c34040af8afa02bc09b80af02c601e40d6425d95aa042456d424793b60ad458d41938b6248dc448892f0326461a07cc5611fcd037e376868b108211b2054c0a901be03e46ac8a7281f302a406f8d59066e00ec54381091519037e054831101be356419b803b178e15845e6847f1a7d037e1888d590b5a0cdc01d80df0eb630642b084ef1fce34fa06fc2c5077a16b42b08d468153037c1f180f9015229cc8b088e50fe2155c53a8a7f00121bb43ad81f78ac212da054c0f901be02a453183e303ee2a344a581a900122a1c2d6821d8ac204520fbc75b056902a61d286e306de0f8c8b088e50d0a1fc48f08399001219f4054875b12c6086455740a9877a0f8c10e82bd27ee4eec53280a90dda11e207cc0df03ee03e45bd83e325521e744298233179a252c004856102b908ce3ad896681f30f8c3f880090b5a1b8c1b783e322c2239434291e107324aac33e80f90eb60d0c5f88beb013612aa07cd41f0b5a0e944d4910304ca03e45be41f781be091c12e875b07c609c400481f71b3202fc23486a10dd2340c5c48561046509c64a581f684bb0b147b44247848e4a1c2d483990cfa1d6c371836f058a0f8c3f880090b5a0974472826597724784277891b09562eca12ec2490f21091e1d288ed0e1d03e634586ed11121bf43ce80f920b908ce06384e9058a057442882a10f82151418c829e843b16b410e4229906a057210ec561220105d6060884881bf037c0ba875b03ca089457c41e591ca3564342839915d62b6c1478b1a82eb079451e8a3f1ab21a141cc8a3b02ea291433e860e83cb079456e82c5077a08746a78af2843b0cdc4d48acc83cb35649df8f6881bf037c0f28d99028e08743ad8685151908760a386850fcd079606f83e30b9e36640a383370d2a1a1496580090ad207943ad8bcd03ef340c5ca41e59f4a441c2c240df81be051c34281e50eb61f9a06fc1f701be051c0d38bc1066e0eec4d48b7a81bf037c0fbc75b034e07960a381a90d2a16a409e865f0e7621bc09687251d8d069e342814682bb13a447540df858a051c34280df10ba1ffc83988d5066e2e2206fc1470d0a0f8c0ae80df09d2167a06fc0090622172434a85a9027a499476b83890372076c02e84f301be4a14048848e82eb0b14867415d8ae627320a6c4fb01621a646a888ce8273346469b412389fe18fa08dc7030f51045e27f940a82270b4c1e1902482170efc18a410189f6) (q (ReplayFast.packedGroup 6 0x2a6a02ac3dd036e1bcc02a830a852f13ec1da869524221b9c36f814304ae0acc360865300a9079630386030e25069e26591c280eb48040d3830900ea0c240d3804d00b60c641de8d5922c20794a1e82f5052e214218cc05b0612069c0268005287a21743ff88d51ab22ada184c1a7009a0014183c6851ab245845838ad109662afc63f8afa85eb16b42b0827502aa351c57d42f395fa34e458d42e983262aa2150d2b714090a3e2d9910909ca27f2050c56d0141073e8cd8028809b480402640a18b6213943cc404d80b6001434282a1009a0284174828f06de0ef41da86e31ab2239439e91e10cfa08645de8baf074a1d6c0e7428f80860ed43718d590e7a0a3c56b42e9876a1b8c6ac873d051e2cba050c00500b61a14150804d16de0ab40c08a191ab223945da8c610eb60282156c147162d01365b08c47009a16cc0dec36f076a1b8c6ac873d23c22e9c33e81bd188101360268b088557024c58b42a18d0a1fc4000429b84920aec93542898ada2caa132c5110501073e2b683fc834715bc449413181262c2202dc05b01e2068c098800501e22cd42d9805b077e1d6c5e681a909f22f1c5e084e1039e2f240bdc56102f5073e01d8b7b03522f1c2be84c90e02171c35081cf12c904c6078826502620cdc01d8bc7179a50f42838d4310a5099602d80f1179215f409883110d2e0cdc34e80ad178e2f1420b856d214104c607881311786489402d413181e22dec0788005166a0efc0988547178d04c60788005166a0efc0d48bcd058e238c0989282848f014404b40f180b64894078423f8ada13c42ec41f9878a05ee0aa88c681e3356402d800502f603c208bc66d022d05ee2d9836f076a1b8c0bd873f073216a433e88e523c20d0c11f875b03f108fe5ee81bd17b505ee37183b50b660dbc90887f122c223948f083990cfa386c0bd81f91a720a845be917717a507e65c38bf117d606f6052819389d612aa0bdcbed17ea2e0c5ea8081814a0202098c0af0fe903c659c81310eb603c2098c6e3076a2c8c90887f1167a2cfc1578a04825329dc3ad8a7e81e323945a140af8b6603c204bc3ab283a025c0e1802f0251016e02d942f015d016e05783e300b62b740268bc6820f50bc0bd40af80b62b745e180af0eb62f340d48146815f001402d8b351786063456e405ba402016c0d38ae100eb1d6c0f2405b800a04c457083a511ca2bac02d868500020a2202dcab90b66176c3b192eb15bd00ce26784a4800b00cc002805b020e068c91280af17be16b403a8be30e661a146ac83990a0e2f745bf867d0325041e019800500b6041c0d1d2251785041e7c18d5906de29dc3428bdd16fe230c50287a10dc60e6440e867d23c234f45ed40858d161bb4445876b020d017686192a880b7001402d85cb00ba068c971808915ba051c04284688347017402d800500660994570405d844a016e002805b1f062b74a17806a80b700140198bc305362b82002c1f9034606f40028033053e455485b80cd03da01e40a280c10b960f8402e8f2700b602fc0f3922508d21a843348c07180a1ba408b85ad0602300c4138567084612d20fcc85903f1021627d90f90d5a441438e808483f300cc00281f9037a091c0d141f995de010c60241bd83f248940d181f9000a00cc60585b1037a2e2c0a68a13180a08fc2c8858f21361a942448bf90b0e143460341bd800a00cc0fc8c0b03460aac60281bd180e1a94244823f18060ecc412850725a508fe03e866d09fe178c056940b0a9a1a3c11f41bd800a00cc96280c10d4a0c043e581bc85574994352838b07124afc0ac8c070c922fe2029c053258906f696581bd17f107e642c800500662bbc0358337000a00cc577806b18160f2c5c5824924ca1a542d4839f0e761a94369910f05761e6c3cf87c1063a20c489e8bf921e603048cf8c06834700140fc82ab000a00cc0d184bf00764d546058c0725920cdc602856109de3a8c2ec41a3834607e400282ab8066489454141a383f200140199225034507e611281f885534a14434421b855a3f4c80341f98066001442c8aef00d60cdc54181a39a062e2a02dc0032226323a002c05b000a0dbc32381e7043619a43bf91550346401a002c05b006607e400283ad22aa05141328ad11296366405f8b0915f61a8423486e9037a1f143b5846c84cb091c0a341f9844a016e01981f9055241f402d421589120aec93b405b855602bc132805b1ab22eaa02dcc4f0ac2141c964836f076a1b8c3428399250e4784625867d0962311415280a50912108c208805b23420c0c6b18d5d0a9e1caa02dd1e100b61cac43186c480b7313c62284231852198c215821500b50aae05792c904ca0aac6ac873306de1a9437186850732478433e82e9172e308c6108507014a12ba174d39911161dac2c391f3091230fa083c5070ac20ba408342ab87961ccc057836f0dc61a146ac839923c2311c5d3867d1882029424483ab04920aac48042e989821502154cf8305510b8e2b092b8855300cc1548d591546340c5d542a983f200cc15442ab903220843c787bf06110aa66ac87f100120dbc15486a50d0a1b8c8b08a9d23c22a3c2098a9a85530dbc3528d03076a1b8c932916123c22e945cb841317450a6e342806a83f300cc7c19287073216a433e800100d62c1c9648b09161a3564283873315a2064e05284e1198d) (ReplayFast.packedGroup 6 0x9da0acc3c10e660e94428885310ba22143ce87ff2082071430b9283062e097a089c021151a4ad45ca40f1a64a2a349548b9481bf0e54004405380a6249c0028f27199e4c943ce87f710a650f4078829f1226044a055c68b210211f2029c053000a4c941d4879b0f3a22143fb88530156037ca1e800502da0562055c053244a0014992879d10a61fdc3cd88850752057c055816da57e0ee40b192c52596001423e83e909aa0d242d892550c961ba42af816d036601e4309415f800a4c943ce8853287a1fdc1d480ab02b3144c1ab83e881e311f45ea88d51739014e1ca81d502b6057c7cf85af06ca0354182802101e2014c14b815904fa0824992427d804209f45c8429782b2318460a8c33026634ca0acd43d10a61e74835810c81eb00145d391e901ea1e6a089c395188d037e912805381be044c39985b105a2014c96392cb0182311c2328bde80a700840ac829705ae2e9c0298b7e85af19bc2d891e90f361e94442874b125e1ba42d887331c3e119c282944a852f308c5d2829717b90b4601081591f3e311c5d380a523d21384244879b0f421e743f7881d10a6211c28a85d682b300147cf8c068227037c0108c4b189e2eac60592cb258a4afc7cf91e9185203041dc8be30f361f0414d40df8226037c01082d70e6615842d682dd05ea1e641ec83cb01be008416b87330a2213844448ba527060b440ac42f58ac216b43cc85ad09c2021461142dd97ba06645bf40df80420b5c39985ad03aa0d940a280df184606645cb42d78b5a00141b2808517f1044e28385610b5a14cc0108c4b1756302c8f481330f361e7c3ce883110a6044c2eb8497092a31143f785831b090a5e4a689b284cb16b45468085150107060f881c081f722b423640ab89f61a5407d909b09ce02ac6954113a682313a07dc69509f616bc00285a904ca044c07d8297172e02145d342978a2222243ce894d184a479c28380950b124b4a089cc2900422eac1248133075204041a681f11a46044a132c5af17c62f3c0428bdf01f703ec95f40ab81560b741ec815881e302ac41e402185ca0084026856105ca0b5c1328297004201342d6800501e2176c429885d0f3a1ffc46a93e50d0a2d7a132c8e5052e0b94010804d000a03c416b8b29287a214442e88850ffe099216bd22501010a5e1728021009a158417280210d9a03c20fbcc7f211e2352059d177152501566fb8a708043015401080b303ee239459941f780aa0084059808124ea2ca41e0836f0fe2013c59786e903ed02ce04086e306de02cc2af80210fe210bc8f08561175d08f62b08bbc83cb15845d340b38b660084040836f0fe24584472804f0dd2176c428908d110a1bbc5de8c7f1741025e48d8bb88043015401083b50102025c059855f06de1b8c027873d0e62193c35a87f919b502ce02a808106de1fc434288e5009e505c37485db128e214c8bb8b72812f020493a80970ac21fc45b04097810249d41da926516be16bc1504021876a0204010836f0dc61fc48b0868511ca013c39e86e903ca1a1c04b855f0e6224dc66d40979bee16cc2ed8f31128e214442980c1211a1e7450280b318fe3182019c733077e0eac2d985db1e6248dc13a885110a61d8c028879d288600cc04b40b395320a5c61b40358d6200d4a164021810249d42d98021079a0dbc3f88685009e1ba425b8561037a06ea027c3b50dc61cfc2c8873d0e5633741c2402191ca020493a80210ac21fc46274021810249d42d983b52572176c55188530f3a5074a08836b047a02540928695016613ec2d49211018212e425d86d30dbe4bd42078811091a050c1e2833d009e30a46278711004108f6551829706d504de1b783b5026e08f2057c3bf015d06ee2b08c46836b1e9c5d5419f813a026c596416582aa1e0209bc2d702ca04d40dd85f480ab020402a830506de07540af815b06ca0f7406a819f036a04dc184419f81020154182836f03aa0d941ee80d5033e4aec1c682f4860b07540af815b06ca03541ee807906110bd695d82f50219015604083b5060a0b5c0b0836102ca320c8558255042204d402a4305860e1a14371808106de0dd43d191e11eee13a41a8830486eb1b8c040836f0b9e47843b4436b8aba312a19ed43d0a0e45c2193c49915390c1e93a8080823b02741ed40819ab20b9403a86ff01021a140a38001023a0b9403a930122c20c2c19183070eb62c6c56d850916050c8e58f875b16110c2e564875b157d020617280750dfe1a140a38001023a0b9403a930101022b245868b1f00f60efc13a815522c22c0a040c11d0d0a051c000830b05ca01d498085cf034a4584000832305e6158456b808115fd0c2e3428001023a505c2ed88530f3a2144442814705ca01d41388205079a09d437781450dd21bc41798a05061501ee2b0807a86471584562431d812a16e2179c09300020bcc155430f877e0f1457d4271800209c415642058aa62b0a059c6030c0a02ca08ec2e500ea117c08e405d80ba17620edc6690d8d0476342800105ca01d40ed80d901ae0f741da86e322c21cfc1cc858f0d1e07646bf811d117e0814187431b85ca4c0403a41db85ca01d41ee81db0b1e4a1a18cd31910a507ee6f781fb08a6111ca2942278906121486288112841062671082271ffe40ea0c2c18503110c2e567868b15b50c261d7928a85eb0e5c8d942b389d2))))) (q (q (q (ReplayFast.packedGroup 6 0x2d6029816d036a2cb4489885d0ffe11f405a9261164d06d6029827502db00840d990c3048d03b60d480ec82af11f446a8b3681db169402980ed1666014c5918021164a04e6288936b111103b602985a504ea055a05ac0531666008459283a506ae0bf2019c4ef03a900be0178033016a1e8c2d785dd10a61e7419392a90116273c5d240b581da00cc0178053016a37dc2d9816d204e244c53583870dfe29e205ac0b50b5e280c95893ea81db00cc029802f02721e8c2d782b30bba214c3ce80ed064d04e6029802f006604e46fb85b302da37dc2d980bb1c9e015406f416d8042298c54384e102d904e609c80b5833e02d209cc5af004229445268a0303c5022e0108264806706a4029802f00660acc04580eda56a06d2045c053056616bc0108aa315060156992879b0f3a0b746cb403380a600bc01083a50066022c6fb805501da298a045cb33149a13a49e28cd280670ad40178021011600ca07dc5dd10a621743ce87ff20ee03ec82e408b870e37dc1df83a50b521a5493293451a123ec439d8389071a1b4c36d827f14fe4c940998a170f36263c68a8a750692098409c40339bee0e940c08a8d00660b1c04542b5a56a014c0178a5f078200845288133278a3452159cb29256a2952151c36b0ab2312a144c8e116450a0659e8b2d056a2dca084cb2302122cca123c9131695078e2ee885310ba1ffc0f1420989ca2d9a0f1c79d20ba41dc50280fb16e506ce5928a051695055e0108b2500b60ad45a8405189ca348201acb490ace2d32017c02f00a2048c010856d02ae02143cd879d10a600d4846816fa212244c5ee40358b66214c2ee8035110a4234489861f1895055e01084fb0b4a055c992879b110a4234884869517b619b40d48be302de1af20abc05b004a06a4605402f80a2048c2d985db10a61e74010808500a2048c2d985db10a61e7401093251716507404a802109f604040288b8b024616cc2ed88530f3a00bc088833100fa1394422412380a6008442f879d10a650f45b085af0bba176c26e856d16ba01f43368d610246322421384290f16456c0ab415f8f3602be846888508364bc2034c145069201a40d9405180a202bc0f1815e81db0efc2d980ed2649078e1d293250f3a1fdc1ab92e882bf00840af8b9503c6009402d41e38042057c5ca81e30ada25545c641e3874a0efc2d980210a16176c1a488510ec60a8c5c4415f804206a45c780350e3e016a057c15f015d03b63cd879d211a214c07685dc82bf0efc0acc133058e3452057c15f03020084104856d0ac2078c0ac85b30bba244c26e83a5181a02bc03e879b0ae9078e0f183bf004200d42a38c1883c70e1c02d415f870e057a0acc733074a0efc2d9885110a6056484681e30f3a41d412381d084130efc2d9820882cb0d2c0b2415f8b4a016a028c05300a20b5c0af8053264a15843ce87f708fa09d41448b2f11422c9a13ad32504bf1e743fb808e82bf014c010856d12aa2d22028c02f035201440af805305020f042d784fb264a04cc3cd898f110a0d24820874d0dd214ea0afc05300422c942b0856d07462d345a4807d0cda11ac3c582c701162d4494e887302ad022e0af8cd280a30b440298021164a097c2d78050805f014c010855f056600bc04585b30bb60466429879d0109022e2af8b47264a1e74429857d0c5e2d82042c085264a2e2a042ca05282204cc602402f85660b8c01785b30abe409c2ed402f8abe16cc7988053004200bc0288035093d014604282d4805f157c2d985db10a61e7479883bf04ea0144428818100420e9428581c3038a0464017808b05ea255c5c78b950bfe1ccc4a384890f1a12946ab42f5940a00cc60c42e38566157c02982d785a200845928b4b04be276c16ac05b006b3a841c68034856706a415942d1a04e4b0a159c55f00a6008416882b320ce176c42888530f3a21349928885211a008430f8b4685670b4426e855f05660b5c2d982d485bb4234442861e85af014c14090270c950a06992879d0fee169414042b38abe014c12f85b30565097e0108b2504be2d4216ac5db10a61e7416a42b38566176a168c2d10abe177c429879d09f60b567f891e685a3157c01085df10a61e7427d82d117160c74a0e42d18abe177c159c8530f3a3fc482e4297a002308a13eca7109de2ee20eac4770bb905b69598a8715060294958905c81f70e9c39983c105aa220c17e40df92362aba042c3bd010902a62d680a8810b0af46a3405380a6252c0424053810a0f842e5805302da037c2d6943d10a2214c41c879d264a03ec0ea416d810a014c1f18009287a214c3ce9325022718b400240fb83b2051407d40cf8f82033a042c053022605b42d88085264a1e74429943d0bb617742b684dd01be1e0c3d182b30d2a50e2042c16d0b6209f40ea83f1010909f6010878304ef2a0c132d2b5171502160108265010a4ad45c840858b6200842b092b9010a2e22132c265000d0756010800915060b8c5c5416d804203c43ce885302da1e0c1378aa282db0084078879d10a650f406f411380a6044c2d883c103aa0f042d8816d078216c40108a6304be0b1c0af8df484bf0f042d88209858e351a089c02101e2044c3ce87f710a609bc0478a7083ab4c94099879b0f3a263c442885306920c7a0b6c4e9059a37d20afc3c10b621ccc1d28d1507d614643fa87ef110a) (ReplayFast.packedGroup 6 0x1db418084d9084630fa025c507091216b439987eb104a20ec28385610766108c3a393bc809306a4008401b8d2a441a008c011009600d4049921924c601d400d805b15e6100457c401b802200d490c926300960004049801b15ce093c2008b1e80370044044834921920f3c1c98035243201d493183b10096024c0e893930036266c56f89d9159d006e57589d915b5004601a801b012601240088ae0809300d4049801b160e1c7c025401b8036004637f8010803700d402580010126006c573871f049d006e00d803501020044025809309f2012402d8acd03ee2bb2024c0350096004427c85b301260e84024816515f9012602585b30742059400d8011012600d427c8adf13b62b3a00dc03b0023012400880350126117c56d80350002024c58d804b00f60422008c011006a024c0258b070262012422f80988023024c01a801b00960bcc024801112622b5200dc049009600d40408001012602a457a8d3915da117c00d8acc8093012c01a809300922c6c38f8aea809300d4000809300922b9c584824f13b6073456b4049806a012c04981cd00922c1c04ccad1140a057c0844049809600d40e680930132020402d80491599012e01a80810126012c55d8ac30153409c489404b90b200d4049804b157e02a455c8035012600045628081157602ac102825f156d02ae01a80ab03622b22055c03501022aec0558011157902a601a80931586276c0e68ab6809700d404080010126173c05480d515de2bcc07d8acd140a1e74429804a81f7020446988b30d422be42708ee081ab18b406a8035012603ec01a809320c6138458d86cb15a9035601a808107ba035403f820f00b2118c01e81fe815300d40498061039a02a404c40fb960e238456840a9a0c613740f3868f03b5026601a809301f602a410481fd0131082604987f5110a13842888b1a8153024c2d785dd10a621743ce87ff04e207f458380a9054507f604988d504b903ee04985af15c22b2c57580cd01f5073634b8035010200042e7813d015a16142bd912082db47a456840d1892217b2066c4e115c902a6352879901521442030c075000a2aea01ad225005e117c01a802f019a13d403040cd839a00d6066803502da0444068416d82da00bc3a284ff036905b606680350b660a942ee885110a642343ce910902d9033608880cc83db0cdc017406180c20902088c03b005d033606680b188be00ba030c07d01621a64336811702221b0403091130a6601340a640cd819a00d20e6c241005d033601780cd09ba06d61db8d590d2e0a5466c869d0d8e15349868663083103362d985dd10a61e7482e8095279203040178d590d2e1a74066418989c21394606415b8a2a211a01ac02f08be00d2054c889111a1db40544035805e00ec01a8d59005d00d6017814d006902863378be3078630a201ac035005e1a5c056815b03122d7459c80a116c906260178a130b1e07b40178cd90db61a5c34e81d11016094c01486630311056e0178697015a056c0da805b16a202845a4415b805e1a5c056857b1426163c0ad81cd03db01e40e8839304a221e20adc5af02b621b20e6cf691f623e1c6e7902707de126c22782c117c900d60178697142602b42c78759213616bc0ad886d0b5e016c5a880350f31056e2708208821b0ee40e692bf0a2503465f1871f18950336086828500f2081a022c1e7216e455406880cd0d26056c0f6804503f90476073811c84db000415640d3878a034a098c001026109a61d493a684cb0eac20f4261a81a2302083c181020d093e00082aa848f0f0c14d424189f60a62080c14d020103b61df80ec80b306dc02c42378df61342113c05b179501d61728074809b0b94026406b830201aa049c1810125010e2498042828f06040a341ff872e22da0f1c0050d5505c61eb817083ab0f0c0ff41d1876e4dca0dac24f0009066e6358aae82470ea4091416fa85e11ec20b41238266048a0abc157279609a472a41579fd6518c81b402fa44a00ba0a0c5b328664c92091c5b30632176a084c5b30541023e03e84ff011d03f603e84ff180e158404740b58e662a8a057c19b04d901261df83a311aa0ff405787f4805f012401085af016a00bc3d181190bb900be05a8049005e03040108123010a1e6c3ce908d10a61f3415186ff02dd02d607e802f00a64e7c02480b5224600840a081331dad03f607e80490b5e00bc06080210b4a06a407681d10f521e74426802502d903f6024805302460aca076c3cd07922f8a05ac02104ed023e33685831bfe0da41134049811e01242d9802f01820efc0e887a90f3a37dc05a8021264a298a047c0490b6600bc06083bf03a242343fa8108809302d40298049149a23b40248053016a2934010880f1649012605a8053004201243fb879d25520902024c053016a00bc0608021011e0e94528809b25520124165890701fa1e841bf87bb046e09b205ac02f016a03b40ab416da64a016a0abc5b301820efc0e8908d0fea4f24010815702da16cc1df81d1211a1fd41ab901c82db13845c74157877e04261d282c707d503b62d980c1077e07443d4879d074a169499283bf211a1fd41f582c100b502d607680b502ae014c0b68b2d021213e43bb8b268213014c084415780a603b405a816d036a13e49b38156836b014c07680b50502276c144416d80422c945a589db00b5)) (q (ReplayFast.packedGroup 6 0xe9c0518c4b18461ccc35289fe8147092406085af014630a435284e10429028e502879b0f82091a047c003009a01140519265029a250c1cf86d3011e0c8c09680ab0eb6144c5fa8c1d06da2ef2055cc07174e0cb41ad81f123a9023e001804d014613ec0228101029a023c3ad810d17ea30743578bbc811f000c6038ba703e23cfc2ea84e5011e3102051c003008a028c3ad8c61009a30745fa806b064604340558bbd036a03542d784dd115e316a055c2bd049233bc1e940a3808a000c6278bdf188e028c0878b608147000c0268c07008a4b24623806b0646028c0da80d509ba22bc62040a3800601142708ba717be313c1e58733009a301c9648e1f0912028c96380c1129247a2051c04d180e2e9c5ef82490a3e3092022c6ff00060134022803b035213e404c80850a4a09b40a38aff15ae2b9c49e834b15e902165848043188d0116001804d008a016c002803b035202645c88c1507a22d32022c003008a00ec0d484f9013202142d780a3264a1e6c3d0908d103a44245f68b8317aa04540528a170a42211a051c5fb16b22dbc59f88f1165d02160268b610ab61bdc04240998d1a0adc1c88389046e102499888a8812b0b4c4ac40458006252c022829f1b3211a485b91550dd203040a280950a4a186c619822b1739025607a8c468047165c011407d83e20b4c1a6826880f30d3430c40658ac22322001c003244a0c6c00192250b5a50bc8e9814700ca486401d8cd900f61b4c26e85610bb22144846807d11920182032c0032432000c912885923a6498ca17814700ca016c0308aed15f20f0c0aa86ed1309019603c8065159e2bf422b8ade80f30ea455b8ac3157a01e4169834d0ba101961a6837900ca2baa03ecc7f22122b7a03cc06103e22ada032c2d3019608340694051a34e3f4c0fd400380ca0204001806500f21d6c1cc867d1ab21b8c34285ad06de478402785610dd201f402884dd0bb2214441c842323e101f607e8c3e80f30e64347867d1ab21b8c9758685076a16b4299807901020dbc8f0804f00fa137418187310abe1764429879d20ee049469a830d05b61b248df900680fb01f4028c533242a014203ecbb318d6315a03ccd590dc61a140a38c4b161a2eac2b080a506de47840278c450dd2028a032c0ab0eb6000c2d6806500f2137427f84fb028e23ba03cc07b00f2006c2b0813d0b5a051c58d8af915b647a428381330f3a1e9404c88530bb2125465e858c80f315840b685a90d2a169439d86d3034a232402d8005051e2d42032c56100ca13ec27f84dd000602ac3ad85ad019a176434e83b719b21a5c2bd88530da61b6c3ce81a520ba0254142828704a600a433186bf0cae081c03c844880cb000c055875b0a6601ec08b85a90d2a4d1439d82030db606cc336807d0b06502c35e9113002e01940d641b38ac21b4c0d284e50b5a1764429879d20ba025425c84bb083a123403c80290cc64fb20d2c8c91825045e001807b01561d6c08b816d8ac201ec2d680cd09ca138462b40cd8bb2214c3ce90770ee222bc60c8127172902ae05580030a66173c0d280cd09fe01ec0af85a924ca1a541cf873b0da605940e1879f106223248798aee82cb04b40ee415f8a66173c0d285ad028e2c1c5868aef03ba05b43998507017b1e6c3cf879d0fde20c442980bc819b02ac00180cd09f6051c5838b0d00962c12066c00300f6057c2d486950b4a033439d415f815614cc2e781a50b5a051c5838b05024e2b4207ecc6b174502ae05585a90d2a1cec36983370a66169406685610a0e250407e40cd8da6158428389411806016c002828f03dd02f694f85d88157000c29980ab09fe19b403e807b0c7e103c042879f1062158428381e101f902ae2d685610156336436982a50bb2214c3ce882f108a141c992852908223012055c5610b5a02143ce8853054a176204cc133267247a203dc45f0369000e03d80030392020429986ff007606a427c8147061e02640bc80cd0156055463f8cd70f521e7405e8af3140a2b3205ecc7f02aa0e84117834b05a60752001c07b000616b447286ff007606a427c814700c202f455e9139156e2b0c55c83bb127902f6472813d09f206a401d853308d21ba48aa8145003a35fc05e861b15fa2b3c05281990266321a001c07b0e8a16b429988e50dfe00ec0d4875d028e2c1c09e889511f62afc0308ad10006079c09981990c4219a439a873719a2332c322861082630e3465f40a38a0e108c24591ff277901ee47286ff007606a427c807b014615841df813109ba1384272815f0cda01f42c1863f2816469c8668c7a82bf30349dc8c2a826316b42ec88c710a2214c0aa908d0f3a44245e9805b23d22df2051c5610212023c152407b835213e401d86ff11ca16b403d80a3026215842ec84e1167a2cb42e986af169504c6429879d20ee04cc0d940a383ce11a405f90b722aa1a3c33486e90d4203040a28561007216b4051407b835200ec472807b022f15840474003800611a203dc5ad054a15842ec88530f3a217c23480bf216e455437486a10182051403d41098b5a1764428908d18fe308c1a28bce81f72144429908d0f3a31fc14b40d589fe19b403e8583022e178c242845926d2444a066c0cd02f62b7a055c5ad01522bf204cc1470a66173c0d28afb013207e2054c561068902662708147160d01ee2d6846d107e) (q (ReplayFast.packedGroup 6 0x19405593b90f3e1e9436980fd10620da48f0865b0e661d6c2c6929f1539043601c810100d6000c9128a3d147229140878a4a812b1ccc1e4810f075222e404a8a928213066c5384101800600e4a178705264a1e6c84688130eb6185207ec00315321d6c54740f98ac20172056d07b23cd02ae2d680f9264902861e2828a8073498c050862d00720b940018099007606a400485af0f4602b40558a67043a2a72056cb7f043a2f72055c5af0232176468181e4814300e400180990dfe00ec27c81a900121e8c05580a114aa2a3c2b081f881571e8c59c8561021102863d18009014204240f28c6f037502865af80e5165100e600180ab013200ec0d484f903ce1a3c07e80090b5a19a405680bf0d4211a437480390142299410e8a9281fb18b453040f58da60192055c0ad0006026437f803b09f206a400485af0aae02ac53c8a4f14ea13840bd40ab8aae03d405593bb01524f4a055c22f140602aa07aca5301522a4a055c3a106960f9c05587fc815b000c04c80090b5a06a427c803b0dfe02b423480bf0dd21a8407a84e914c202845be821d17a502861bb8cff014103d62d683a1058a13a406380a11a06275c5cd40a18b5a0d2c050807a819b1584277805c815b000c04c8009035213e401d86ff015a033459b8b7d17a60efc1658792819b13a41dd817b06964f3c03d856104521ff2056c0030dfe038404c8009035213e401d84e9018e02b406640e58ac21e22066c0bb023a3892056c2c5069608bc03d87fb0f0e067c4db40ab8ac2131a050c3770fea143c29c8772811f0d34254407b87424bb2005d013201211546f240038016000c912942f0001000e047800b00064894a17885900d6505c9008b1715ea253c58884ff015a01ec33e8c6b15ad023e0d4808f00160f543d9800325fa051c1568af523a62bfc1d4803b04622b5a047d225001501e61d580a5011e0712022d3450e0e42bc21381eb00520e2c11b400b808a01e4005875b0b4a117c05080e5000215f43f880ab0312304c2b685af01990396050804500f2169422f800b0eb6000c60e8c6107022ef2050c07908be1694005875b008a0284000857d0156039403e85af129e2eca072cc570b5e035627288ae8143011403c85a508be002c3ad800318c22ef403ec2c7045607c41bf8264801701e4022800300161694042845f0b4a01f43f8857d181630145c580ab0b62300c2b6812680fb4b2460381bd188d002e03c80030b4a021403c845f0b4a02842be85af01560a940058051915e2e8a005c89b0afa0b941d3807d23920804072800b25b6014461f8231184102ae27f866d0cc901f62d782a50156308443d81f10ada01f2055c3a7115e08c461f40a180f201140018c4f25921694623845f174e029439991e9011f1e843d2881d022a056c23340858002021203ecfdd01de46a40ab4079808a000c026808f00f200040a6807d0eb6028402d8b8715d6250c1ac86d3261e0df421840a1808a000c026808f00f200040a6807d0eb60fcc050800515f22d44344910e814301f41de875b011e01e4000804524ca250c36982c10142035441b810b1591028641b88aa80fb000c026808f00f200040a6807d00b62dfc5708943025604f48ed8fa880fb023c05087090626000c026807900020534932894301aa00c407a80ab00f2023c050800124ca250c001804d029a03540b294290f36423403e9109165101f6001804d00f2023c000814d0142250c8ed816528521e6c3e0813d1d821a54769870900620c4c07a87470796092403e820b04ce0a7203ec079011e028400092651286000c026814d23b60e241c58709067e1c9403e40f58bf21d7444b887481ab0e2c38481731b0601dc39283328143023c03c80010142016c5e78ae105b2250a050c003009a023c03c8001029a03f40508aef168e2fe45c58a0b02ca1bdca0840a180f203f402280a1000601340478001029a49944a1839f0da6035439980f516a6164c5cb40fd808a0284001804d011e01e4000814d000a49944a1813d073e1b4c8ed837301aa1ccc07a8afb172e04ac1af40f585a60594a14879b0f3e1e3c3eb82490b3a2b4206acc29161a034e1a793908147166c66c40798006013404780790afa028a03cc0790eb601140478cb7000601341f980d301aa016c5a88c0119d20bba06ac04500f21d6c0478cb701aa2e1c5ec82d3069607c413440d5808a023c65b807901a61d6c06a82ed166503560228079011e32dca0f86ae81a71d6ca0f8005257e0e2429e8b8717b249941a58cb117e101e6047857d0006013403c80a399b21a5c509869d015a1b6c2c8858f03a2094c01487070cc6059c35f4079808a023c001804d00f249941c492bf0146016c60580ab968e164c5c540a3800601340478cb700f2250c369857d020201f45cb82d3069a4c3a03ec4fb03e224b479f4079808a000c02680a300f2016c6058b47021e301203cc08f196e01e45bf807d179d01e6051808f196e0114050807917562ca45cb8961264a0ea439982d30f360504106834d0fba1e3c0a9815104d24c3c192824b049a07d40f986d50dd6180203cc045011e32dc0508249074e115c6258c23057601e2051c045011e32dc050857d000a028c5bf8bdd179e0e9c11840a3a58a03040518bab172e2e9435282d3091208341a68301104a209c96987e10a0a205c19240a38492) (ReplayFast.packedGroup 6 0x394004406191ca2942028c0cd0011013e03484e900d21754030804300060244975808101fa1fc41b78009009e1ba4028406980c216cc021800300f201a434280811ab24bac37183990fe20dbc05d8009010a025c71f8e430d7638f439883e50abe03ec2ec40858b6603e2034c061015201ac01c808508be023c03c85b307564aa404d805d0f361e843ce855f211a1e1c3fb80ad0eb60efc165907507ce2be40348104815b018401c8043010a117c047807925521e6c846932d181502a60878084811f010c01c80ac810b00e403c800300b602140478310810b018401c805b015201e4042875b03c502a6030804300720cdc05480ad972a1d6c5c540a9817a01e60308043000602446ac868525d6258c03580fd022a0f143f880090ac201e2048c0430072000c541875b1519018603080430072000c37f809900b613a4004808f8ac21332042c043007230146378b8a80c323942d980430072000c37f81a90132016c54380a9001101461e28084808748040289263285e01ac01c8043011e00045798061012a2bd4277845f0ac20174566408f90ee010c0288039285e0e545a583b10c16016c9318b51246a2c92021c051285e00e40018043072a2942028d20100a102160aa913a80f316cc2ec88c710a605540594051a4c650bc0358039244a010c0008af915e62bd41e684ef0ac2231c0aa91d315d9010e01c8003147e010c5434045822600e601c8045011e014403c8083022e01aa041c45f012101e6001808f00a2096c01c8079022e01ac05d8083022901e612d8051011e00e4172807902be021203cc08f0b5e0144022869512864d1436d814304ae00a433186bd09ba13cca12805d01910146022845f0072023c001807912c616bc0288097015a1d6c5dc8d3f0f361e843ce908d10a634ec0ae8b330abe0f7411e894f22222ecc06088a6815b16bc5d58ba50e66273c244879b0f421e743f7881d10a6211c28a815c812f000c4b180ad0eb6025a056c09d1749014601c8079008a117c2d7808f0d2a250c9a286db0286095c01486630d7a137427980510eb603545d94079824a1d6c08b8039011e04640848045015a16c43998078815b4aa43cd908d0b62017404d81bb265a2d7c1ee911101820b2405641258212000c01c8045011e117c08b8119024a0b2c05d809b25521e743fb810d0b5e033400481270cda322461b8c9300f1049e2e785031cc1049605d8c4b0b5e4fec6458078821300e404793250f3a214c3fb81330006045c022845f0b5e046406485d90cda15840048c8901fa0424399875b00f22a72084c2d3074e2a8c084810d0696099c97341198006088a08bc045021f1a544a193450db6050c12b8870819300e400185af115e2a6c3ad8aa8812b16b42d88b1e811f4864022c003016a0112032c0f519b1011601c809501921d6ca06808f008a0d0c954879f0f3a1f5c3fb806515d601ac1ac839d0256250c1be88a280cb0114064875b00720254a06808f06864aa43ce87f7021a2f640018065196e2fc400484ef019904361a5807a819b16b407c406581921d6c01c808f008a000c4a186d3142e01940868bd8819300e4047804506862f8c2d88733019201e45ee40c9812a00e4047804506864aa43ce885317c616c411f801b17b50246568875b15b50116047809500720b94001810f0eb616c402280cd15a201ac19689430f3e1e74369813d1062214c879886f047e03240044045821e1d6c0478095000603340228ba514c213bc08b4045811e043c3ad80cd0b620254001869507f6250c2d483890da64c94032879b0f3a00248468853137e08fc5948ba302c644442798045250a0244823410f811e025401c8261021e03345d588b115b5043e04a8039011e098400180cd021e2ee413e8117813a031c056410f811e00e45d5800312861b4c50b80651742043665b8008819b340c04a40bda60a26fa047c003016a023c01c942f00d6025405e800115962bac5728ae70b62033205ec395011e50bc00180bb0762025401c82e5272602f448e89cf0f36423419a8b87265a2c8a05ecb8101360cd2047c003011e02d666c80f50621023e01c942f012a023c000806b264a1e6c3d0879f0f3a1eec4188853016a02f415f843c817b2b6c56b87330b6204cc08b40b5875202d456a408fa85e02541ca91d3021a067c16183a923ce1e6c3d087870f7602f427787dd020a10f45938071011e18ec595410d812a14744df40bd83822cb205ac09b0381025601c80b500d6025405e8115021e000c1d4932502661e6c3cf879d1062214c08687330eb616c454e811700120c4465b896301fa09248f641178ac2141c1fa85d8821b00e404a80b5017a01ac08a810f00062abc55180a7021a00241888cb712c64fdc10f80fc821b000c01c8aaf264a1e74429879f106204cc2d685610a0e01942ec852b0da6126c66c8963155e086455140bd807201ac00183950002291452580070e6616c42b0850705ca00b405e9428816b025401c8003285e49944a18337021e0e7c369896300ca092400480b5259603f205ad3250f36285c05a91ec82030da409d872e81570ba4557409580720404035810d022a043c0018705282602ac0048311196e258c07e9325012a1e6a08ac00314821d6c525410f800604a204ac0bb0752092404a91ed01be322a055c03900064c9409985610a0e)))) (q (q (ReplayFast.packedGroup 6 0x4d1c06d4139880e36c40c78eac81b70b4c095936e819702d40658226801b36f40738f4b01b6088479b93291a5e00340754001800219aa00fc001003d04a60008292824f000466f412580024c52091c001276104660009384822f00049a7411580023d92089c001198904460008cb2821f000456c410980022a5a083c00114f903f60008b8481f700045a040f980022a8207bc001155903d60008bd681db00045ff40e5800230d206ac001184d03360008c3c819300045dd40bd80022d6a05ac001169d02ce0008b628163000452e40ad80022c2a055c001189102a60008c42812f00045c940958002305a049c001151502460008af6811f0004604408b8002307a042c0011601020e0008a6e810300045cf407980022cc203ac001176d01ae0008ba880d30004524406580022fba030c00118a101760008ab480b700045fb405980022efa02ac00118b9014e0008aa680a300045f4404f80022ec2026c0d702d5012e7808f0b08763c1a024c5a70bc901161ae8355151d010e1d282ce807f00045508a9706962a2a007c001001d00e615e9272802f471c2169087002e06b201ac69512861d8401f8d2a806737ac80d80f71cb500be0008ba903e23022008c011004f0004661401980020062010c0012715004e0008ba905922a82008c001154229bc15e8a7c800b000412c400384921982000c00100060122000c0030022000400985b1000a009c010802f006600d41d284e9087d00d6010802f004e000c045403395de08cc566402f800a000c3f34013800a009c01c8003151a302c57c826f10ba1ffc0094027800a012a000c3b123ea0002012c3dd02d608447f081e9068d004600085a50021008622f8000800b000400180b0800300cc0128027005e2b9c000942f004e00bc0128035159600e45758ae107820084002800302b100d601a8027005e0094573800100420014172814c806b009401c8027005e2bac010804306220112017c003005e00d418840458006014c565823315c1010e0128003008628f2013c021004e0012012c021000a00940018138804b0094019c18100420014172813d02560112012c0250066008400282e5009704f4099804580063b5a019c00303d9009601080050006004401280b5005d009e00182af2649009600180390022011458d8a4b012a00ca010c0390006008401a80250096016c5a18ab90b62009a025c04d00960f2c0018622809b012c0128003004200d403a8003006a04e455d404b8b5e00940018021006a01d401c8b511592009e5118928804b009c012805b0b66000c02a40278006008401a802500722bac0c6810717c5009600180250042000c0088035007250bc0258027031a0e1c56d404b80060f2401a803903462c32010c0210072012c5a18a4f000601340178b231572041c1198b38809b00840258a4f00722d0c02d8003066e085c59e404b809a000c010804b00ea0f2c1758003147229440838c7d14a9013602580210072000c52f804d1592041c599907f16c9012e001802f066e0084001802f0622013c0258d59000600bc43b9027169618345a3404f862235640328a50809b0c44010803914be013419b8b72809b16b400184ef06f61772010c003009a013c02c8337004200bc09e8ed700a204cc02d4059807250bc0768003066e00bc02c805b15d631f45f14059800600bc01c9415017a0682027c04d00060cdc010802f0fcd01360018093008a013403a8059009e01840ef805d04d90186001809300b6085c572404f800e013c51f404d800600bc18883b70d2e0184026805b01ea1cf2026c003005e26fc84688511ab221dc0264061800600bc1888061009e016a030c003004a000c01783110072013c6ac8a8c80bb000c2b0941480b3000c049803916362bac0ef8a4a80a3000c17540499ab2008201cc003007206a404940398072000c0288049044901460018110809f000c2b081228073000c02486ff0006044401c404d808a0024025c003287901160018001097e00ba021c311005d00e600181a70329000e0218003008a01843428039009a013c02c875b01021b8c1cc836f0fe219f48f080090b5a012c04b8bb903262eca025c003008a01643ad80610d0a012c04086e306de478432d80430fe2014202cc0610072013402780450d0a01ac02186e3073219f402c8097174a020c5d5836f0b6247840c98ba280b30184371868500960114021800301020dbc3f891e100124b242f780f8809f336434b82ff00b1013602280610d0a01ac025804f0086000c185804d0eb62dcc6ac87f109de0144599404d809e010c02280610d0a01ac185804b00062d7c6ac87f109de0144594403980c21a140258045009e00e4002804d0b5a01a43ad8b731ab213bc2b0805d166501a6030804d0b5a00e400286850096013c0218b5f1ab213bc2b0805d1651018602580450072010c030800508be023c04d806905961d6c1ee800309d216bc06690691092002442d8af880d300e40228043181616c4030800508be023c1ee804b0006026c2749069019a2bbc00482c902ea4442030c04f008600e45a8875b168d012e0228043000602446ac86850dc60e640a3867d022a0dbc3f891e1001216b4025875b01be02aa025c04300062a8c54e804b1535011637f803900b623940018039009e01140308043007606a404c8b251696) (q (ReplayFast.packedGroup 6 0x250c009802107120e3410181170db60f9c3fb879d01e21ccc029814304ae00a433186bd09ba13cc073802107ce1fec3da87870fea1f740aa815900e2040c08280c122220ae4004820b0cba1bb41228faf064a09ac169809680a704940298155041a202c88d87231fed01863428059a85e023c06a82d3024a09a419b802e804300841d4808e80a703d4113810d01f9010e06280c701f500fe073808a804f00040078069244a003c0008069001e03e40848027069200fc6ac86e30d0a020c8f0904b01ee02ec0b38053082239cc1f28e5c804f003c07c800f004e024c051800f05a6010c07b83bb0456020a021d3951285009e0078d59025e1b8c342836f23c203dc05d81672096014c2088e668003000402d800f004e042407c80b106a60eec0218d59025e1a1465880f68087003c0c0822500ba1ccc07c810907760d4c04982d3021a056c9874027804e016c000800500b201840218061013a02f4040809b028e045c3168110813b018409582d307760014010800f05621b4c4a1809880c30604002800f00d604cc047405980c2001402c804381da0d4c1dd804280b300140c0869a804f016c000802700c20b1404e805902810276002845f02bd018600280d5011e016686090330b39009e0028027013a02d41698059016601ac31683a7013604ac06d806080b300141658058816b023c1658096813b0354165808080270b340094099817638f4045c09d02ce01d202dd2010002022c66c86d300b64d5406980b480b750bc90c805b01ca03b407a89cf013a1e843c386a28117003ca1780bb00b6060404580e501da020408e89cf02560ea43d0879f103a1f5c253867d0d4e02243698349027a0bec1338e2c8117016ca17808b012e01d44e7809d0f421e7c40e87d70b3a1b4c7e886a6811750bc02d808b012a28143d0878718e5022e007942f02ce02ec0c0812b12d1016e007810901260b4c1a7812b075250a43cf87d705ee1b4c66c89c701050006061800f000216fca1792192402016c88587a910ee022c0418107129a024a045c8770e8a50bc045809502d6025a045c8770b7e022c88587a90f3a0572045c5bf22161ea43ce942f129a273c03a405b8212039407a80ed07be32a2000d219039206040008149024e0264066400183920604000810900ba041c1ea82b7041a3a2c0bc8f18800350bc0028001018a016c07280f509c616f4230405b878a00140e587ad0f561f1c3f0805b044e0b0c194405b87aa327c37487530eaa1ab42c792811b1e1b6c07940018232033402d808b0002072c169834f25b9030e00781690196030c22f811f023601640b68061011e35f409583a701364d320b6c11f06a64cdc3fa87f7211a1e746be80f080b3016404b411b878a03e402e8083012600fc3998d7d05a6190c095811a823f001407c81d300b9030e1e280c31ab2001400880f906a6010a061c3c50186023c049835302be010a061c181027a0d3c095811e80b70174061805a819705240c081c911ca1bfc04c80e1027a05e47418ead0256032a0b4c0d50392042400280ed06b2044c31c839d0cce0b1402c814188be03d206dc3c701b61ccc49181be826704ac04d8ec5214638f2094c7210d7902be00f813d02f902a60b482e102ed027e054809f011e32c41df83c1077a02d4045862d044d027e03e825b01ce02a404f802f002604cc1d380af038d02a604f849304b6039c1a48005017604a41d3816d005e004c0a08133038e38ac3d0879f0f761f5c17382f90da647843b280a90822394a0a0d1d11fa64724099814082db0d5c094c16d000a04940738a050f421e943c38cc902524984336808b0e6632249b2800882db124c12d80e70176027c08a8e3c82d7022c91a822682cf026c05280f6811b096c04d808c82cb05940c881871b190596713818b1b15058e0c5845d03223ada023d26d008d057e11382c5011d05769928226814f02ac07c80a7062a024a055c11501f20b0408340658156019467280e482b740cc041407ba64a42b403d4159862a04a20aac31501d901262e08577009105460a8840b1956112a0a9c35d06aa308a0a8c40b02a2113c21b8e1082a338242219052829b1b4c2b288c8828f0e942e1410d86960b4c1348cfb04c60432097c005028d03262b2812e80b3032402c913f0256053459581510abe15dc597850711924c94369879f1062250c2958411165905460a6812b05ca060491585eb149a13dc05d819f12d105361728181027a04ac89f93250f361e7c846855102a6054447481551d9e15dc0a68157976623345d74155a27e157c2b8922b17664cb45344153a64a14fc3cd415183022e642b88ecf0aee05e482a8b9c80b3032403c93250f364234007808302a24cb402c415189f233cc040414d86b64cea064c14d02a21594064894b25960164040873305a60d3c2dd930f264a1b4c28b87a51286119c03a41518b8a05342af88ba829b05340a881530b8a169c42c85e902aa05641ac815682b3140453341578b4e171409583a902ad05562e285a710b215fc09583a902aa0d640abcec70be60e240ec81451c2505565d186290a922e920a9c00f01060ea41ad832a82a30b940c0813c829b04ac1728181027a3b3a0a3c00f010502fe23486f9017e19543e481e6825f0d64097889e828338d471782431b1502be3d0879f0f761f5c05740db8256) (ReplayFast.packedGroup 6 0x169c8bf87410db61c841c680290cf616642f3400181760004009800c800f490419b80148007001c007800509f24bac001866323a60064008845f03a219e435940198006001c002894324ca1c8c01387210e2a0e2c1c488a48023000400991c90176003601f8039006239441b4802f06ae396a001c00d00061b1a006c00d000e00148e9868f0d0e04ec34b8695001e0da439586db004e000405d803f113a00447328e59045a396a006c007000a474c34b869525d6003c01c4007800617ac00386b50e4245fa003c5810afe157c0018049248237842d38007128645fc80a873f003e04f43478687073e49b48be8019037200ac13d800d028a05e409d81c30e561e7c1a4924a8057008405d80871b1638d411d8e2a801b160400f857f0abe49046f0827b001a070c3cd879f211a15440158eb71d5e08ec0cb402b80562d5427c814b02ae310420a8c0e80572d245ae807d165500662c0857f000e250c8bf80ef0006378409e801f005604b400c402b825a012a00cc0191e1210dc78240198882113477f400d987e30345b380c918a5001e00186db0dc21c949208de1006e182410d40038d7200643708003000a13dc280924109fa21f420b8021000e15dc2c0917d010e1122003c6b70006001427b8501248213f443e80210b4e00643708417101a009c35c802b000d000e00c86db0dc2009c35b86b923a6000c2d384f70a02490427e874110fa105c1c58389071e0084015800d000f2984003400d8aee0032015d1f722f9008604692f8800f001c80888068037021c057400d8bc21c5c392833f0682182433b8120800713e48e980190db61b8401386b707321ae4007800d066e006c93285a900220e2c1c4838f0042000c38b833f0682182489286770b46152c2e681610b09000e00880010e5e1ba438492150006002400884230ac640b2001c051009e000c02a402186d21c9409e80871ebe3b147b08dbd08ba06e2006c00f0d6e00048e980190db61b8401383990a06008409e80391426163c0158725022a07441c9867904a205fc3048ca708e20032015c6b70732474c010800f00720edc09e801f000200ac00c86db0dc21ae401d871703a219e4430403b8e5e450409d8339067634a2010c00f00321b8428186b70002474c01383990d720da46448583020219e40e880bb007605843be8020807700240008011007e02ec7328e5b1c6e398c11685391cb245b472f40198d6e0e643538cd9128645fc007800500720da48f08018807302ec000803f003e04f47148099025602d2013c6e10ad500664a1917f002b003c28140078842201c21c8445205100060138001002a0a44049801900d24b2c003814d19b1006600a8001076e1a5ca27874080030064034800125d6020c00c803900ba00ec07c83c10862024a01dd1d30032016c0344039844a005200cc019002a366401340198106005402e87330b7600641ee922501f2009c1b492bf000e426c963858f0b32036406b80390126066407b80dd04e500e60b08369065e429409a81af035628a42c18e568033005401c80f7072a041c0418011003200ec1c5926480770da40b083d9049201742dd84250682082c37486a5079618ac3a7403981060054052803b244a017408383cb0e66020c1d580f900224a6401c80050f6e4b1c1b483d902c2033a01dc05d0b761ccc041867d000a0e6465b80930332001a00ac03b244a005201dc0f90162010407b80150076041c002845f026e020c20a8092807702c401d805d0b7e0f3402080f7002a0a3400292eb196e024c07f80068077010407b8043051a00ec04180bb014a00f2021c04101ee02c4083929d0362498400380830a120422020c01501621a1491280f9066e020c04982c702150056020801501ee01a402183b10c9a474c049921105b20422021c68501f201a419b8083117a024a00ac04100d202c400a80070b4250c43d480930f3a28146ac8082802b00548868004802b02c4034804301f2124c029809306b2029c22f801480a701746ac8083014a50743cd908d1afa4bac0844043a3a61ecc084805d1afa1ea43ce832d2402024a020c0b107920f141e681070212498402e403d8162041c070805e8043010c01f8e24802b020c07c80f7024632c2002c001004e001400f8685003e50bc056801505960cdc0874015803e50bc056808501220d2c03d4005a44a009c07380190042001422f80aa800b009c00c8005024a039c0108697002a0a14231804122e646c401e902120321284032403d8d2e0edc1438253050a45cc23180e70d3a33649d0928507f21c8c36d872501d21afc01485030cae120200ac1250d2e0edc00a803d00fe0a0c109825126ae374c66c8723121100f61db803d2741010634b82851cb645cc72e869d19b201043928e2d0a46398a010c00501ce014c0928013004200c405d803f00b241147e991c9276a364202cc06b010201d41dd8d4480a700140298075012e02041d88fc1014201e2029c0e705920262018c095013e025a00cc1a9066e009ca178061000a00840738013024a1a549329345128601641c4838d04061b6c08983e70fea1fdc3fd908d0f3a1e1c3da80f10e66014c0a182570052198c35e84dd09e605540ac80710206030415c820b218a1974122803100321bb49788009028a42ba030c695285e039c342812500c20cdc93293450352))) (q (ReplayFast.packedGroup 5 0x101c09c8363029e052c1ac8b44801b004400f8007000200149208de1001a15fc043801510b200940138019001e011200cc13d003e006401681b900de02e2013c0070002001400a9241002202ec00680250afe378409e8029008e169c05f8859010e007c00186630e421c6c079873f05c20e3405b8a61004e003c019402980020014001812922fd0046001869500221af2012c001000a15fc0018024802b0004002800d0afe169c00180150bd200d4012c41701de18c48bf4015802a0004002804902f2001c006857f010e49046f085a70bd204f401a801f0026060c203815309da011200ac001000a00342bf8049000e49046f0880d202a50bc9368721010e004c0a880670c81004e09e80bb003e05e45aa81b90042389a006c0010bd60012003c001000a14042f58001000a14042d38003000e1cfc39086c4800f0004002850100061b1400080050716198c390871b22fe03cc368859704f10006003868f0d0e04ec00085a7002a00349288013004a198c390872701e61cfc16f8389067e0d0403180a8804b0034000850100061b12009c00d24560002006c0070d1e1a1c000802500521a5434b80bb002a04ec97584f9000600340098367004e44fc070808701d5004e397857f0aee474c009400d800e1a3c3438001004a0034014c581020100360038695004a1a5c00085a725d6000c362913f23ee12b4043819d0019009600085a7000e1aec33180f30736165c2f440158002169c003868f0d0e04ec34b869525d6000c2e2840304f60f6409e80bb002a19b435d86630c66179407980470e421c9c17093711b521cfc66a838d016d005600386950002100c975813d04f6216434b800324da009453086c5027e12b40438015037237b43bc8dd2802b02ec7758e2d1dca00546d04027827a00b40144025804e000413d80070d2a1a5c05d92eb080604f41ec85c50b4e1a3c343813b00061b1409f84ad008e009439f91d7005500960db80070d1e1a1c09d80030db61ce4079817104aa0092015c38d07b201dc02682b8805302ec5308ef11dda3bbc716874701bd009e000827b000e1a5434b840325d62164347868702761cbc2bf857700270024077872b0da61cbc2af801f027a49b40438013005a0064013807311922a12013cd9d047236b200cc0bb1c5e368c77d8ef3002b11540104013810e007c00780bb003e01b43208f731b26019c1788020801f0d741ad8c030a923012000d1d325d6001c34b800f0d2a49b4000400d827a02ec22481b9004238a2003d2eb0006474c36186bf0cda001c8e4800d0022003c00040118cc619a4001894324ca1b6c1c681ce801b000c35f86630cd2) (q (ReplayFast.packedGroup 4 0x45fc39f86bb01e6008c2f24003800e002c1b8800d0022000400285a70b0249446f0800323ee002400b86bf000a490405d85eb095a49b400780211c8e38e411a8e3c801f158c2aa400b800200142d380070b0249046f0843523ee002c43f872f0d92086a005c001000a001c2c085a70bce16642f580030cd2198c35d85a700150036008800101c60012005d17f0e821b6c1c686ce800f0004002913f000200142d3800d001e40543928007248250bc38c872310b237840b791f7010e05e4009800b218a07ea008c001227e0012007c001000a37841b9800c8017007c09e800f001600440b18dad08a23692008cf0d1b561154781400b8176007c016806f0022002c70e8d951b6e0c8408e4011830e148c6d9400f8176007c09e81b900420594719400d801a000400284f7003e13f40038de10b4e04f4044800f002215dc2f080190d0e006c0438014803705e400e83dd01a100660068089001e006400186be8033000400285a700061aec3318741071204c2008c00d000200146f0800709ee13f400d400f801e00040028de1027a000400285c5036e003427b801f09fa001c2d391f70bce004400a801d194e0e243a0873f0d0e0a9a00ac407030a04e2008c0570552075a007c001000a003427b801f09fa001c6f085a723ee00240bc813d010e) (ReplayFast.packedGroup 0 0x1000a169c00385810016000c331871d0e46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36054 : (runProg 6 (evenMask 217) (s36054,get4 s36054 0) p36054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6175 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6179 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6235 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6347 := (m.poolC false [15, 63] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6651 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 58] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 27, 58] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h39 h42 h62 h80 h88 h103 h120 h124 h126
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u106 := (R u42 Z2136 42)
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u45 (R u42 (R u14 Z2336 14) 42) 45)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u128 := (R u126 (R u124 (R u120 Z3301 120) 124) 126)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s36054 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z3620,Z7578,(R u1 Z7 1)⟩,⟨(R Z930 u84 84),Z4551,(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5597,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2505 49),Z6833,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z189,Z3868,Z189,Z189⟩,⟨(R Z1142 u88 88),Z4826,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1868,Z6022,Z1868,Z1868⟩,⟨(R Z2757 u56 56),(R (R Z7038 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z377 u16 16),Z4080,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1344,Z4997,Z1344,Z1344⟩,⟨(R u120 Z2076 120),(R (R Z6330 u16 16) u80 80),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 Z3031 124),Z7249,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨Z565,Z4370,Z565,Z565⟩,⟨(R u29 Z1476 29),Z5422,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u124 Z2287 124),Z6622,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3373,(R (R Z7449 u16 16) u80 80),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3679,(R Z7638 u88 88),(R u65 Z30 65)⟩,⟨(R u20 Z992 20),Z4603,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1765,Z5653,Z1765,Z1765⟩,⟨Z2522,(R Z6873 u128 128),Z2522,Z2522⟩⟩,⟨⟨(R u14 Z264 14),Z3983,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1172,Z4854,Z1172,Z1172⟩,⟨Z1943,Z6106,Z1943,Z1943⟩,⟨Z2787,(R Z7095 u88 88),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z447 65),Z4195,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1380,Z5050,Z1380,Z1380⟩,⟨(R u42 Z2150 42),(R Z6398 u128 128),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u124 Z3092 124),(R (R Z7299 u16 16) u80 80),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z599,Z4418,Z599,Z599⟩,⟨(R u29 Z1501 29),Z5453,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2326 109),(R Z6752 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3455,(R (R Z7470 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3722,Z7690,(R u65 Z69 65)⟩,⟨(R u20 Z1008 20),Z4740,(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1824,Z5711,Z1824,Z1824⟩,⟨(R u113 Z2558 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z300,Z4009,Z300,Z300⟩,⟨(R u20 Z1206 20),Z4927,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨(R u39 Z1978 39),Z6179,(R u39 Z1978 39),(R u39 Z1978 39)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7188 u16 16) u80 80),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4220,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨Z1409,Z5230,Z1409,Z1409⟩,⟨Z2210,(R Z6462 u88 88),Z2210,Z2210⟩,⟨(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R Z7404 u16 16) u80 80),(R (R u126 (R Z3208 u125 125) 126) u128 128),(R (R u126 (R Z3208 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),Z4447,(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z693 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1557 29),Z5509,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2409 109),(R (R Z6783 u16 16) u80 80),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3536,Z7492,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3773,(R Z7753 u128 128),(R u65 Z127 65)⟩,⟨Z1099,Z4799,Z1099,Z1099⟩,⟨Z1846,Z5806,Z1846,Z1846⟩,⟨(R (R Z2649 u56 56) u60 60),(R Z6974 u88 88),(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨(R Z350 u103 103),Z4055,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨(R u93 Z1299 93),Z4968,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u39 Z2032 39),Z6258,(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨(R u126 (R u124 Z2983 124) 126),Z7221,(R u126 (R u124 Z2983 124) 126),(R u126 (R u124 Z2983 124) 126)⟩⟩,⟨⟨Z544,Z4325,Z544,Z544⟩,⟨Z1442,Z5262,Z1442,Z1442⟩,⟨(R u42 Z2243 42),Z6542,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3317,(R (R (R Z7428 u16 16) u80 80) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),Z5537,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2466,Z6808,Z2466,Z2466⟩,⟨Z3575,Z7532,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,Z7590,(R u1 Z18 1)⟩,⟨Z934,Z4556,Z934,Z934⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5603,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2509 113),Z6842,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3882,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1146,Z4832,Z1146,Z1146⟩,⟨(R u45 (R u39 Z1873 39) 45),(R (R Z6042 u16 16) u80 80),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,⟨(R u120 Z2763 120),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z386,Z4086,Z386,Z386⟩,⟨Z1355,Z5006,Z1355,Z1355⟩,⟨(R u45 (R u42 Z2089 42) 45),(R (R (R Z6347 u16 16) u80 80) u128 128),(R u45 (R u42 Z2089 42) 45),(R u45 (R u42 Z2089 42) 45)⟩,⟨(R u124 Z3035 124),Z7259,(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z573,Z4376,Z573,Z573⟩,⟨(R u93 Z1484 93),Z5431,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2306 45),Z6690,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3399,(R (R Z7453 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z7646 u88 88),(R u1 Z36 1)⟩,⟨(R u20 Z996 20),Z4620,(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1800,Z5662,Z1800,Z1800⟩,⟨(R u49 Z2530 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z276,Z3992,Z276,Z276⟩,⟨Z1191,Z4867,Z1191,Z1191⟩,⟨(R Z1949 u46 46),(R Z6122 u88 88),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2815 120),(R Z7113 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u42 (R u14 Z466 14) 42),Z4202,(R u42 (R u14 Z466 14) 42),(R u42 (R u14 Z466 14) 42)⟩,⟨Z1386,Z5211,Z1386,Z1386⟩,⟨(R (R u42 Z2157 42) u46 46),Z6410,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R Z7305 u16 16) u80 80),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z611,Z4424,Z611,Z611⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5459,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6756,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3462,(R (R Z7476 u16 16) u80 80),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z88,Z3738,Z7705,Z88⟩,⟨(R u29 Z1044 29),Z4746,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1828,Z5720,Z1828,Z1828⟩,⟨(R u49 Z2586 49),(R (R Z6941 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u39 Z319 39),Z4014,(R u39 Z319 39),(R u39 Z319 39)⟩,⟨(R u20 Z1213 20),Z4936,(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨(R u39 Z1984 39),Z6198,(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u49 Z2895 49),(R (R Z7192 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z518,Z4235,Z518,Z518⟩,⟨Z1413,Z5237,Z1413,Z1413⟩,⟨Z2215,(R Z6482 u88 88),Z2215,Z2215⟩,⟨Z3232,(R (R (R Z7410 u16 16) u80 80) u128 128),Z3232,Z3232⟩⟩,⟨⟨Z724,Z4466,Z724,Z724⟩,⟨(R u29 Z1567 29),Z5515,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u109 Z2421 109),(R (R Z6787 u16 16) u80 80),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3542,(R Z7500 u128 128),Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z141,Z3816,(R Z7775 u128 128),Z141⟩,⟨Z1111,Z4803,Z1111,Z1111⟩,⟨Z1852,Z5939,Z1852,Z1852⟩,⟨(R u124 (R u120 Z2665 120) 124),Z6984,(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z354,Z4064,Z354,Z354⟩,⟨Z1310,Z4974,Z1310,Z1310⟩,⟨(R u39 Z2039 39),(R (R Z6294 u16 16) u80 80),(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨Z2999,(R Z7231 u88 88),Z2999,Z2999⟩⟩,⟨⟨Z548,Z4331,Z548,Z548⟩,⟨(R u124 Z1449 124),Z5271,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2249,(R Z6567 u128 128),Z2249,Z2249⟩,⟨Z3325,(R (R (R (R Z7433 u16 16) u80 80) u88 88) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4514,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1629 u16 16),Z5546,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2485 u80 80) u128 128),(R Z6817 u128 128),(R (R Z2485 u80 80) u128 128),(R (R Z2485 u80 80) u128 128)⟩,⟨Z3591,Z7546,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,Z7605,(R u65 Z22 65)⟩,⟨Z980,Z4570,Z980,Z980⟩,⟨(R u42 Z1723 42),Z5612,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u113 Z2513 113),Z6850,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3886,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1152,Z4839,Z1152,Z1152⟩,⟨(R Z1920 u103 103),(R Z6054 u88 88),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u120 Z2772 120),(R (R Z7074 u16 16) u80 80),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z402 u88 88),Z4099,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1359,Z5015,Z1359,Z1359⟩,⟨(R u109 Z2128 109),Z6358,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3045,Z7274,Z3045,Z3045⟩⟩,⟨⟨Z580,Z4383,Z580,Z580⟩,⟨(R u93 Z1489 93),Z5437,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2314 109),(R Z6719 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3428,(R (R Z7458 u16 16) u80 80),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,(R (R Z7659 u88 88) u128 128),(R u1 Z42 1)⟩,⟨(R u20 Z1000 20),Z4691,(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1815,Z5671,Z1815,Z1815⟩,⟨(R u113 Z2550 113),Z6909,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z289,Z3998,Z289,Z289⟩,⟨(R Z1196 u88 88),Z4889,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1967,Z6138,Z1967,Z1967⟩,⟨(R u120 Z2822 120),(R Z7176 u88 88),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u14 Z476 14),Z4207,(R u14 Z476 14),(R u14 Z476 14)⟩,⟨Z1391,Z5217,Z1391,Z1391⟩,⟨(R (R u42 Z2162 42) u46 46),Z6422,(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R (R u124 Z3104 124) u128 128),(R Z7336 u88 88),(R (R u124 Z3104 124) u128 128),(R (R u124 Z3104 124) u128 128)⟩⟩,⟨⟨Z615,Z4428,Z615,Z615⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5468,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u45 Z2385 45),(R (R Z6764 u16 16) u80 80),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3467,(R (R (R Z7482 u16 16) u80 80) u128 128),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3758,Z7734,(R u1 Z99 1)⟩,⟨(R u93 Z1076 93),Z4771,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1832,Z5746,Z1832,Z1832⟩,⟨(R u113 Z2604 113),(R Z6947 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z331,Z4027,Z331,Z331⟩,⟨Z1254,Z4955,Z1254,Z1254⟩,⟨(R u39 Z1996 39),Z6211,(R u39 Z1996 39),(R u39 Z1996 39)⟩,⟨(R Z2942 u125 125),(R (R Z7196 u16 16) u80 80),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z524,Z4252,Z524,Z524⟩,⟨(R u20 Z1418 20),Z5246,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨Z2235,Z6498,Z2235,Z2235⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7417 u16 16) u80 80),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4471,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨(R u93 Z1581 93),Z5522,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2441,Z6793,Z2441,Z2441⟩,⟨Z3555,(R Z7506 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3843,(R Z7802 u128 128),(R u20 Z160 20)⟩,⟨Z1119,Z4812,Z1119,Z1119⟩,⟨Z1857,Z5978,Z1857,Z1857⟩,⟨(R u49 Z2682 49),Z6994,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z360,Z4070,Z360,Z360⟩,⟨Z1327,Z4981,Z1327,Z1327⟩,⟨Z2048,(R (R Z6306 u16 16) u80 80),Z2048,Z2048⟩,⟨(R Z3021 u60 60),(R (R Z7237 u88 88) u128 128),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z556,Z4347,Z556,Z556⟩,⟨(R u124 Z1458 124),Z5280,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u42 Z2257 42),Z6578,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3339,(R (R Z7437 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u20 Z894 20),Z4518,(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R (R Z1653 u80 80) u88 88),Z5558,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u49 Z2491 49),(R Z6821 u88 88),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3596,(R Z7551 u128 128),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3671,(R Z7633 u88 88),(R u65 Z26 65)⟩,⟨(R Z986 u84 84),Z4597,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R Z1760 u106 106),Z5624,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2517 113),(R Z6862 u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3974,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1167,Z4848,Z1167,Z1167⟩,⟨Z1931,Z6070,Z1931,Z1931⟩,⟨(R u120 Z2776 120),(R (R Z7080 u16 16) u80 80),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4104,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5024,Z1368,Z1368⟩,⟨(R u42 Z2140 42),Z6374,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u124 Z3082 124),(R (R Z7294 u16 16) u80 80),(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4399,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1494 93),Z5444,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2319 109),(R Z6736 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R (R Z7464 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R (R Z7672 u88 88) u128 128),(R u65 Z65 65)⟩,⟨(R u20 Z1004 20),Z4734,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1820,Z5693,Z1820,Z1820⟩,⟨(R u113 Z2554 113),(R (R Z6932 u16 16) u80 80),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z296,Z4003,Z296,Z296⟩,⟨Z1200,Z4923,Z1200,Z1200⟩,⟨Z1973,Z6162,Z1973,Z1973⟩,⟨(R u120 Z2872 120),Z7183,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z506 u78 78),Z4215,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1402,Z5224,Z1402,Z1402⟩,⟨Z2198,(R Z6446 u128 128),Z2198,Z2198⟩,⟨(R u126 Z3202 126),(R (R Z7400 u16 16) u80 80),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4434,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1553,Z5480,Z1553,Z1553⟩,⟨(R u45 Z2395 45),(R (R Z6779 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3528,(R (R (R Z7487 u16 16) u80 80) u128 128),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7742,(R u65 Z117 65)⟩,⟨Z1091,Z4775,Z1091,Z1091⟩,⟨Z1836,Z5774,Z1836,Z1836⟩,⟨(R u113 Z2614 113),(R Z6959 u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z343,Z4046,Z343,Z343⟩,⟨(R u93 Z1286 93),Z4961,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u39 Z2002 39),Z6238,(R u39 Z2002 39),(R u39 Z2002 39)⟩,⟨(R (R Z2968 u60 60) u62 62),Z7204,(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z536,Z4318,Z536,Z536⟩,⟨Z1425,Z5252,Z1425,Z1425⟩,⟨Z2239,Z6526,Z2239,Z2239⟩,⟨(R Z3263 u125 125),(R (R (R Z7424 u16 16) u80 80) u88 88),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z773 u80 80),Z4478,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1591 93),Z5531,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2457 u16 16) u46 46),Z6800,(R (R Z2457 u16 16) u46 46),(R (R Z2457 u16 16) u46 46)⟩,⟨Z3568,Z7516,Z3568,Z3568⟩⟩⟩,⟨⟨⟨Z178,Z3856,Z178,Z178⟩,⟨Z1128,Z4817,Z1128,Z1128⟩,⟨Z1864,Z5998,Z1864,Z1864⟩,⟨(R u113 Z2720 113),Z7014,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z369,Z4076,Z369,Z369⟩,⟨Z1332,Z4990,Z1332,Z1332⟩,⟨Z2071,(R (R Z6318 u16 16) u80 80),Z2071,Z2071⟩,⟨(R u124 Z3026 124),Z7241,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨Z561,Z4352,Z561,Z561⟩,⟨(R u29 Z1470 29),Z5306,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u124 Z2276 124),Z6594,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3353,(R (R Z7444 u16 16) u80 80),Z3353,Z3353⟩⟩,⟨⟨Z926,Z4534,Z926,Z926⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5587,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2496 49),Z6829,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3616,(R Z7570 u88 88),Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3632,Z7580,(R u1 Z11 1)⟩,⟨(R Z931 u84 84),Z4552,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5598,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2506 113),Z6839,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3875,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1143 u88 88),Z4827,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1869,(R Z6026 u128 128),Z1869,Z1869⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7053 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨(R Z378 u16 16),Z4082,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1347,Z5001,Z1347,Z1347⟩,⟨(R Z2078 u103 103),(R (R Z6334 u16 16) u80 80),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 Z3032 124),Z7250,(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨Z567,Z4371,Z567,Z567⟩,⟨(R u29 Z1477 29),Z5425,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u124 Z2288 124),Z6630,(R u124 Z2288 124),(R u124 Z2288 124)⟩,⟨Z3375,(R (R Z7450 u16 16) u80 80),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3680,(R Z7643 u88 88),(R u65 Z31 65)⟩,⟨(R u20 Z993 20),Z4604,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨(R u39 Z1770 39),Z5654,(R u39 Z1770 39),(R u39 Z1770 39)⟩,⟨(R u49 Z2525 49),Z6884,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u14 Z265 14),Z3984,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1173,Z4858,Z1173,Z1173⟩,⟨(R Z1945 u46 46),(R (R Z6110 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u39 Z2803 39),(R Z7108 u88 88),(R u39 Z2803 39),(R u39 Z2803 39)⟩⟩,⟨⟨Z455,Z4198,Z455,Z455⟩,⟨Z1381,Z5208,Z1381,Z1381⟩,⟨(R u42 Z2151 42),(R Z6399 u128 128),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3093 124),(R (R Z7300 u16 16) u80 80),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z600,Z4419,Z600,Z600⟩,⟨(R u29 Z1502 29),Z5454,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R u109 Z2328 109) u125 125),Z6753,(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z3456,(R (R Z7472 u16 16) u80 80),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3733,Z7695,(R u65 Z70 65)⟩,⟨(R u20 Z1009 20),Z4741,(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1825,Z5712,Z1825,Z1825⟩,⟨Z2574,(R (R Z6938 u16 16) u80 80),Z2574,Z2574⟩⟩,⟨⟨Z308,Z4010,Z308,Z308⟩,⟨(R u20 Z1207 20),Z4928,(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨(R u39 Z1980 39),Z6182,(R u39 Z1980 39),(R u39 Z1980 39)⟩,⟨(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R Z7189 u16 16) u80 80),(R (R u120 (R Z2890 u88 88) 120) u128 128),(R (R u120 (R Z2890 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z511 u78 78) u106 106),Z4230,(R (R Z511 u78 78) u106 106),(R (R Z511 u78 78) u106 106)⟩,⟨Z1410,Z5234,Z1410,Z1410⟩,⟨Z2211,(R Z6466 u88 88),Z2211,Z2211⟩,⟨(R u126 (R Z3209 u125 125) 126),(R (R Z7405 u16 16) u80 80),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),Z4448,(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1564 29),Z5510,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2411 109),(R (R Z6784 u16 16) u80 80),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3538,Z7494,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3799,(R Z7758 u128 128),(R u65 Z128 65)⟩,⟨Z1101,Z4800,Z1101,Z1101⟩,⟨Z1847,Z5810,Z1847,Z1847⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6975 u88 88),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨(R Z351 u103 103),Z4056,(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1304,Z4969,Z1304,Z1304⟩,⟨(R u39 Z2034 39),Z6262,(R u39 Z2034 39),(R u39 Z2034 39)⟩,⟨(R u126 (R u124 Z2985 124) 126),Z7225,(R u126 (R u124 Z2985 124) 126),(R u126 (R u124 Z2985 124) 126)⟩⟩,⟨⟨Z545,Z4326,Z545,Z545⟩,⟨(R u124 Z1443 124),Z5263,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u42 Z2244 42),Z6543,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3319,(R (R (R Z7429 u16 16) u80 80) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4510,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5541,Z1606,Z1606⟩,⟨Z2472,Z6810,Z2472,Z2472⟩,⟨Z3577,Z7533,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R Z7596 u128 128),(R u65 Z19 65)⟩,⟨Z936,Z4566,Z936,Z936⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5607,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2510 113),(R Z6847 u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),Z4833,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 (R u39 Z1886 39) 45),(R (R Z6043 u16 16) u80 80),(R u45 (R u39 Z1886 39) 45),(R u45 (R u39 Z1886 39) 45)⟩,⟨(R u120 Z2764 120),(R (R Z7071 u16 16) u80 80),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z392,Z4087,Z392,Z392⟩,⟨Z1356,Z5007,Z1356,Z1356⟩,⟨(R u45 (R u42 Z2090 42) 45),Z6350,(R u45 (R u42 Z2090 42) 45),(R u45 (R u42 Z2090 42) 45)⟩,⟨Z3038,Z7266,Z3038,Z3038⟩⟩,⟨⟨Z574,Z4378,Z574,Z574⟩,⟨(R u93 Z1485 93),Z5432,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2307 45),Z6714,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3422,(R (R Z7454 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3688,(R (R Z7651 u88 88) u128 128),(R u1 Z38 1)⟩,⟨(R u20 Z997 20),Z4675,(R u20 Z997 20),(R u20 Z997 20)⟩,⟨(R Z1812 u103 103),Z5663,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u49 Z2531 49),Z6903,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z277,Z3994,Z277,Z277⟩,⟨Z1192,Z4870,Z1192,Z1192⟩,⟨(R Z1950 u46 46),Z6126,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2817 120),Z7124,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u14 Z471 14),Z4203,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1388,Z5212,Z1388,Z1388⟩,⟨(R (R u42 Z2158 42) u46 46),Z6414,(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R (R u124 Z3100 124) u128 128),(R (R (R Z7306 u16 16) u80 80) u128 128),(R (R u124 Z3100 124) u128 128),(R (R u124 Z3100 124) u128 128)⟩⟩,⟨⟨(R Z612 u80 80),Z4425,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 (R u14 Z1508 14) 29),Z5463,(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨Z2382,Z6757,Z2382,Z2382⟩,⟨Z3463,(R (R Z7477 u16 16) u80 80),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3739,Z7712,(R u1 Z90 1)⟩,⟨(R u29 Z1056 29),Z4750,(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1829,Z5724,Z1829,Z1829⟩,⟨(R u49 Z2589 49),(R (R Z6942 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u39 Z320 39),Z4015,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1215,Z4952,Z1215,Z1215⟩,⟨(R u39 Z1987 39),Z6199,(R u39 Z1987 39),(R u39 Z1987 39)⟩,⟨(R u113 Z2921 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z519,Z4236,Z519,Z519⟩,⟨Z1414,Z5238,Z1414,Z1414⟩,⟨Z2219,(R Z6486 u88 88),Z2219,Z2219⟩,⟨Z3234,(R (R (R Z7411 u16 16) u80 80) u88 88),Z3234,Z3234⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4467,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z5516,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2424 109),(R (R Z6790 u16 16) u80 80),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3543,(R Z7501 u88 88),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3818,Z7776,(R u20 Z155 20)⟩,⟨Z1114,Z4804,Z1114,Z1114⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u120 Z2666 120),Z6986,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z356,Z4065,Z356,Z356⟩,⟨Z1316,Z4978,Z1316,Z1316⟩,⟨Z2041,(R (R Z6298 u16 16) u80 80),Z2041,Z2041⟩,⟨Z3017,(R Z7232 u88 88),Z3017,Z3017⟩⟩,⟨⟨Z550,Z4332,Z550,Z550⟩,⟨Z1451,Z5272,Z1451,Z1451⟩,⟨Z2251,Z6570,Z2251,Z2251⟩,⟨Z3333,(R (R Z7434 u16 16) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4515,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1630 u16 16),Z5550,(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R (R Z2486 u80 80) u128 128),(R Z6818 u88 88),(R (R Z2486 u80 80) u128 128),(R (R Z2486 u80 80) u128 128)⟩,⟨Z3593,Z7547,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3652,Z7612,(R u65 Z23 65)⟩,⟨(R Z983 u84 84),Z4572,(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u42 Z1729 42),Z5616,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u113 Z2514 113),(R Z6855 u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3887,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1154,Z4840,Z1154,Z1154⟩,⟨Z1924,(R Z6055 u88 88),Z1924,Z1924⟩,⟨(R u120 Z2773 120),(R (R Z7075 u16 16) u80 80),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4100,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1360,Z5016,Z1360,Z1360⟩,⟨(R Z2133 u106 106),Z6362,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3051,Z7276,Z3051,Z3051⟩⟩,⟨⟨Z581,Z4384,Z581,Z581⟩,⟨(R u93 Z1490 93),Z5438,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2315 109),Z6720,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3430,(R (R Z7459 u16 16) u80 80),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R Z7660 u88 88),(R u65 Z62 65)⟩,⟨(R u20 Z1001 20),Z4692,(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨(R Z1817 u103 103),Z5674,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2551 113),Z6910,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z292,Z3999,Z292,Z292⟩,⟨(R Z1197 u88 88),Z4893,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1970,Z6142,Z1970,Z1970⟩,⟨(R Z2839 u103 103),Z7178,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u42 (R u14 Z478 14) 42),Z4208,(R u42 (R u14 Z478 14) 42),(R u42 (R u14 Z478 14) 42)⟩,⟨Z1394,Z5221,Z1394,Z1394⟩,⟨Z2189,Z6426,Z2189,Z2189⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7345,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z616 u80 80),Z4430,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1531 93),Z5472,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2386 45),Z6769,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3495,(R (R Z7484 u16 16) u80 80),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3759,Z7735,(R u1 Z103 1)⟩,⟨(R u93 Z1077 93),Z4772,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1833,Z5755,Z1833,Z1833⟩,⟨(R u113 Z2605 113),Z6949,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z332,Z4028,Z332,Z332⟩,⟨(R u29 Z1255 29),Z4956,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u39 Z1998 39),Z6218,(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨Z2946,(R (R Z7197 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z529,Z4314,Z529,Z529⟩,⟨Z1419,Z5247,Z1419,Z1419⟩,⟨Z2236,Z6502,Z2236,Z2236⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7419 u16 16) u80 80),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z750 u13 13),Z4472,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨(R u93 Z1582 93),Z5523,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2443,(R Z6794 u88 88),Z2443,Z2443⟩,⟨Z3563,(R Z7508 u88 88),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3852,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1120,Z4813,Z1120,Z1120⟩,⟨Z1860,(R Z5982 u88 88),Z1860,Z1860⟩,⟨Z2705,(R Z7000 u128 128),Z2705,Z2705⟩⟩,⟨⟨Z363,Z4071,Z363,Z363⟩,⟨Z1328,Z4982,Z1328,Z1328⟩,⟨(R u120 Z2068 120),(R (R Z6310 u16 16) u80 80),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R Z3022 u60 60),Z7238,(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z557,Z4348,Z557,Z557⟩,⟨(R Z1460 u84 84),Z5284,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨Z2260,Z6579,Z2260,Z2260⟩,⟨Z3341,(R (R Z7438 u16 16) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R u20 Z897 20),Z4520,(R u20 Z897 20),(R u20 Z897 20)⟩,⟨(R (R Z1654 u88 88) u128 128),Z5572,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u49 Z2492 49),(R Z6822 u88 88),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3613,Z7553,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3672,(R Z7635 u88 88),(R u65 Z27 65)⟩,⟨Z988,Z4599,Z988,Z988⟩,⟨Z1761,Z5638,Z1761,Z1761⟩,⟨(R u113 Z2518 113),Z6863,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u14 Z261 14),Z3975,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨Z1169,Z4849,Z1169,Z1169⟩,⟨Z1936,Z6078,Z1936,Z1936⟩,⟨(R u126 Z2777 126),(R (R (R Z7081 u16 16) u80 80) u128 128),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1370,Z5028,Z1370,Z1370⟩,⟨(R u42 Z2144 42),Z6378,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u124 Z3086 124),(R (R Z7296 u16 16) u80 80),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨(R Z590 u16 16),Z4402,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1496 93),Z5445,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2321 109),(R (R Z6749 u16 16) u80 80),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,(R (R Z7466 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3718,(R (R Z7677 u88 88) u128 128),(R u65 Z66 65)⟩,⟨(R u20 Z1005 20),Z4736,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1821,Z5697,Z1821,Z1821⟩,⟨(R u113 Z2555 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z297 u78 78),Z4006,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u20 Z1202 20),Z4924,(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,(R (R Z6174 u16 16) u80 80),Z1974,Z1974⟩,⟨(R u120 Z2878 120),Z7184,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),Z4216,(R (R Z507 u78 78) u106 106),(R (R Z507 u78 78) u106 106)⟩,⟨Z1405,Z5225,Z1405,Z1405⟩,⟨Z2199,(R Z6450 u88 88),Z2199,Z2199⟩,⟨(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R Z7401 u16 16) u80 80),(R (R u126 (R Z3205 u125 125) 126) u128 128),(R (R u126 (R Z3205 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4435,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1554 29),Z5494,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 (R u39 Z2396 39) 45),(R (R Z6780 u16 16) u80 80),(R u45 (R u39 Z2396 39) 45),(R u45 (R u39 Z2396 39) 45)⟩,⟨Z3531,(R (R (R Z7488 u16 16) u80 80) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,(R Z7747 u128 128),(R u65 Z118 65)⟩,⟨Z1095,Z4778,Z1095,Z1095⟩,⟨Z1837,Z5778,Z1837,Z1837⟩,⟨(R u113 Z2615 113),(R Z6971 u88 88),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,Z4047,Z347,Z347⟩,⟨(R u93 Z1287 93),Z4965,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u39 Z2003 39),Z6242,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u126 (R u124 Z2973 124) 126),Z7211,(R u126 (R u124 Z2973 124) 126),(R u126 (R u124 Z2973 124) 126)⟩⟩,⟨⟨Z539,Z4319,Z539,Z539⟩,⟨(R u20 Z1427 20),Z5253,(R u20 Z1427 20),(R u20 Z1427 20)⟩,⟨Z2240,Z6534,Z2240,Z2240⟩,⟨Z3274,(R (R (R Z7425 u16 16) u80 80) u88 88),Z3274,Z3274⟩⟩,⟨⟨(R Z774 u80 80),Z4480,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1592 93),Z5532,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2458 u16 16) u46 46),(R Z6805 u128 128),(R (R Z2458 u16 16) u46 46),(R (R Z2458 u16 16) u46 46)⟩,⟨Z3569,Z7522,Z3569,Z3569⟩⟩⟩,⟨⟨⟨Z182,Z3857,Z182,Z182⟩,⟨Z1138,Z4820,Z1138,Z1138⟩,⟨Z1865,Z6002,Z1865,Z1865⟩,⟨(R Z2731 u125 125),(R Z7015 u128 128),(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z372,Z4077,Z372,Z372⟩,⟨Z1333,Z4991,Z1333,Z1333⟩,⟨(R u120 Z2072 120),(R (R Z6322 u16 16) u80 80),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3028 124),Z7242,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z562,Z4366,Z562,Z562⟩,⟨(R u29 Z1472 29),Z5418,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨Z2277,(R Z6599 u128 128),Z2277,Z2277⟩,⟨Z3355,(R (R Z7445 u16 16) u80 80),Z3355,Z3355⟩⟩,⟨⟨Z927,Z4535,Z927,Z927⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5589,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2497 49),Z6830,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3617,(R Z7571 u88 88),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3633,Z7582,(R u1 Z15 1)⟩,⟨(R Z932 u84 84),Z4553,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5599,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2507 113),Z6840,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3880,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1144 u88 88),Z4828,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1870,Z6030,Z1870,Z1870⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7068 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨(R Z379 u16 16),Z4083,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1348,Z5002,Z1348,Z1348⟩,⟨Z2083,(R (R Z6342 u16 16) u80 80),Z2083,Z2083⟩,⟨(R u124 Z3033 124),Z7251,(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z568,Z4374,Z568,Z568⟩,⟨(R u29 Z1479 29),Z5426,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R Z2290 u106 106),(R Z6651 u128 128),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3393,(R (R Z7451 u16 16) u80 80),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R Z7644 u88 88),(R u65 Z32 65)⟩,⟨(R u20 Z994 20),Z4618,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1789,Z5657,Z1789,Z1789⟩,⟨(R u49 Z2528 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u14 Z267 14),Z3990,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1187,Z4859,Z1187,Z1187⟩,⟨(R Z1946 u46 46),Z6114,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u39 Z2807 39),(R Z7110 u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z459,Z4199,Z459,Z459⟩,⟨Z1382,Z5209,Z1382,Z1382⟩,⟨(R u42 Z2152 42),(R Z6402 u88 88),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u124 Z3094 124),(R (R Z7303 u16 16) u80 80),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z601,Z4422,Z601,Z601⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5455,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u109 Z2357 109),Z6754,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3458,(R (R (R Z7473 u16 16) u80 80) u128 128),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3735,(R Z7696 u128 128),(R u65 Z71 65)⟩,⟨(R u20 Z1010 20),Z4742,(R u20 Z1010 20),(R u20 Z1010 20)⟩,⟨Z1826,Z5716,Z1826,Z1826⟩,⟨(R u49 Z2578 49),(R (R Z6939 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u39 Z309 39),Z4011,(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1209,Z4931,Z1209,Z1209⟩,⟨(R u39 Z1981 39),(R Z6186 u88 88),(R u39 Z1981 39),(R u39 Z1981 39)⟩,⟨(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R (R Z7190 u16 16) u80 80) u88 88),(R (R u120 (R Z2891 u88 88) 120) u128 128),(R (R u120 (R Z2891 u88 88) 120) u128 128)⟩⟩,⟨⟨Z512,Z4231,Z512,Z512⟩,⟨Z1411,Z5235,Z1411,Z1411⟩,⟨Z2212,(R Z6470 u88 88),Z2212,Z2212⟩,⟨Z3211,(R (R Z7406 u16 16) u80 80),Z3211,Z3211⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),Z4451,(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u46 46)⟩,⟨(R u29 Z1565 29),Z5511,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2412 109),(R (R Z6785 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3539,Z7495,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3808,Z7769,(R u65 Z129 65)⟩,⟨Z1107,Z4801,Z1107,Z1107⟩,⟨Z1848,Z5856,Z1848,Z1848⟩,⟨(R u120 Z2660 120),(R Z6976 u88 88),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4062,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1307,Z4970,Z1307,Z1307⟩,⟨(R u39 Z2035 39),Z6270,(R u39 Z2035 39),(R u39 Z2035 39)⟩,⟨(R u124 Z2987 124),(R Z7228 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z546,Z4328,Z546,Z546⟩,⟨Z1445,Z5267,Z1445,Z1445⟩,⟨(R u42 Z2246 42),Z6546,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨Z3320,(R (R (R Z7430 u16 16) u80 80) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4511,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1624,Z5542,Z1624,Z1624⟩,⟨(R Z2482 u128 128),Z6811,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3578,Z7537,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,Z7597,(R u65 Z20 65)⟩,⟨(R u20 Z941 20),Z4567,(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5608,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2511 113),Z6848,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3884,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1148,Z4837,Z1148,Z1148⟩,⟨(R u109 Z1905 109),Z6046,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u126 Z2768 126),(R (R Z7072 u16 16) u80 80),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4088,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1357,Z5011,Z1357,Z1357⟩,⟨(R u109 Z2121 109),Z6351,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3043,Z7272,Z3043,Z3043⟩⟩,⟨⟨Z575,Z4379,Z575,Z575⟩,⟨(R u93 Z1486 93),Z5433,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R (R u45 (R Z2312 u13 13) 45) u46 46),Z6715,(R (R u45 (R Z2312 u13 13) 45) u46 46),(R (R u45 (R Z2312 u13 13) 45) u46 46)⟩,⟨Z3424,(R (R Z7455 u16 16) u80 80),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3707,(R Z7653 u88 88),(R u1 Z39 1)⟩,⟨(R u20 Z998 20),Z4676,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨(R Z1813 u103 103),Z5666,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u49 Z2532 49),(R Z6905 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z285,Z3995,Z285,Z285⟩,⟨Z1193,Z4871,Z1193,Z1193⟩,⟨Z1962,Z6130,Z1962,Z1962⟩,⟨(R u120 Z2818 120),(R (R Z7173 u16 16) u80 80),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u42 (R u14 Z472 14) 42),Z4204,(R u42 (R u14 Z472 14) 42),(R u42 (R u14 Z472 14) 42)⟩,⟨Z1389,Z5213,Z1389,Z1389⟩,⟨(R (R u42 Z2159 42) u46 46),Z6415,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R (R u124 Z3101 124) u128 128),Z7313,(R (R u124 Z3101 124) u128 128),(R (R u124 Z3101 124) u128 128)⟩⟩,⟨⟨(R Z613 u80 80),Z4426,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u93 Z1527 93),Z5464,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2383 45),Z6758,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3464,(R (R (R Z7478 u16 16) u80 80) u128 128),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3741,Z7716,(R u1 Z91 1)⟩,⟨(R u29 Z1057 29),Z4769,(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z1830,Z5738,Z1830,Z1830⟩,⟨(R u113 Z2602 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z328,Z4016,Z328,Z328⟩,⟨(R u20 Z1218 20),Z4953,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨(R u39 Z1989 39),Z6202,(R u39 Z1989 39),(R u39 Z1989 39)⟩,⟨(R u113 Z2927 113),(R (R Z7194 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z521,Z4250,Z521,Z521⟩,⟨(R u20 Z1415 20),Z5241,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨Z2222,(R (R Z6490 u88 88) u128 128),Z2222,Z2222⟩,⟨Z3235,(R (R Z7412 u16 16) u80 80),Z3235,Z3235⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4468,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1569 29),Z5520,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R Z2433 u103 103),(R (R Z6791 u16 16) u80 80),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3547,(R Z7503 u88 88),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3823,(R Z7781 u128 128),(R u20 Z158 20)⟩,⟨Z1116,Z4807,Z1116,Z1116⟩,⟨Z1854,(R (R Z5970 u16 16) u80 80),Z1854,Z1854⟩,⟨(R u124 (R u120 Z2671 120) 124),Z6992,(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z357,Z4066,Z357,Z357⟩,⟨Z1321,Z4979,Z1321,Z1321⟩,⟨Z2043,(R (R (R Z6302 u16 16) u80 80) u88 88),Z2043,Z2043⟩,⟨Z3018,(R Z7234 u88 88),Z3018,Z3018⟩⟩,⟨⟨Z551,Z4334,Z551,Z551⟩,⟨(R u124 Z1452 124),Z5276,(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R u42 Z2253 42),Z6574,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3335,(R (R Z7435 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4516,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1631 u16 16),Z5553,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2487 u80 80) u128 128),(R Z6819 u88 88),(R (R Z2487 u80 80) u128 128),(R (R Z2487 u80 80) u128 128)⟩,⟨Z3594,Z7548,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3653,(R Z7617 u128 128),(R u65 Z24 65)⟩,⟨(R Z984 u84 84),Z4587,(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1735,Z5619,Z1735,Z1735⟩,⟨(R u113 Z2515 113),Z6856,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z247,Z3888,Z247,Z247⟩,⟨Z1155,Z4843,Z1155,Z1155⟩,⟨Z1925,Z6062,Z1925,Z1925⟩,⟨(R u126 (R u120 Z2774 120) 126),(R (R Z7077 u16 16) u80 80),(R u126 (R u120 Z2774 120) 126),(R u126 (R u120 Z2774 120) 126)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4102,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1363,Z5020,Z1363,Z1363⟩,⟨(R u42 Z2138 42),Z6366,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u124 Z3080 124),(R Z7277 u128 128),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z585,Z4386,Z585,Z585⟩,⟨(R u93 Z1491 93),Z5442,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2317 109),Z6724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3432,(R (R (R Z7460 u16 16) u80 80) u128 128),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7667 u88 88),(R u65 Z63 65)⟩,⟨(R u20 Z1002 20),Z4707,(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1818,Z5675,Z1818,Z1818⟩,⟨(R u113 Z2552 113),Z6911,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z294 u78 78),Z4000,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1198 u88 88),Z4897,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1971,Z6146,Z1971,Z1971⟩,⟨(R u120 Z2867 120),Z7180,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z488,Z4211,Z488,Z488⟩,⟨Z1395,Z5222,Z1395,Z1395⟩,⟨Z2191,Z6434,Z2191,Z2191⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7398 u16 16) u80 80),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R Z617 u80 80),Z4431,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z5475,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u45 (R u39 Z2393 39) 45),Z6771,(R u45 (R u39 Z2393 39) 45),(R u45 (R u39 Z2393 39) 45)⟩,⟨Z3512,(R (R (R Z7485 u16 16) u80 80) u128 128),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R Z7740 u128 128),(R u65 Z115 65)⟩,⟨(R u93 Z1082 93),Z4773,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1834,Z5756,Z1834,Z1834⟩,⟨(R u113 Z2612 113),Z6952,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,⟨Z1278,Z4957,Z1278,Z1278⟩,⟨(R u39 Z1999 39),(R (R Z6234 u16 16) u80 80),(R u39 Z1999 39),(R u39 Z1999 39)⟩,⟨(R u42 Z2956 42),(R (R Z7199 u16 16) u80 80),(R u42 Z2956 42),(R u42 Z2956 42)⟩⟩,⟨⟨Z531,Z4316,Z531,Z531⟩,⟨(R u20 Z1421 20),Z5248,(R u20 Z1421 20),(R u20 Z1421 20)⟩,⟨Z2237,Z6510,Z2237,Z2237⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7421 u16 16) u80 80),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R Z771 u80 80),Z4475,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1583 93),Z5526,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2452,Z6795,Z2452,Z2452⟩,⟨Z3564,(R (R Z7511 u88 88) u128 128),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z163,Z3853,Z163,Z163⟩,⟨Z1121,Z4814,Z1121,Z1121⟩,⟨Z1862,Z5986,Z1862,Z1862⟩,⟨(R u113 Z2708 113),Z7009,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z365,Z4072,Z365,Z365⟩,⟨Z1329,Z4985,Z1329,Z1329⟩,⟨Z2069,(R (R Z6311 u16 16) u80 80),Z2069,Z2069⟩,⟨(R Z3023 u60 60),Z7239,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z559,Z4350,Z559,Z559⟩,⟨(R u29 Z1468 29),Z5298,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2273,Z6586,Z2273,Z2273⟩,⟨Z3351,(R (R Z7442 u16 16) u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u20 Z898 20),Z4531,(R u20 Z898 20),(R u20 Z898 20)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5576,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u49 Z2493 49),(R Z6823 u88 88),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3614,(R Z7556 u128 128),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3675,(R Z7636 u88 88),(R u65 Z28 65)⟩,⟨(R u20 Z990 20),Z4600,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨(R Z1762 u106 106),Z5642,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2519 113),Z6867,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u14 Z262 14),Z3976,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1170,Z4850,Z1170,Z1170⟩,⟨Z1937,Z6086,Z1937,Z1937⟩,⟨(R u126 Z2778 126),(R Z7083 u88 88),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4120,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1375,Z5042,Z1375,Z1375⟩,⟨(R u42 Z2145 42),Z6386,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u124 Z3087 124),(R (R Z7297 u16 16) u80 80),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R Z591 u16 16),Z4403,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5448,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u109 Z2322 109),Z6750,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,(R (R (R Z7467 u16 16) u80 80) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3719,Z7688,(R u65 Z67 65)⟩,⟨(R u20 Z1006 20),Z4737,(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1822,Z5701,Z1822,Z1822⟩,⟨(R u113 Z2556 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z298 u78 78),Z4007,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1203,Z4925,Z1203,Z1203⟩,⟨Z1975,(R (R Z6175 u16 16) u80 80),Z1975,Z1975⟩,⟨(R (R u120 Z2887 120) u128 128),Z7186,(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R (R Z508 u78 78) u106 106),Z4218,(R (R Z508 u78 78) u106 106),(R (R Z508 u78 78) u106 106)⟩,⟨Z1407,Z5226,Z1407,Z1407⟩,⟨Z2205,(R Z6454 u88 88),Z2205,Z2205⟩,⟨(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R Z7402 u16 16) u80 80),(R (R u126 (R Z3206 u125 125) 126) u128 128),(R (R u126 (R Z3206 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u14 Z688 14),Z4436,(R u14 Z688 14),(R u14 Z688 14)⟩,⟨(R u29 Z1555 29),Z5498,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 (R u39 Z2397 39) 45),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u45 (R u39 Z2397 39) 45),(R u45 (R u39 Z2397 39) 45)⟩,⟨Z3533,(R Z7489 u88 88),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3764,Z7748,(R u65 Z125 65)⟩,⟨Z1096,Z4779,Z1096,Z1096⟩,⟨Z1838,Z5782,Z1838,Z1838⟩,⟨(R u113 Z2616 113),(R Z6972 u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4048,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨(R u93 Z1292 93),Z4966,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2030,(R Z6246 u88 88),Z2030,Z2030⟩,⟨(R u124 Z2976 124),Z7213,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z542,Z4320,Z542,Z542⟩,⟨(R u20 Z1430 20),Z5258,(R u20 Z1430 20),(R u20 Z1430 20)⟩,⟨Z2241,Z6535,Z2241,Z2241⟩,⟨(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z7426 u16 16) u80 80) u88 88),(R (R (R Z3286 u56 56) u60 60) u62 62),(R (R (R Z3286 u56 56) u60 60) u62 62)⟩⟩,⟨⟨Z776,Z4491,Z776,Z776⟩,⟨(R u93 Z1593 93),Z5533,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R Z2459 u16 16) u46 46),(R Z6806 u88 88),(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,⟨Z3572,Z7524,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1139,Z4821,Z1139,Z1139⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨Z2734,Z7017,Z2734,Z2734⟩⟩,⟨⟨(R Z374 u16 16),Z4078,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1335,Z4993,Z1335,Z1335⟩,⟨(R u120 Z2073 120),(R (R Z6323 u16 16) u80 80),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3029 124),Z7246,(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z563,Z4367,Z563,Z563⟩,⟨(R u29 Z1473 29),Z5419,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u124 Z2278 124),Z6606,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3359,(R (R Z7446 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨Z928,Z4536,Z928,Z928⟩,⟨Z1659,Z5592,Z1659,Z1659⟩,⟨(R u49 Z2500 49),Z6831,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3618,(R Z7572 u88 88),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R Z7587 u128 128),(R u1 Z16 1)⟩,⟨(R Z933 u84 84),Z4555,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5602,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2508 113),Z6841,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3881,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1145 u88 88),Z4829,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1871,Z6035,Z1871,Z1871⟩,⟨(R u126 (R u120 Z2762 120) 126),(R (R Z7069 u16 16) u80 80),(R u126 (R u120 Z2762 120) 126),(R u126 (R u120 Z2762 120) 126)⟩⟩,⟨⟨Z380,Z4084,Z380,Z380⟩,⟨Z1354,Z5003,Z1354,Z1354⟩,⟨(R u45 (R u42 Z2084 42) 45),(R (R (R Z6346 u16 16) u80 80) u128 128),(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨(R u124 Z3034 124),Z7257,(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z569,Z4375,Z569,Z569⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5430,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 Z2302 45),Z6658,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3395,(R (R (R Z7452 u16 16) u80 80) u128 128),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3683,(R Z7645 u88 88),(R u65 Z34 65)⟩,⟨(R u20 Z995 20),Z4619,(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1799,Z5658,Z1799,Z1799⟩,⟨(R u49 Z2529 49),Z6901,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z270,Z3991,Z270,Z270⟩,⟨Z1190,Z4863,Z1190,Z1190⟩,⟨(R Z1948 u46 46),Z6118,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2809 u56 56),(R Z7112 u88 88),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u14 Z465 14),Z4200,(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1383,Z5210,Z1383,Z1383⟩,⟨(R u42 Z2156 42),Z6406,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u124 Z3098 124),(R (R Z7304 u16 16) u80 80),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z605,Z4423,Z605,Z605⟩,⟨(R u29 Z1505 29),Z5458,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6755,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3460,(R (R Z7475 u16 16) u80 80),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z87,Z3737,Z7697,Z87⟩,⟨Z1042,Z4745,Z1042,Z1042⟩,⟨Z1827,Z5719,Z1827,Z1827⟩,⟨(R u49 Z2579 49),(R (R Z6940 u16 16) u80 80),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u39 Z310 39),Z4012,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨(R u20 Z1212 20),Z4932,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨(R u39 Z1983 39),Z6190,(R u39 Z1983 39),(R u39 Z1983 39)⟩,⟨(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R Z7191 u16 16) u80 80),(R (R u120 (R Z2892 u88 88) 120) u128 128),(R (R u120 (R Z2892 u88 88) 120) u128 128)⟩⟩,⟨⟨Z516,Z4232,Z516,Z516⟩,⟨Z1412,Z5236,Z1412,Z1412⟩,⟨Z2214,(R Z6478 u88 88),Z2214,Z2214⟩,⟨Z3216,(R (R Z7409 u16 16) u80 80),Z3216,Z3216⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u46 46),Z4452,(R (R u14 (R Z696 u13 13) 14) u46 46),(R (R u14 (R Z696 u13 13) 14) u46 46)⟩,⟨(R u29 Z1566 29),Z5512,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2420 109),(R (R Z6786 u16 16) u80 80),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3540,Z7497,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,Z7770,(R u65 Z130 65)⟩,⟨Z1108,Z4802,Z1108,Z1108⟩,⟨Z1851,Z5919,Z1851,Z1851⟩,⟨(R u124 Z2662 124),Z6982,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z353,Z4063,Z353,Z353⟩,⟨Z1309,Z4973,Z1309,Z1309⟩,⟨(R u39 Z2037 39),Z6278,(R u39 Z2037 39),(R u39 Z2037 39)⟩,⟨(R u126 Z2990 126),(R Z7230 u88 88),(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z547,Z4330,Z547,Z547⟩,⟨(R u124 Z1446 124),Z5268,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2247,Z6554,Z2247,Z2247⟩,⟨Z3323,(R (R (R Z7432 u16 16) u80 80) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4512,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1627 u16 16),Z5545,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2484 u80 80) u128 128),Z6812,(R (R Z2484 u80 80) u128 128),(R (R Z2484 u80 80) u128 128)⟩,⟨Z3589,(R Z7538 u128 128),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3647,(R Z7604 u128 128),(R u65 Z21 65)⟩,⟨Z979,Z4568,Z979,Z979⟩,⟨Z1712,Z5611,Z1712,Z1712⟩,⟨(R u113 Z2512 113),Z6849,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3885,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1149,Z4838,Z1149,Z1149⟩,⟨(R u109 Z1906 109),Z6050,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u126 (R u120 Z2771 120) 126),(R (R Z7073 u16 16) u80 80),(R u126 (R u120 Z2771 120) 126),(R u126 (R u120 Z2771 120) 126)⟩⟩,⟨⟨(R Z401 u80 80),Z4098,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1358,Z5012,Z1358,Z1358⟩,⟨(R u109 Z2122 109),(R Z6354 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3044,Z7273,Z3044,Z3044⟩⟩,⟨⟨Z579,Z4380,Z579,Z579⟩,⟨(R u93 Z1487 93),Z5434,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2313 109),(R (R Z6716 u16 16) u80 80),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3427,(R (R Z7457 u16 16) u80 80),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7654 u88 88),(R u1 Z40 1)⟩,⟨(R u20 Z999 20),Z4690,(R u20 Z999 20),(R u20 Z999 20)⟩,⟨(R Z1814 u103 103),Z5667,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2549 113),Z6906,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z286,Z3996,Z286,Z286⟩,⟨(R Z1195 u88 88),Z4875,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1963,Z6134,Z1963,Z1963⟩,⟨(R u120 Z2820 120),Z7174,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u42 Z475 42),Z4206,(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1390,Z5216,Z1390,Z1390⟩,⟨(R (R u42 Z2161 42) u46 46),Z6418,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R (R u124 Z3103 124) u128 128),Z7318,(R (R u124 Z3103 124) u128 128),(R (R u124 Z3103 124) u128 128)⟩⟩,⟨⟨(R Z614 u80 80),Z4427,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1528 93),Z5467,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 (R u39 Z2384 39) 45),Z6761,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,⟨Z3465,(R (R Z7481 u16 16) u80 80),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3756,Z7733,(R u1 Z92 1)⟩,⟨(R u93 Z1070 93),Z4770,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1831,Z5742,Z1831,Z1831⟩,⟨(R u113 Z2603 113),(R (R (R Z6945 u16 16) u80 80) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z329,Z4026,Z329,Z329⟩,⟨(R Z1225 u56 56),Z4954,(R Z1225 u56 56),(R Z1225 u56 56)⟩,⟨(R u39 Z1993 39),Z6210,(R u39 Z1993 39),(R u39 Z1993 39)⟩,⟨(R u113 Z2934 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z522,Z4251,Z522,Z522⟩,⟨Z1416,Z5242,Z1416,Z1416⟩,⟨Z2223,Z6494,Z2223,Z2223⟩,⟨Z3237,(R (R Z7415 u16 16) u80 80),Z3237,Z3237⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4470,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1580 93),Z5521,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2435,(R (R (R Z6792 u16 16) u80 80) u128 128),Z2435,Z2435⟩,⟨Z3553,(R Z7505 u88 88),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,Z3830,Z7798,Z159⟩,⟨Z1118,Z4808,Z1118,Z1118⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨Z2681,Z6993,Z2681,Z2681⟩⟩,⟨⟨Z359,Z4067,Z359,Z359⟩,⟨Z1322,Z4980,Z1322,Z1322⟩,⟨Z2045,(R (R (R Z6303 u16 16) u80 80) u88 88),Z2045,Z2045⟩,⟨(R Z3020 u60 60),(R Z7236 u88 88),(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z555,Z4336,Z555,Z555⟩,⟨(R u124 Z1455 124),Z5279,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u42 Z2255 42),Z6575,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3337,(R (R Z7436 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨Z883,Z4517,Z883,Z883⟩,⟨(R Z1632 u16 16),Z5554,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R u49 Z2490 49),(R Z6820 u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3595,Z7550,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7622 u128 128),(R u65 Z25 65)⟩,⟨(R Z985 u84 84),Z4588,(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R Z1759 u106 106),Z5620,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 Z2516 113),Z6857,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u14 Z255 14),Z3889,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1158,Z4844,Z1158,Z1158⟩,⟨Z1930,Z6066,Z1930,Z1930⟩,⟨(R u126 (R u120 Z2775 120) 126),(R (R Z7078 u16 16) u80 80),(R u126 (R u120 Z2775 120) 126),(R u126 (R u120 Z2775 120) 126)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4103,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1364,Z5023,Z1364,Z1364⟩,⟨(R u42 Z2139 42),Z6367,(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u124 Z3081 124),Z7281,(R u124 Z3081 124),(R u124 Z3081 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4388,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1493 93),Z5443,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2318 109),(R (R Z6733 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3433,(R (R Z7462 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R Z7668 u88 88),(R u65 Z64 65)⟩,⟨(R u20 Z1003 20),Z4708,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1819,Z5679,Z1819,Z1819⟩,⟨(R u113 Z2553 113),(R Z6920 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4002,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1199 u88 88),Z4922,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1972,Z6154,Z1972,Z1972⟩,⟨(R u120 Z2869 120),Z7182,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z499,Z4212,Z499,Z499⟩,⟨Z1396,Z5223,Z1396,Z1396⟩,⟨Z2197,Z6442,Z2197,Z2197⟩,⟨(R u45 (R u29 Z3125 29) 45),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4432,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5476,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2394 45),Z6772,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3527,(R (R Z7486 u16 16) u80 80),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7741,(R u65 Z116 65)⟩,⟨(R u93 Z1083 93),Z4774,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1835,Z5760,Z1835,Z1835⟩,⟨(R u113 Z2613 113),Z6953,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z340,Z4032,Z340,Z340⟩,⟨(R u93 Z1281 93),Z4960,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u39 Z2001 39),(R (R Z6235 u16 16) u80 80),(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u42 Z2966 42),(R (R (R Z7201 u16 16) u80 80) u128 128),(R u42 Z2966 42),(R u42 Z2966 42)⟩⟩,⟨⟨Z533,Z4317,Z533,Z533⟩,⟨(R u20 Z1424 20),Z5249,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨Z2238,Z6518,Z2238,Z2238⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R (R Z7423 u16 16) u80 80) u88 88),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z772 u80 80),Z4476,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1590 93),Z5527,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2456 u46 46),Z6799,(R Z2456 u46 46),(R Z2456 u46 46)⟩,⟨Z3566,Z7515,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z174,Z3854,Z174,Z174⟩,⟨Z1127,Z4815,Z1127,Z1127⟩,⟨Z1863,Z5994,Z1863,Z1863⟩,⟨(R u113 Z2719 113),Z7012,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z366,Z4075,Z366,Z366⟩,⟨Z1330,Z4986,Z1330,Z1330⟩,⟨(R u120 Z2070 120),(R (R Z6314 u16 16) u80 80),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R Z3024 u60 60),Z7240,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z560,Z4351,Z560,Z560⟩,⟨(R u29 Z1469 29),Z5302,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u124 Z2274 124),Z6590,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3352,(R (R (R Z7443 u16 16) u80 80) u128 128),Z3352,Z3352⟩⟩,⟨⟨Z908,Z4532,Z908,Z908⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5580,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u49 Z2494 49),(R (R Z6828 u88 88) u128 128),(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3615,(R Z7567 u88 88),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3677,(R Z7637 u88 88),(R u65 Z29 65)⟩,⟨(R u20 Z991 20),Z4602,(R u20 Z991 20),(R u20 Z991 20)⟩,⟨(R Z1763 u106 106),Z5646,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2521 113),(R Z6868 u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z263,Z3982,Z263,Z263⟩,⟨Z1171,Z4853,Z1171,Z1171⟩,⟨Z1940,Z6102,Z1940,Z1940⟩,⟨(R u126 Z2780 126),Z7088,(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4194,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1376,Z5046,Z1376,Z1376⟩,⟨(R u42 Z2146 42),Z6394,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u124 Z3088 124),(R (R Z7298 u16 16) u80 80),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z595,Z4404,Z595,Z595⟩,⟨Z1500,Z5449,Z1500,Z1500⟩,⟨(R u109 Z2324 109),Z6751,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3454,(R (R Z7468 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3721,Z7689,(R u65 Z68 65)⟩,⟨(R u20 Z1007 20),Z4738,(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1823,Z5708,Z1823,Z1823⟩,⟨(R u113 Z2557 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z299 u78 78),Z4008,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1204,Z4926,Z1204,Z1204⟩,⟨Z1976,Z6178,Z1976,Z1976⟩,⟨(R (R u120 (R Z2888 u88 88) 120) u128 128),(R Z7187 u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128),(R (R u120 (R Z2888 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z509 u106 106),Z4219,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1408,Z5229,Z1408,Z1408⟩,⟨Z2209,(R Z6458 u88 88),Z2209,Z2209⟩,⟨(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R Z7403 u16 16) u80 80),(R (R u126 (R Z3207 u125 125) 126) u128 128),(R (R u126 (R Z3207 u125 125) 126) u128 128)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4446,(R (R u14 (R Z692 u13 13) 14) u16 16),(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1556 29),Z5502,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u45 Z2398 45),(R (R Z6782 u16 16) u80 80),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3534,Z7490,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7749,(R u65 Z126 65)⟩,⟨Z1098,Z4783,Z1098,Z1098⟩,⟨Z1840,Z5802,Z1840,Z1840⟩,⟨(R u113 Z2617 113),(R Z6973 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4054,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨(R u93 Z1293 93),Z4967,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u39 Z2031 39),Z6250,(R u39 Z2031 39),(R u39 Z2031 39)⟩,⟨(R u126 Z2979 126),(R Z7215 u88 88),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z543,Z4322,Z543,Z543⟩,⟨Z1440,Z5259,Z1440,Z1440⟩,⟨Z2242,Z6538,Z2242,Z2242⟩,⟨(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z7427 u16 16) u80 80) u88 88),(R (R (R Z3290 u56 56) u60 60) u62 62),(R (R (R Z3290 u56 56) u60 60) u62 62)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4495,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),Z5536,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2461 u16 16) u46 46),Z6807,(R (R Z2461 u16 16) u46 46),(R (R Z2461 u16 16) u46 46)⟩,⟨Z3574,(R Z7530 u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3866,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1140,Z4825,Z1140,Z1140⟩,⟨Z1867,Z6014,Z1867,Z1867⟩,⟨(R (R Z2756 u56 56) u62 62),Z7031,(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨(R Z375 u16 16),Z4079,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1342,Z4996,Z1342,Z1342⟩,⟨(R u120 Z2075 120),(R (R Z6326 u16 16) u80 80),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u124 Z3030 124),Z7248,(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨Z564,Z4368,Z564,Z564⟩,⟨(R u29 Z1474 29),Z5420,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u124 Z2285 124),Z6614,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3372,(R (R Z7447 u16 16) u80 80),Z3372,Z3372⟩⟩,⟨⟨Z929,Z4550,Z929,Z929⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5593,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2502 49),Z6832,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3619,(R (R Z7577 u88 88) u128 128),Z3619,Z3619⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36054 ok36054)
