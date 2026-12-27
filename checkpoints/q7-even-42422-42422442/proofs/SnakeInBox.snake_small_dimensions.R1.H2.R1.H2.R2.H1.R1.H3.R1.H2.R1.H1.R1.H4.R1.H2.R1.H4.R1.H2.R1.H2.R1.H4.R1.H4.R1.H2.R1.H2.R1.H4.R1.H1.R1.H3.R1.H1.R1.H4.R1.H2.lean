import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s27377 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878296495940796446) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 810733701276532764) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027415751) (lf 98964503232564) (lf 14027415751) (lf 14027415751)) (node (lf 7986896979) (lf 972886381095862292) (lf 7986896979) (lf 7986896979))) (node (node (lf 110512261111941) (lf 98966986162228) (lf 110512261111941) (lf 110512261111941)) (node (lf 7717953587) (lf 7527082316872943042590) (lf 7717953587) (lf 7717953587)) (node (lf 135804653068487) (lf 8456732784) (lf 135804653068487) (lf 135804653068487)) (node (lf 3195139) (lf 14497218640) (lf 3195139) (lf 3195139))) (node (node (lf 82814444134824463330082835) (lf 819740897712504848) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1007679) (lf 900812292907139112) (lf 1007679) (lf 1007679)) (node (lf 1925349) (lf 1130538757541249062) (lf 1925349) (lf 1925349)) (lf 3350935)) (node (node (lf 14832345237) (lf 109959484866576) (lf 14832345237) (lf 14832345237)) (node (lf 57729259986953) (lf 94566456721452) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 675614714654539784) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 3277173))) (node (node (node (lf 1597587) (lf 86869874860062) (lf 1597587) (lf 1597587)) (node (lf 127554691580068) (lf 918820093407363100) (lf 127554691580068) (lf 127554691580068)) (node (lf 1071971074081079438) (lf 100064014630966) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 16443547829) (lf 8707754997987748134934) (lf 16443547829) (lf 16443547829))) (node (node (lf 15944059559947) (lf 109964249694280) (lf 15944059559947) (lf 15944059559947)) (node (lf 64325255864341) (lf 918821192918990878) (lf 64325255864341) (lf 64325255864341)) (node (lf 778267) (lf 1130534357481406472) (lf 778267) (lf 778267)) (node (lf 3326223) (lf 936857579513495608) (lf 3326223) (lf 3326223))) (node (node (lf 810733704834072708) (lf 86867861291024) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 4228309023) (lf 92367299149864) (lf 4228309023) (lf 4228309023)) (node (lf 7315726437) (lf 138004547862584) (lf 7315726437) (lf 7315726437)) (lf 3342667)) (node (node (lf 417827) (lf 117656200593424) (lf 417827) (lf 417827)) (node (lf 128106595147913) (lf 900815589428756526) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943819) (lf 134149546344456) (lf 16040943819) (lf 16040943819)) (lf 3359103))) (node (node (node (lf 10000375941) (lf 107213659013160) (lf 10000375941) (lf 10000375941)) (node (lf 11068316684945203691532) (lf 85770363699228) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 14027423944) (lf 109959619510344) (lf 14027423944) (lf 14027423944)) (node (lf 16577650871) (lf 972885282657959972) (lf 16577650871) (lf 16577650871))) (node (node (lf 918820095354028164) (lf 6443139139) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 65424767508531) (lf 86869875327006) (lf 65424767508531) (lf 65424767508531)) (node (lf 1810525) (lf 137998641856532) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 1044953874094161990) (lf 3408159) (lf 3408159))) (node (node (lf 100615985488007) (lf 963864884028997648) (lf 100615985488007) (lf 100615985488007)) (node (lf 42336097181701) (lf 810742497369554988) (lf 42336097181701) (lf 42336097181701)) (node (lf 15906676901) (lf 1130537660042870852) (lf 15906676901) (lf 15906676901)) (lf 3440987)) (node (node (lf 125905424130181) (lf 6346436651858344083484) (lf 125905424130181) (lf 125905424130181)) (node (lf 5167996939) (lf 963865986225324078) (lf 5167996939) (lf 5167996939)) (node (lf 110016382146554406048989228) (lf 8707538819708075819020) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 13086916624))) (node (node (node (lf 10134560903) (lf 107213927350316) (lf 10134560903) (lf 10134560903)) (node (lf 61026049777679) (lf 774706002963824670) (lf 61026049777679) (lf 61026049777679)) (node (lf 12544308438262509764628) (lf 117656066375764) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727329366109) (lf 13959299128) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 96217938911367) (lf 10939760736) (lf 96217938911367) (lf 96217938911367)) (node (lf 135801968320663) (lf 7379508369780556333096) (lf 135801968320663) (lf 135801968320663)) (node (lf 8523604055) (lf 1130537656955863062) (lf 8523604055) (lf 8523604055)) (lf 3457325)) (node (node (lf 153935386165268) (lf 963869282075574288) (lf 153935386165268) (lf 153935386165268)) (node (lf 12027736550504451858498) (lf 918828890305691692) (lf 12027736550504451858498) (lf 12027736550504451858498)) (node (lf 15638257863) (lf 138004280311912) (lf 15638257863) (lf 15638257863)) (lf 3178857)) (node (node (lf 100617059377319) (lf 774704905331245084) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 918833287546896436) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 69826438324271) (lf 127552879132686) (lf 69826438324271) (lf 69826438324271)) (lf 878301993364799516)))) (node (node (node (node (lf 1106053) (lf 900827138461597726) (lf 1106053) (lf 1106053)) (node (lf 57727112241161) (lf 7527091322972686172188) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040730823) (lf 918834387863830582) (lf 16040730823) (lf 16040730823)) (node (lf 16577880243) (lf 91269531746326) (lf 16577880243) (lf 16577880243))) (node (node (lf 900812293645844612) (lf 98964502765620) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12148170899) (lf 810734802667208734) (lf 12148170899) (lf 12148170899)) (node (lf 9076798002144061571222) (lf 1130494775062216712) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326211) (lf 15571026024) (lf 3326211) (lf 3326211))) (node (node (lf 12013723795) (lf 963856087935844368) (lf 12013723795) (lf 12013723795)) (node (lf 2056371) (lf 918826691282436136) (lf 2056371) (lf 2056371)) (node (lf 1925351) (lf 16846028880) (lf 1925351) (lf 1925351)) (lf 3293509)) (node (node (lf 10551816850382935736334) (lf 112156629106704) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 57729796874249) (lf 7896017207143898185774) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108608430249) (lf 972867688592605192) (lf 128108608430249) (lf 128108608430249)) (lf 3277175))) (node (node (node (lf 2483101701) (lf 783718705078321192) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 85769423847452) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 918844282663174216) (lf 1712209) (lf 1712209)) (node (lf 69826975260727) (lf 972868789983297572) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 42333143965709) (lf 109964250021960) (lf 42333143965709) (lf 42333143965709)) (node (lf 93091568025196665124454420) (lf 86868935475230) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1810635) (lf 1130485979237498892) (lf 1810635) (lf 1810635)) (node (lf 3522833) (lf 7674737355146901635140) (lf 3522833) (lf 3522833))) (node (node (lf 98966516703364) (lf 774711497837576208) (lf 98966516703364) (lf 98966516703364)) (node (lf 8523341855) (lf 6715398563727063498796) (lf 8523341855) (lf 8523341855)) (node (lf 7852630117) (lf 891820483057057819) (lf 7852630117) (lf 7852630117)) (lf 3178833)) (node (node (lf 1466531) (lf 8322416656) (lf 1466531) (lf 1466531)) (node (lf 128106595131529) (lf 7896125293534955274286) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930667) (lf 7674728314962298044424) (lf 68727060930667) (lf 68727060930667)) (lf 3473791))) (node (node (node (lf 13221666949) (lf 878297596391964716) (lf 13221666949) (lf 13221666949)) (node (lf 11068532865973856010252) (lf 7379454321087469649950) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 5704933395) (lf 112158508220492) (lf 5704933395) (lf 5704933395)) (node (lf 2023669) (lf 114360350015526) (lf 2023669) (lf 2023669))) (node (node (lf 1171471) (lf 13087244372) (lf 1171471) (lf 1171471)) (node (lf 65424767508503) (lf 774711502401011752) (lf 65424767508503) (lf 65424767508503)) (node (lf 6510321693) (lf 138003206012948) (lf 6510321693) (lf 6510321693)) (node (lf 3522847) (lf 1062968273274765392) (lf 3522847) (lf 3522847))) (node (node (lf 819742003734659206) (lf 94566456066064) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 46734412128261) (lf 7379517379178834346028) (lf 46734412128261) (lf 46734412128261)) (node (lf 9003074085041038983332) (lf 118760543928347) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3440993)) (node (node (lf 125906229436549) (lf 756690504942682140) (lf 125906229436549) (lf 125906229436549)) (node (lf 13758980235) (lf 95665834033198) (lf 13758980235) (lf 13758980235)) (node (lf 130307833233612) (lf 114358605185036) (lf 130307833233612) (lf 130307833233612)) (lf 13087146000))) (node (node (node (lf 11208351879) (lf 918841538044854318) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594852366) (lf 774706005648179230) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12617996332616565440534) (lf 8322416724) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 14020088513050675216444) (lf 15972810808) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 783713206178758790) (lf 13087260768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 135252212498582) (lf 810740299420041256) (lf 135252212498582) (lf 135252212498582)) (node (lf 14967038111) (lf 16845668388) (lf 14967038111) (lf 14967038111)) (lf 3457327)) (node (node (lf 253979) (lf 98964502642704) (lf 253979) (lf 253979)) (node (lf 14430052551) (lf 94565516869676) (lf 14430052551) (lf 14430052551)) (node (lf 16040911015) (lf 1130534363923857512) (lf 16040911015) (lf 16040911015)) (lf 3178861)) (node (node (lf 127005875314855) (lf 6715398554930970476572) (lf 127005875314855) (lf 127005875314855)) (node (lf 130306155323589) (lf 98963563380788) (lf 130306155323589) (lf 130306155323589)) (node (lf 16040943791) (lf 7674521155976508391444) (lf 16040943791) (lf 16040943791)) (lf 85767544659996)))) (node (node (node (node (lf 1597573) (lf 963857187447791646) (lf 1597573) (lf 1597573)) (node (lf 57728185999369) (lf 819740902410338332) (lf 57728185999369) (lf 57728185999369)) (node (lf 16040730767) (lf 100063880314934) (lf 16040730767) (lf 16040730767)) (node (lf 68727329415253) (lf 114359276273686) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 5033287691) (lf 100062001020963) (lf 5033287691) (lf 5033287691)) (node (lf 16308920467) (lf 819742001116659742) (lf 16308920467) (lf 16308920467)) (node (lf 14564384969) (lf 1130511267736879112) (lf 14564384969) (lf 14564384969)) (node (lf 3482023) (lf 16510550134) (lf 3482023) (lf 3482023))) (node (node (lf 5704425491) (lf 85770362912784) (lf 5704425491) (lf 5704425491)) (node (lf 137450900242586) (lf 92367298920488) (lf 137450900242586) (lf 137450900242586)) (node (lf 1990891) (lf 16846258284) (lf 1990891) (lf 1990891)) (lf 3227975)) (node (node (lf 10671546511) (lf 117653516222480) (lf 10671546511) (lf 10671546511)) (node (lf 12101532530700077006856) (lf 810743598894448686) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638012073) (lf 9127264264) (lf 15638012073) (lf 15638012073)) (lf 3219847))) (node (node (node (lf 4630618117) (lf 918826693899681832) (lf 4630618117) (lf 4630618117)) (node (lf 11611234443) (lf 963856089681149980) (lf 11611234443) (lf 11611234443)) (node (lf 53331750395921) (lf 109959484964936) (lf 53331750395921) (lf 53331750395921)) (node (lf 69826975031351) (lf 114360215797796) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 95118293049483) (lf 112161125564492) (lf 95118293049483) (lf 95118293049483)) (node (lf 134702322458773) (lf 963857189192777758) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056415) (lf 138003205963790) (lf 2056415) (lf 2056415)) (node (lf 3490073) (lf 8560226106682844512324) (lf 3490073) (lf 3490073))) (node (node (lf 2080563207) (lf 92366493253648) (lf 2080563207) (lf 2080563207)) (node (lf 680003) (lf 783720899605282860) (lf 680003) (lf 680003)) (node (lf 7852564517) (lf 1130517868833275972) (lf 7852564517) (lf 7852564517)) (lf 3391829)) (node (node (lf 88255274414894044227608610) (lf 6420178592157042720796) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 128107668906121) (lf 918829989951537198) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722662989) (lf 972886380290555912) (lf 62129722662989) (lf 62129722662989)) (lf 107212852920336))) (node (node (node (lf 2617319431) (lf 900827139401121836) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 756691606333358110) (lf 130303739076749) (lf 130303739076749)) (node (lf 16309182611) (lf 112157703012428) (lf 16309182611) (lf 16309182611)) (node (lf 2007257) (lf 135251071254566) (lf 2007257) (lf 2007257))) (node (node (lf 25839664226311) (lf 117660831318102) (lf 25839664226311) (lf 25839664226311)) (node (lf 65424633159703) (lf 6715398561528040243240) (lf 65424633159703) (lf 65424633159703)) (node (lf 6241755165) (lf 1130537656821645332) (lf 6241755165) (lf 6241755165)) (lf 3326245)) (node (node (lf 963870386419851398) (lf 95663149137936) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 112713432342661) (lf 819749696624312364) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274567) (lf 1130531063107223622) (lf 7047274567) (lf 7047274567)) (lf 3539297)) (node (node (lf 8412526037914533249156) (lf 756690507761254428) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1679437) (lf 819754095744565300) (lf 1679437) (lf 1679437)) (node (lf 1067481769849749676) (lf 130851279847436) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 711654507528044572))) (node (node (node (lf 13356032135) (lf 107214061436974) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 7527055295275178770462) (lf 131403384938639) (lf 131403384938639)) (node (lf 122610110881991) (lf 117656066457686) (lf 122610110881991) (lf 122610110881991)) (node (lf 69826975227967) (lf 14497120324) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 44531361882121) (lf 8456634435) (lf 44531361882121) (lf 44531361882121)) (node (lf 1405154423445291048) (lf 819747497601056808) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 193520556818524) (lf 16845684774) (lf 193520556818524) (lf 193520556818524)) (lf 3424565)) (node (node (lf 1269907) (lf 100062001020944) (lf 1269907) (lf 1269907)) (node (lf 14430036103) (lf 963864885774172204) (lf 14430036103) (lf 14430036103)) (node (lf 9076870068535266164902) (lf 1130538762373087342) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3211631)) (node (node (lf 127005338427527) (lf 783712103512260636) (lf 127005338427527) (lf 127005338427527)) (node (lf 130305886822541) (lf 963869283820683316) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946257) (lf 108861583835156) (lf 62129856946257) (lf 62129856946257)) (lf 107212853477404)))) (node (node (node (node (lf 1597575) (lf 86868935073822) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 900805695703154716) (lf 128104447402149) (lf 128104447402149)) (node (lf 16040648847) (lf 963870384137617462) (lf 16040648847) (lf 16040648847)) (node (lf 68727329169461) (lf 130851950936086) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 11476787339) (lf 100063074869302) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412517) (lf 900806794409476126) (lf 64324987412517) (lf 64324987412517)) (node (lf 761931) (lf 118756382826504) (lf 761931) (lf 761931)) (node (lf 3211529) (lf 134156257230956) (lf 3211529) (lf 3211529))) (node (node (lf 5704687637) (lf 810734797835190288) (lf 5704687637) (lf 5704687637)) (node (lf 4094009373) (lf 963862687690440744) (lf 4094009373) (lf 4094009373)) (node (lf 1990819) (lf 138001863180344) (lf 1990819) (lf 1990819)) (lf 3457353)) (node (node (lf 1294492) (lf 8456405008) (lf 1294492) (lf 1294492)) (node (lf 119311039013063) (lf 819750797209681966) (lf 119311039013063) (lf 119311039013063)) (node (lf 7449960491) (lf 14496628744) (lf 7449960491) (lf 7449960491)) (lf 3441021))) (node (node (node (lf 9463472261) (lf 107213658783784) (lf 9463472261) (lf 9463472261)) (node (lf 8633859947400709554314) (lf 85770229252124) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 62127843385361) (lf 109959485063240) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880279) (lf 130852890460196) (lf 16577880279) (lf 16577880279))) (node (node (lf 112710479093893) (lf 112158508154915) (lf 112710479093893) (lf 112710479093893)) (node (lf 1098977826827436180) (lf 86869740879902) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728667) (lf 1130485979774369812) (lf 1728667) (lf 1728667)) (node (lf 3473693) (lf 1108004268743245892) (lf 3473693) (lf 3473693))) (node (node (lf 47832447049751) (lf 819749693805658128) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 6715425585324827770924) (lf 1728707) (lf 1728707)) (node (lf 16443580645) (lf 1044942876092203076) (lf 16443580645) (lf 16443580645)) (lf 3490135)) (node (node (lf 95119098552453) (lf 711654509474201628) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560262138234951729288) (lf 95665968021550) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129722466349) (lf 1044953869933412360) (lf 62129722466349) (lf 62129722466349)) (lf 107213926793232))) (node (node (node (lf 2617434119) (lf 94564442800163) (lf 2617434119) (lf 2617434119)) (node (lf 1062944631225090188) (lf 6641602572536254922782) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308438262509879364) (lf 112158642667596) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1024123) (lf 972886382303821862) (lf 1024123) (lf 1024123))) (node (node (lf 9961448981879698046982) (lf 10939662432) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 93696104730989123407757334) (lf 783718700582027304) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 138003206029334) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 3825393673) (lf 95665967710224) (lf 3825393673) (lf 3825393673)) (node (lf 8412634141899923931268) (lf 7527172396562072010796) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7986798663) (lf 138003206504528) (lf 7986798663) (lf 7986798663)) (lf 3260771)) (node (node (lf 88859811120685952419553314) (lf 7527046286976412385308) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 59928551661581) (lf 900818889037381684) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129856929839) (lf 91268994875406) (lf 62129856929839) (lf 62129856929839)) (lf 878296495806578716))) (node (node (node (lf 4899086345) (lf 918841538447507508) (lf 4899086345) (lf 4899086345)) (node (lf 130853629116558) (lf 783713204097630238) (lf 130853629116558) (lf 130853629116558)) (node (lf 135804250415255) (lf 117656200904790) (lf 135804250415255) (lf 135804250415255)) (node (lf 14093884496544365527102) (lf 114362497499206) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1225023080250851336) (lf 13087260796) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1007677) (lf 7896107275837910876200) (lf 1007677) (lf 1007677)) (node (lf 843877) (lf 1130531060959739942) (lf 843877) (lf 843877)) (lf 3277113)) (node (node (lf 10478164980977407000588) (lf 918844280247222288) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 57729259987013) (lf 94566322274348) (lf 57729259987013) (lf 57729259987013)) (node (lf 13282160193960349040712) (lf 81372987424776) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3457393)) (node (node (lf 8486322021408760414342) (lf 6715425576528734748700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8707800064226900869260) (lf 98964368785460) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1657386792662171728) (lf 129752305074196) (lf 1657386792662171728) (lf 1657386792662171728)) (lf 107212853706780))))) (node (node (node (node (node (lf 286727) (lf 878297595452440606) (lf 286727) (lf 286727)) (node (lf 57727112241189) (lf 810733702350274588) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730827) (lf 900819987475267638) (lf 16040730827) (lf 16040730827)) (node (lf 16577896691) (lf 972891878654083092) (lf 16577896691) (lf 16577896691))) (node (node (lf 92368171745412) (lf 107214464221236) (lf 92368171745412) (lf 92368171745412)) (node (lf 3691405331) (lf 7896017198347805163550) (lf 3691405331) (lf 3691405331)) (node (lf 135804116066455) (lf 138004279394331) (lf 135804116066455) (lf 135804116066455)) (node (lf 3219847) (lf 127557308317776) (lf 3219847) (lf 3219847))) (node (node (lf 10134659219) (lf 900805692213133328) (lf 10134659219) (lf 10134659219)) (node (lf 94905178124558540946620442) (lf 918826688598081576) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1990885) (lf 2056248) (lf 1990885) (lf 1990885)) (lf 3547567)) (node (node (lf 14832345229) (lf 109959619084304) (lf 14832345229) (lf 14832345229)) (node (lf 57729796874309) (lf 7379508373079091216430) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 7674521149379438624776) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 3309941))) (node (node (node (lf 7158066364012550996100) (lf 107212987940894) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1044928033423917192) (lf 918820094212669468) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1071978771065159822) (lf 100063880544310) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 134706416615604) (lf 972891878788300822) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 24740152582155) (lf 963880284506996808) (lf 24740152582155) (lf 24740152582155)) (node (lf 64324987297813) (lf 918821193724297246) (lf 64324987297813) (lf 64324987297813)) (node (lf 104576584825608356753915930) (lf 1130537656016338952) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3375377) (lf 118760543928376) (lf 3375377) (lf 3375377))) (node (node (lf 85771907383428) (lf 86868935032848) (lf 85771907383428) (lf 85771907383428)) (node (lf 8523341879) (lf 92367433367592) (lf 8523341879) (lf 8523341879)) (node (lf 7852597349) (lf 138004682096696) (lf 7852597349) (lf 7852597349)) (lf 3391821)) (node (node (lf 1351843) (lf 7516979216) (lf 1351843) (lf 1351843)) (node (lf 119311039013061) (lf 900815590502498350) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040943787) (lf 936823494652919816) (lf 16040943787) (lf 16040943787)) (lf 3383707))) (node (node (node (lf 11074117765) (lf 92369916510248) (lf 11074117765) (lf 11074117765)) (node (lf 11068532865973856059428) (lf 6346436652957855711262) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 1728595) (lf 963882476215369804) (lf 1728595) (lf 1728595)) (node (lf 135805995245751) (lf 972886382169604132) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 918828891447050372) (lf 13087014996) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 65425170178103) (lf 6641602578033813061672) (lf 65425170178103) (lf 65425170178103)) (node (lf 6510321749) (lf 1130511268542185492) (lf 6510321749) (lf 6510321749)) (node (lf 3440927) (lf 1098997069622706246) (lf 3440927) (lf 3440927))) (node (node (lf 118208171532423) (lf 94564442800144) (lf 118208171532423) (lf 118208171532423)) (node (lf 55531042054213) (lf 810742498443296812) (lf 55531042054213) (lf 55531042054213)) (node (lf 16443547845) (lf 1130538759554515012) (lf 16443547845) (lf 16443547845)) (lf 3318163)) (node (node (lf 99517413499013) (lf 6420223628153316507676) (lf 99517413499013) (lf 99517413499013)) (node (lf 12175328511995280900106) (lf 95665028595758) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 110016824868412175078228012) (lf 90169349013516) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (lf 117660831105040))) (node (node (node (lf 11208302727) (lf 107213927448620) (lf 11208302727) (lf 11208302727)) (node (lf 11142112669538808283150) (lf 7895981169550786134046) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1761367) (lf 7516979284) (lf 1761367) (lf 1761367)) (node (lf 68727329366077) (lf 1769528) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10671480967) (lf 8322285635) (lf 10671480967) (lf 10671480967)) (node (lf 100617260679318) (lf 7527082322370501181480) (lf 100617260679318) (lf 100617260679318)) (node (lf 6376054815) (lf 1130538756467507222) (lf 6376054815) (lf 6376054815)) (lf 3506477)) (node (node (lf 153935386165256) (lf 98962489376784) (lf 153935386165256) (lf 153935386165256)) (node (lf 12027736542807803314182) (lf 918828890439909420) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15638257831) (lf 138004548747372) (lf 15638257831) (lf 15638257831)) (lf 3211625)) (node (node (lf 96218610196615) (lf 774704906136551452) (lf 96218610196615) (lf 96218610196615)) (node (lf 100344827939109294114897932) (lf 918833288352202804) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 69826438291503) (lf 129751902421006) (lf 69826438291503) (lf 69826438291503)) (lf 900805692213452828)))) (node (node (node (node (lf 1138821) (lf 918841536971112478) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 819740899725983772) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027382927) (lf 918834387998048310) (lf 14027382927) (lf 14027382927)) (node (lf 16309182643) (lf 10066788374) (lf 16309182643) (lf 16309182643))) (node (node (lf 109962438189190) (lf 107214464335924) (lf 109962438189190) (lf 109962438189190)) (node (lf 16308936883) (lf 810734802801426462) (lf 16308936883) (lf 16308936883)) (node (lf 9076770979996205891734) (lf 16845438984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3350935) (lf 15839461484) (lf 3350935) (lf 3350935))) (node (node (lf 14161207443) (lf 85768349646864) (lf 14161207443) (lf 14161207443)) (node (lf 1400987) (lf 918826691416653864) (lf 1400987) (lf 1400987)) (node (lf 1990887) (lf 2056408) (lf 1990887) (lf 1990887)) (lf 3342661)) (node (node (lf 10551960965571011592206) (lf 112157702848528) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12101532530700077023300) (lf 810743596881182766) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 15638241481) (lf 91268592222216) (lf 15638241481) (lf 15638241481)) (lf 3342711))) (node (node (node (lf 4630585349) (lf 878301994170105896) (lf 4630585349) (lf 4630585349)) (node (lf 3154485291) (lf 85770229153820) (lf 3154485291) (lf 3154485291)) (node (lf 53331750395977) (lf 918844283468480584) (lf 53331750395977) (lf 53331750395977)) (node (lf 65428660084791) (lf 11006312484) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 42334217707533) (lf 109964250038344) (lf 42334217707533) (lf 42334217707533)) (node (lf 99517816152213) (lf 86869740781598) (lf 99517816152213) (lf 99517816152213)) (node (lf 2056413) (lf 16845471756) (lf 2056413) (lf 2056413)) (node (lf 3391763) (lf 972886384317087812) (lf 3391763) (lf 3391763))) (node (node (lf 1237015) (lf 783718697226534928) (lf 1237015) (lf 1237015)) (node (lf 565315) (lf 7527055302971760164908) (lf 565315) (lf 565315)) (node (lf 7315693637) (lf 891820488761327684) (lf 7315693637) (lf 7315693637)) (lf 3211601)) (node (node (lf 1351717) (lf 8456634384) (lf 1351717) (lf 1351717)) (node (lf 128107668971721) (lf 918829987938271278) (lf 128107668971721) (lf 128107668971721)) (node (lf 68726792478765) (lf 972885280778911752) (lf 68726792478765) (lf 68726792478765)) (lf 3506559))) (node (node (node (lf 13221798021) (lf 810742501865848876) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7527028273677414498334) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438002440724053245970) (lf 112158642438220) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 2023657) (lf 14496874534) (lf 2023657) (lf 2023657))) (node (node (lf 17043571204107) (lf 8456405059) (lf 17043571204107) (lf 17043571204107)) (node (lf 30239992635415) (lf 774711503206318120) (lf 30239992635415) (lf 30239992635415)) (node (lf 8389369941) (lf 1130531059751780372) (lf 8389369941) (lf 8389369941)) (node (lf 3178789) (lf 8707908152260916215888) (lf 3178789) (lf 3178789))) (node (node (lf 963857191810515078) (lf 810743593928343568) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 118760544624710) (lf 1892455) (lf 1892455)) (lf 3473761)) (node (node (lf 6641602578041397330052) (lf 756690505747988508) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1925323) (lf 95665968250926) (lf 1925323) (lf 1925323)) (node (lf 130307833233580) (lf 14496661516) (lf 130307833233580) (lf 130307833233580)) (lf 13087244304))) (node (node (node (lf 13355835527) (lf 107214061338670) (lf 13355835527) (lf 13355835527)) (node (lf 11142328850567594819598) (lf 774706005782396958) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248672278) (lf 8456634452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 14020088513050138345532) (lf 16509747256) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 9346855575561) (lf 8322416675) (lf 9346855575561) (lf 9346855575561)) (node (lf 3825655861) (lf 810740300225347624) (lf 3825655861) (lf 3825655861)) (node (lf 1826975) (lf 137999715598372) (lf 1826975) (lf 1826975)) (lf 3506479)) (node (node (lf 221203) (lf 918834384642424848) (lf 221203) (lf 221203)) (node (lf 15503794375) (lf 94566322176044) (lf 15503794375) (lf 15503794375)) (node (lf 16577781959) (lf 1130537662458789992) (lf 16577781959) (lf 16577781959)) (lf 3195245)) (node (node (lf 127004935774343) (lf 7527055294175667142684) (lf 127004935774343) (lf 127004935774343)) (node (lf 130306960662733) (lf 98964368687156) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040911023) (lf 90169885884436) (lf 16040911023) (lf 16040911023)) (lf 963856087936163868)))) (node (node (node (node (lf 1138823) (lf 963877533244899358) (lf 1138823) (lf 1138823)) (node (lf 10920724715757726105608) (lf 819740902544556060) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 16040681671) (lf 100064014532662) (lf 16040681671) (lf 16040681671)) (node (lf 68727329415221) (lf 14496743446) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 9597722763) (lf 107214598307894) (lf 9597722763) (lf 9597722763)) (node (lf 8929043885775664726162) (lf 819742001921966110) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14564376776) (lf 891787497707888648) (lf 14564376776) (lf 14564376776)) (node (lf 3514795) (lf 129757942218856) (lf 3514795) (lf 3514795))) (node (node (lf 1946329093) (lf 756691601501437968) (lf 1946329093) (lf 1946329093)) (node (lf 4094074925) (lf 963862685677174824) (lf 4094074925) (lf 4094074925)) (node (lf 1925315) (lf 16846274670) (lf 1925315) (lf 1925315)) (lf 3293511)) (node (node (lf 14966579351) (lf 6443139088) (lf 14966579351) (lf 14966579351)) (node (lf 119310502125765) (lf 7527091332868290822190) (lf 119310502125765) (lf 119310502125765)) (node (lf 1049465172316979368) (lf 107761266884616) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3375485))) (node (node (node (lf 2483200005) (lf 918841537642201128) (lf 2483200005) (lf 2483200005)) (node (lf 15772000427) (lf 963856090486456348) (lf 15772000427) (lf 15772000427)) (node (lf 62127843418129) (lf 109959619182664) (lf 62127843418129) (lf 62127843418129)) (node (lf 65427854778423) (lf 14496858148) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 112710479093899) (lf 112163273048140) (lf 112710479093899) (lf 112710479093899)) (node (lf 99517749035156) (lf 963857189998084126) (lf 99517749035156) (lf 99517749035156)) (node (lf 1826971) (lf 1130531059349127182) (lf 1826971) (lf 1826971)) (node (lf 3375389) (lf 8707800059272789360708) (lf 3375389) (lf 3375389))) (node (node (lf 3691241495) (lf 92367432777744) (lf 3691241495) (lf 3691241495)) (node (lf 1614019) (lf 783720900679024684) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 118760409694235) (lf 6778560549) (lf 6778560549)) (lf 3424597)) (node (node (lf 88255274378863047984037892) (lf 6641539521041959993372) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8560262142083443769540) (lf 95663954755630) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129722662957) (lf 8560181037701221892104) (lf 62129722662957) (lf 62129722662957)) (lf 86865915133968))) (node (node (node (lf 4764803079) (lf 918828887084204067) (lf 4764803079) (lf 4764803079)) (node (lf 95119165653132) (lf 756691607138664478) (lf 95119165653132) (lf 95119165653132)) (node (lf 1089988771729391762) (lf 112158508318796) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1908953) (lf 118758396330022) (lf 1908953) (lf 1908953))) (node (node (lf 25840603766799) (lf 117660831416406) (lf 25840603766799) (lf 25840603766799)) (node (lf 93694038668630720082395158) (lf 7379481348182792060968) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8389369885) (lf 16845553686) (lf 8389369885) (lf 8389369885)) (lf 3162407)) (node (node (lf 7896026205551422750854) (lf 963865983540641808) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907571875973) (lf 819749697698054188) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274535) (lf 1130533262130511942) (lf 7047274535) (lf 7047274535)) (lf 3162467)) (node (node (lf 8412526040113556504708) (lf 6420241642551826022428) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 59928820162629) (lf 819754096549871668) (lf 59928820162629) (lf 59928820162629)) (node (lf 130307430383788) (lf 81373390077966) (lf 130307430383788) (lf 130307430383788)) (lf 878288799225069596))) (node (node (node (lf 1122313) (lf 107214061568046) (lf 1122313) (lf 1122313)) (node (lf 96218677297294) (lf 783713202218582046) (lf 96218677297294) (lf 96218677297294)) (node (lf 122610110881943) (lf 117656200675414) (lf 122610110881943) (lf 122610110881943)) (node (lf 14093884496544902529118) (lf 127556503011396) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1224988445433233416) (lf 13087260784) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 516157) (lf 819747499614322728) (lf 516157) (lf 516157)) (node (lf 1585320401457348688) (lf 137999849816102) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3506485)) (node (node (lf 1269899) (lf 100063074762768) (lf 1269899) (lf 1269899)) (node (lf 8486466154191170060422) (lf 963864886579478572) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1908841) (lf 76974940848136) (lf 1908841) (lf 1908841)) (lf 3285391)) (node (node (lf 6715398561535624495238) (lf 783712104586002460) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 130306960629901) (lf 963869284625989684) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856913489) (lf 114359142055956) (lf 62129856913489) (lf 62129856913489)) (lf 85769423446044)))) (node (node (node (node (lf 1204363) (lf 107212987826206) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 900805695837372444) (lf 128104447402121) (lf 128104447402121)) (node (lf 16040845455) (lf 963870384271835190) (lf 16040845455) (lf 16040845455)) (node (lf 64328208916533) (lf 936831191234314262) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 13624270987) (lf 107214598537270) (lf 13624270987) (lf 13624270987)) (node (lf 33538930286629) (lf 900806795214782494) (lf 33538930286629) (lf 33538930286629)) (node (lf 778323) (lf 138003205914632) (lf 778323) (lf 778323)) (node (lf 3244301) (lf 135255768875116) (lf 3244301) (lf 3244301))) (node (node (lf 46732801187861) (lf 918821190502694928) (lf 46732801187861) (lf 46732801187861)) (node (lf 8389107757) (lf 92366493712424) (lf 8389107757) (lf 8389107757)) (node (lf 1597603) (lf 138001997414456) (lf 1597603) (lf 1597603)) (lf 3162443)) (node (node (lf 303139) (lf 117654187327504) (lf 303139) (lf 303139)) (node (lf 128107132035271) (lf 819750798014988334) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040960235) (lf 127552476479496) (lf 16040960235) (lf 16040960235)) (lf 3473789))) (node (node (node (lf 10000343173) (lf 92369916395560) (lf 10000343173) (lf 10000343173)) (node (lf 1417261) (lf 85770363469852) (lf 1417261) (lf 1417261)) (node (lf 62128917192721) (lf 109959619280968) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577880247) (lf 134151425392676) (lf 16577880247) (lf 16577880247))) (node (node (lf 112711552835717) (lf 112163273277516) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152566636692) (lf 86869875097630) (lf 134152566636692) (lf 134152566636692)) (node (lf 2056395) (lf 1130493676355878932) (lf 2056395) (lf 2056395)) (node (lf 3490077) (lf 972891882009526342) (lf 3490077) (lf 3490077))) (node (node (lf 100615985488019) (lf 900814488306286608) (lf 100615985488019) (lf 100615985488019)) (node (lf 1613893) (lf 7379508371979579588652) (lf 1613893) (lf 1613893)) (node (lf 15638241445) (lf 1130531062973005892) (lf 15638241445) (lf 15638241445)) (lf 3539287)) (node (node (lf 125905692598437) (lf 711654510547943452) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262142083443769480) (lf 963865984212058158) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 68726792429613) (lf 78074720927756) (lf 68726792429613) (lf 68726792429613)) (lf 107214061027344))) (node (node (node (lf 4764917767) (lf 94568939520044) (lf 4764917767) (lf 4764917767)) (node (lf 129753983254668) (lf 6715389548831227346974) (lf 129753983254668) (lf 129753983254668)) (node (lf 12544200348022960848916) (lf 112158642765900) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 1040507) (lf 8560226090190170095654) (lf 1040507) (lf 1040507))) (node (node (lf 96217938911371) (lf 7516979267) (lf 96217938911371) (lf 96217938911371)) (node (lf 100617327796375) (lf 783718702461075496) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510338135) (lf 1130531059885998102) (lf 6510338135) (lf 6510338135)) (lf 3457321)) (node (node (lf 3825377289) (lf 900818886352863248) (lf 3825377289) (lf 3825377289)) (node (lf 1026930679425286276) (lf 918828887621337132) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986798631) (lf 1044949473161969744) (lf 7986798631) (lf 7986798631)) (lf 3309923)) (node (node (lf 88859811084653856798556166) (lf 774704903452196892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 100344827939109294114947140) (lf 900818889976905780) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 69826572574823) (lf 9529917454) (lf 69826572574823) (lf 69826572574823)) (lf 783712101566103580))) (node (node (node (lf 4899282953) (lf 107214463991860) (lf 4899282953) (lf 4899282953)) (node (lf 1071952929991475342) (lf 783713204902936606) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 135804116164807) (lf 8322416736) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457101795695841518534718) (lf 14497136710) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1225023080250834952) (lf 774704900767711248) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 516147) (lf 900812290893873192) (lf 516147) (lf 516147)) (node (lf 942181) (lf 1130533259983028262) (lf 942181) (lf 942181)) (lf 3359035)) (node (node (lf 10478164998020038606868) (lf 109956800512016) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 40136939708425) (lf 94566456492076) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282160193960349040680) (lf 7674512142180183867400) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3482023)) (node (node (lf 8486322024707295297670) (lf 7527082315773431414812) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707854109071898132620) (lf 98964503003188) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1657386792662138960) (lf 134150351650836) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 85770363232284))))) (node (node (node (node (node (lf 548875) (lf 878301993499017246) (lf 548875) (lf 548875)) (node (lf 31338833174537) (lf 810733703155580956) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027415695) (lf 900819988549009462) (lf 14027415695) (lf 14027415695)) (node (lf 16443662515) (lf 1062968269248233492) (lf 16443662515) (lf 16443662515))) (node (node (lf 109960357789828) (lf 98966986260532) (lf 109960357789828) (lf 109960357789828)) (node (lf 92487031301390908245950482) (lf 810734800788160542) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 1130481580922486792) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3293443) (lf 129756331606096) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 918820090991050768) (lf 12013707411) (lf 12013707411)) (node (lf 1466539) (lf 918826689403387944) (lf 1466539) (lf 1466539)) (node (lf 1876163) (lf 16845930564) (lf 1876163) (lf 1876163)) (lf 3178821)) (node (node (lf 990878240020267148) (lf 112155823800336) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 44535120437257) (lf 7527082325669036064814) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 8707538817509052563464) (lf 15638257865) (lf 15638257865)) (lf 3211639))) (node (node (node (lf 1089541) (lf 774711505823563816) (lf 1089541) (lf 1089541)) (node (lf 127554691580040) (lf 918820094346887196) (lf 127554691580040) (lf 127554691580040)) (node (lf 1071978771065127054) (lf 100064014762038) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 2023543) (lf 8560226081394077073430) (lf 2023543) (lf 2023543))) (node (node (lf 24740152582149) (lf 109964249792584) (lf 24740152582149) (lf 24740152582149)) (node (lf 93089501971846011145191444) (lf 918821193858514974) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1827037) (lf 1130538755527983112) (lf 1827037) (lf 1827037)) (node (lf 3408145) (lf 118761215098936) (lf 3408145) (lf 3408145))) (node (node (lf 98966516703378) (lf 86869740339216) (lf 98966516703378) (lf 98966516703378)) (node (lf 4228243487) (lf 92367433465896) (lf 4228243487) (lf 4228243487)) (node (lf 7047258181) (lf 138005084799032) (lf 7047258181) (lf 7047258181)) (lf 3457357)) (node (node (lf 1368227) (lf 8322285584) (lf 1368227) (lf 1368227)) (node (lf 128107668906181) (lf 900815591307804718) (lf 128107668906181) (lf 128107668906181)) (node (lf 9224444023324234301610) (lf 118756383064072) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408255))) (node (node (node (lf 13221601413) (lf 107213659029544) (lf 13221601413) (lf 13221601413)) (node (lf 11068532857727317475340) (lf 6420223629252828135454) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5839167571) (lf 112156629172300) (lf 5839167571) (lf 5839167571)) (node (lf 135805189939383) (lf 11140530214) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 918828892453707914) (lf 13087146068) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 31339772698647) (lf 7379472340983537303592) (lf 31339772698647) (lf 31339772698647)) (node (lf 6510321741) (lf 1130512368053829652) (lf 6510321741) (lf 6510321741)) (node (lf 3473695) (lf 1108004268877463622) (lf 3473695) (lf 3473695))) (node (node (lf 118209782210711) (lf 94565516541968) (lf 118209782210711) (lf 118209782210711)) (node (lf 46734143692805) (lf 810742499248603180) (lf 46734143692805) (lf 46734143692805)) (node (lf 16443547813) (lf 936857584546742342) (lf 16443547813) (lf 16443547813)) (lf 3375457)) (node (node (lf 125906229502117) (lf 6641584557038233780252) (lf 125906229502117) (lf 125906229502117)) (node (lf 1679563) (lf 95665833902126) (lf 1679563) (lf 1679563)) (node (lf 130307900154029) (lf 972867688861040652) (lf 130307900154029) (lf 130307900154029)) (lf 6442999824))) (node (node (node (lf 13355786375) (lf 107213927465004) (lf 13355786375) (lf 13355786375)) (node (lf 11142328850567594852390) (lf 774706003769131038) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426780905495) (lf 8322285652) (lf 65426780905495) (lf 65426780905495)) (node (lf 14020088513050675347548) (lf 15570108472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11745222791) (lf 13087244384) (lf 11745222791) (lf 11745222791)) (node (lf 135252212596902) (lf 810740297540993064) (lf 135252212596902) (lf 135252212596902)) (node (lf 8523603999) (lf 1130494776941264932) (lf 8523603999) (lf 8523603999)) (lf 3359023)) (node (node (lf 153935386148872) (lf 98963563118608) (lf 153935386148872) (lf 153935386148872)) (node (lf 98531217821732469624815622) (lf 963864884029325356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577847527) (lf 138004682965102) (lf 16577847527) (lf 16577847527)) (lf 3260777)) (node (node (lf 127005338443943) (lf 774704906270769180) (lf 127005338443943) (lf 127005338443943)) (node (lf 114912724082885) (lf 918833288486420532) (lf 114912724082885) (lf 114912724082885)) (node (lf 110621361578709332567834670) (lf 135249460641806) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 900827138327379996)))) (node (node (node (node (lf 1204357) (lf 86867056287774) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 819740900531290140) (lf 57728185999397) (lf 57728185999397)) (node (lf 16040845521) (lf 100062001266742) (lf 16040845521) (lf 16040845521)) (node (lf 9224480056519836713138) (lf 107762206408726) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 109962438189188) (lf 900827140072210486) (lf 109962438189188) (lf 109962438189188)) (node (lf 12282388627) (lf 7527091324072197799966) (lf 12282388627) (lf 12282388627)) (node (lf 9076798002144061472918) (lf 137997836550152) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3416479) (lf 15973679214) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 85769423388688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 2056363) (lf 92365419872296) (lf 2056363) (lf 2056363)) (node (lf 1892547) (lf 16846225512) (lf 1892547) (lf 1892547)) (lf 3162439)) (node (node (lf 10551960982613777399830) (lf 112158508154896) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 12101424440460528091144) (lf 810743597954924590) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 15638241449) (lf 747672308692598792) (lf 15638241449) (lf 15638241449)) (lf 3449251))) (node (node (node (lf 1409392645) (lf 900812289282998307) (lf 1409392645) (lf 1409392645)) (node (lf 7181033515) (lf 85770363371548) (lf 7181033515) (lf 7181033515)) (node (lf 44535388905489) (lf 109957605916744) (lf 44535388905489) (lf 44535388905489)) (node (lf 69826975162455) (lf 107763145932836) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 42334217805837) (lf 112163272949836) (lf 42334217805837) (lf 42334217805837)) (node (lf 134702322573477) (lf 86869874999326) (lf 134702322573477) (lf 134702322573477)) (node (lf 1827027) (lf 1130485979371716622) (lf 1827027) (lf 1827027)) (node (lf 3375385) (lf 8560181070686570725444) (lf 3375385) (lf 3375385))) (node (node (lf 2080563219) (lf 900812289282998288) (lf 2080563219) (lf 2080563219)) (node (lf 581699) (lf 783720898799976492) (lf 581699) (lf 581699)) (node (lf 7315693605) (lf 1130512371275055172) (lf 7315693605) (lf 7315693605)) (lf 3195219)) (node (node (lf 29140078370853) (lf 8456732688) (lf 29140078370853) (lf 29140078370853)) (node (lf 119311039013001) (lf 918829989012013102) (lf 119311039013001) (lf 119311039013001)) (node (lf 59930564993069) (lf 8560172030501967134728) (lf 59930564993069) (lf 59930564993069)) (lf 3539327))) (node (node (node (lf 1105927) (lf 878300894926897196) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 756691604454309918) (lf 130303739125925) (lf 130303739125925)) (node (lf 16309215443) (lf 963882478765523020) (lf 16309215443) (lf 16309215443)) (node (lf 2023641) (lf 127554489745446) (lf 2023641) (lf 2023641))) (node (node (lf 25839664226315) (lf 13087260756) (lf 25839664226315) (lf 25839664226315)) (node (lf 65424633258023) (lf 774711503340535848) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241820701) (lf 1130533258775068692) (lf 6241820701) (lf 6241820701)) (node (lf 3195173) (lf 9003056057440805912656) (lf 3195173) (lf 3195173))) (node (node (lf 963870386419851410) (lf 819750793317302288) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 97926681115941660810297348) (lf 819749695819005996) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449944167) (lf 138003206422598) (lf 7449944167) (lf 7449944167)) (lf 3490145)) (node (node (lf 8412526040113757855906) (lf 756690506821730332) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1663115) (lf 95665968349230) (lf 1663115) (lf 1663115)) (node (lf 1067481769849749676) (lf 127552744914956) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 8456265744))) (node (node (node (lf 11208417415) (lf 963877534318641198) (lf 11208417415) (lf 11208417415)) (node (lf 96218744414351) (lf 6641611579735509680158) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 8456732756) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852565098911132447113276) (lf 108864805060676) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 44531361898509) (lf 13087244400) (lf 44531361898509) (lf 44531361898509)) (node (lf 3825655849) (lf 810740300359565352) (lf 3825655849) (lf 3825655849)) (node (lf 1585320401457348688) (lf 1130533259848810532) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3277107)) (node (node (lf 1286299) (lf 100061195714576) (lf 1286299) (lf 1286299)) (node (lf 127008023060679) (lf 94566456393772) (lf 127008023060679) (lf 127008023060679)) (node (lf 16577781927) (lf 1130538761970434152) (lf 16577781927) (lf 16577781927)) (lf 3244397)) (node (node (lf 100617059360903) (lf 783712102706954268) (lf 100617059360903) (lf 100617059360903)) (node (lf 121510062301325) (lf 98964502904884) (lf 121510062301325) (lf 121510062301325)) (node (lf 131407344877742) (lf 91269397528596) (lf 131407344877742) (lf 131407344877742)) (lf 89620667432988)))) (node (node (node (node (lf 1204359) (lf 86867861594142) (lf 1204359) (lf 1204359)) (node (lf 10920940896786378424328) (lf 900805693824106524) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 13624729743) (lf 963870382258569270) (lf 13624729743) (lf 13624729743)) (node (lf 68727329300565) (lf 127553416003606) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 11476770955) (lf 100063074762787) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 819742002056183838) (lf 1482805) (lf 1482805)) (node (lf 778333) (lf 1130512367248523272) (lf 778333) (lf 778333)) (node (lf 3383707) (lf 130857453863016) (lf 3383707) (lf 3383707))) (node (node (lf 3557007381) (lf 774706000279355408) (lf 3557007381) (lf 3557007381)) (node (lf 4094074909) (lf 963862686750916648) (lf 4094074909) (lf 4094074909)) (node (lf 1925283) (lf 16846323828) (lf 1925283) (lf 1925283)) (lf 3342663)) (node (node (lf 999886538786652302) (lf 7516880912) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 128106595147973) (lf 7896026214343152943150) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449976939) (lf 108860778528776) (lf 7449976939) (lf 7449976939)) (lf 3391869))) (node (node (node (lf 4630683653) (lf 963877533915988008) (lf 4630683653) (lf 4630683653)) (node (lf 11745452171) (lf 963856090620674076) (lf 11745452171) (lf 11745452171)) (node (lf 62128917192777) (lf 963880278936961096) (lf 62128917192777) (lf 62128917192777)) (node (lf 13798732086116386390070) (lf 127554355527716) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 112711552835723) (lf 112157702848547) (lf 112711552835723) (lf 112711552835723)) (node (lf 134152566751396) (lf 963857190132301854) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728715) (lf 1130533258372415502) (lf 1728715) (lf 1728715)) (node (lf 3391773) (lf 1044953873959944260) (lf 3391773) (lf 3391773))) (node (node (lf 5838725143) (lf 783720896249823248) (lf 5838725143) (lf 5838725143)) (node (lf 1630403) (lf 783720901484331052) (lf 1630403) (lf 1630403)) (node (lf 107598678076773038304034852) (lf 118760410406980) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3359063)) (node (node (lf 88255274414891845003001860) (lf 7526983236581629083676) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7969930299079227113608) (lf 95665028497454) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68727060930637) (lf 972891877848776712) (lf 68727060930637) (lf 68727060930637)) (lf 107212987154448))) (node (node (node (lf 2617368583) (lf 918841537910636588) (lf 2617368583) (lf 2617368583)) (node (lf 129753983303844) (lf 756691607272882206) (lf 129753983303844) (lf 129753983303844)) (node (lf 64327135158341) (lf 112158642536524) (lf 64327135158341) (lf 64327135158341)) (node (lf 135256306680024) (lf 972885282792177702) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 9961376916589078724614) (lf 117660831432790) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 93696104730989123407855638) (lf 783718699776720936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14832738461) (lf 1130511268676403222) (lf 14832738461) (lf 14832738461)) (lf 3260711)) (node (node (lf 1543675913) (lf 95663954444304) (lf 1543675913) (lf 1543675913)) (node (lf 1026932878649893058) (lf 819749698503360556) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7986864231) (lf 1130534361642156102) (lf 7986864231) (lf 7986864231)) (lf 3195235)) (node (node (lf 1368103) (lf 6641602571436743295004) (lf 1368103) (lf 1368103)) (node (lf 44535388872717) (lf 819754096684089396) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 82472901722126) (lf 1957999) (lf 1957999)) (lf 756694358065217564))) (node (node (node (lf 1140924423) (lf 107214061666350) (lf 1140924423) (lf 1140924423)) (node (lf 130853629149350) (lf 7895990176750040891422) (lf 130853629149350) (lf 130853629149350)) (node (lf 135804250415303) (lf 117656066588758) (lf 135804250415303) (lf 135804250415303)) (node (lf 14093884496544902529086) (lf 129755526299716) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10035389073414974177288) (lf 8456732707) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 499755) (lf 7527172394363048755240) (lf 499755) (lf 499755)) (node (lf 193520556818512) (lf 1130511269750145062) (lf 193520556818512) (lf 193520556818512)) (lf 3359031)) (node (node (lf 1286173) (lf 100063880069136) (lf 1286173) (lf 1286173)) (node (lf 1646665) (lf 963864886713696300) (lf 1646665) (lf 1646665)) (node (lf 62129454227497) (lf 5534662808028219293704) (lf 62129454227497) (lf 62129454227497)) (lf 3375473)) (node (node (lf 8486322024707362447522) (lf 783712105391308828) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8707854109071898132676) (lf 963869284760207412) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129722695761) (lf 14496727060) (lf 62129722695761) (lf 62129722695761)) (lf 85769423708188)))) (node (node (node (node (lf 1335435) (lf 86869740642334) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 7896125283639350624284) (lf 128104447385737) (lf 128104447385737)) (node (lf 1071978771065159878) (lf 100063075106870) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 13724904574675183108148) (lf 972885281718435862) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 7453250302387237781643) (lf 100064014393398) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 31339638464533) (lf 7896125284738862252062) (lf 31339638464533) (lf 31339638464533)) (node (lf 778315) (lf 1130531058946473992) (lf 778315) (lf 778315)) (node (lf 3211535) (lf 135255903092846) (lf 3211535) (lf 3211535))) (node (node (lf 99516339626131) (lf 86867055984656) (lf 99516339626131) (lf 99516339626131)) (node (lf 8389107741) (lf 92367299018792) (lf 8389107741) (lf 8389107741)) (node (lf 8929278100447367282850) (lf 16846094392) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3244363)) (node (node (lf 319523) (lf 117655261069328) (lf 319523) (lf 319523)) (node (lf 114912455614601) (lf 819750798149206062) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906726091) (lf 129751499767816) (lf 15906726091) (lf 15906726091)) (lf 3506557))) (node (node (node (lf 11074084997) (lf 107213658914856) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 85770229383196) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078755400) (lf 109959485194312) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577781975) (lf 135250937036836) (lf 16577781975) (lf 16577781975))) (node (node (lf 112711552966797) (lf 112158642372643) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499191) (lf 86869741010974) (lf 1499191) (lf 1499191)) (node (lf 1663131) (lf 9933119508) (lf 1663131) (lf 1663131)) (node (lf 3522845) (lf 8560226107782356140102) (lf 3522845) (lf 3522845))) (node (node (lf 118208171532435) (lf 918828887084204048) (lf 118208171532435) (lf 118208171532435)) (node (lf 46734412161093) (lf 7527082324569524437036) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443613413) (lf 1130533261996294212) (lf 16443613413) (lf 16443613413)) (lf 3359067)) (node (node (lf 99517145063557) (lf 711654511353249820) (lf 99517145063557) (lf 99517145063557)) (node (lf 8560262142083443753096) (lf 963865985285799982) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 68726792233005) (lf 5534689831825006821388) (lf 68726792233005) (lf 68726792233005)) (lf 109964249595920))) (node (node (node (lf 4765048839) (lf 94564442988588) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 7379472335485979164702) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509879316) (lf 117654187327572) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2056435) (lf 13153894456) (lf 2056435) (lf 2056435))) (node (node (lf 10671480971) (lf 13087146080) (lf 10671480971) (lf 10671480971)) (node (lf 135801968418983) (lf 783718702595293224) (lf 135801968418983) (lf 135801968418983)) (node (lf 8523620447) (lf 1130533258909286422) (lf 8523620447) (lf 8523620447)) (lf 3375405)) (node (node (lf 1261038683465875464) (lf 918833285130780688) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 1026932878448541828) (lf 918828888426643500) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 6912794663) (lf 1130531063778312272) (lf 6912794663) (lf 6912794663)) (lf 3342691)) (node (node (lf 88859811120682653817520134) (lf 7895981168451274506268) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100344237589254090412032012) (lf 918833285667848244) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856897071) (lf 114358739402766) (lf 62129856897071) (lf 62129856897071)) (lf 878297595318222876))) (node (node (node (lf 79791760605864921497911300) (lf 98962489499700) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466419) (lf 783713205037154334) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 8456634464) (lf 118211661586583) (lf 118211661586583)) (node (lf 3162371) (lf 127556637229126) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 783712100156669968) (lf 1204243) (lf 1204243)) (node (lf 516139) (lf 900812291967615016) (lf 516139) (lf 516139)) (node (lf 106994141370981130044981282) (lf 1130534359494672422) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3391803)) (node (node (lf 10478164998020038606860) (lf 109957605818384) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 57729796874311) (lf 94566322405420) (lf 57729796874311) (lf 57729796874311)) (node (lf 108807456308923179341512744) (lf 8559955857719852957704) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3178869)) (node (node (lf 1384489) (lf 810733700471226396) (lf 1384489) (lf 1384489)) (node (lf 8707854107422429315212) (lf 98964368916532) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1657386792527921232) (lf 936830091722686484) (lf 1657386792527921232) (lf 1657386792527921232)) (lf 107212853723164))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 900806791725080606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 810733703289798684) (lf 57728185999399) (lf 57728185999399)) (node (lf 14966988999) (lf 918834387058524214) (lf 14966988999) (lf 14966988999)) (node (lf 16577880275) (lf 90170020102166) (lf 16577880275) (lf 16577880275))) (node (node (lf 900812293645844612) (lf 107214464319540) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 12282405043) (lf 810734801861902366) (lf 12282405043) (lf 12282405043)) (node (lf 8191327264458147414166) (lf 1130484879457419272) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3318163) (lf 130855843250256) (lf 3318163) (lf 3318163))) (node (node (lf 14161191059) (lf 85767544340496) (lf 14161191059) (lf 14161191059)) (node (lf 1466523) (lf 918826690477129768) (lf 1466523) (lf 1466523)) (node (lf 1876131) (lf 16845946950) (lf 1876131) (lf 1876131)) (lf 3195205)) (node (node (lf 1302559) (lf 963882476215304208) (lf 1302559) (lf 1302559)) (node (lf 57729259970569) (lf 810743596075876398) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257833) (lf 90169080578056) (lf 15638257833) (lf 15638257833)) (lf 3252619))) (node (node (node (lf 872488965) (lf 878296496611885096) (lf 872488965) (lf 872488965)) (node (lf 127554691563656) (lf 85768350105628) (lf 127554691563656) (lf 127554691563656)) (node (lf 1071978770662473870) (lf 100064014860342) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 69826975260759) (lf 91270471270436) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 24740957921293) (lf 109964249923656) (lf 24740957921293) (lf 24740957921293)) (node (lf 93091568025198314593337364) (lf 86867861733406) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1810643) (lf 1130484879725854732) (lf 1810643) (lf 1810643)) (node (lf 3457297) (lf 1044949469739221048) (lf 3457297) (lf 3457297))) (node (node (lf 98966046916740) (lf 86869874556944) (lf 98966046916740) (lf 98966046916740)) (node (lf 8523341871) (lf 6641611587432091074604) (lf 8523341871) (lf 8523341871)) (node (lf 7047258149) (lf 138005219033144) (lf 7047258149) (lf 7047258149)) (lf 3490125)) (node (node (lf 1400995) (lf 8456503312) (lf 1400995) (lf 1400995)) (node (lf 119310502109321) (lf 918829987132964910) (lf 119310502109321) (lf 119310502109321)) (node (lf 1941613) (lf 7305793433487435923464) (lf 1941613) (lf 1941613)) (lf 3441023))) (node (node (node (lf 11074183301) (lf 783720896249823267) (lf 11074183301) (lf 11074183301)) (node (lf 11068532865973856059404) (lf 6641584558137745408030) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7718215763) (lf 112157702914124) (lf 7718215763) (lf 7718215763)) (node (lf 1112522164304265398) (lf 107763280150566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 918828892453707908) (lf 8322187331) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65424767508519) (lf 774711501327269928) (lf 65424767508519) (lf 65424767508519)) (node (lf 8389402717) (lf 1130517865612050452) (lf 8389402717) (lf 8389402717)) (node (lf 3490079) (lf 1044953874765250640) (lf 3490079) (lf 3490079))) (node (node (lf 118209782145159) (lf 94566321848336) (lf 118209782145159) (lf 118209782145159)) (node (lf 55531042086981) (lf 810742499382820908) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369543845) (lf 1130517868967493702) (lf 15369543845) (lf 15369543845)) (lf 3408225)) (node (node (lf 125905692565637) (lf 7379454319987958022172) (lf 125905692565637) (lf 125905692565637)) (node (lf 15772262603) (lf 95665968119854) (lf 15772262603) (lf 15772262603)) (node (lf 130307497500845) (lf 9395699724) (lf 130307497500845) (lf 130307497500845)) (lf 13087014928))) (node (node (node (lf 10134610055) (lf 878300895061114926) (lf 10134610055) (lf 10134610055)) (node (lf 11142328842320922066958) (lf 774706004842872862) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12618104422856248672326) (lf 8456503380) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 14020088513050675347516) (lf 15838576696) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11745353871) (lf 8456503363) (lf 11745353871) (lf 11745353871)) (node (lf 135252212596886) (lf 810740298346299432) (lf 135252212596886) (lf 135252212596886)) (node (lf 1827031) (lf 11007123492) (lf 1827031) (lf 1827031)) (lf 3408175)) (node (node (lf 237595) (lf 98964368424976) (lf 237595) (lf 237595)) (node (lf 12027736550504384708614) (lf 94564443127852) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911047) (lf 1130533264412213352) (lf 16040911047) (lf 16040911047)) (lf 3342697)) (node (node (lf 100616656707719) (lf 6641611578635998052380) (lf 100616656707719) (lf 100616656707719)) (node (lf 121510062301381) (lf 98962489638964) (lf 121510062301381) (lf 121510062301381)) (node (lf 13503521126143666995246) (lf 82473304375316) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 918841536836894748)))) (node (node (node (node (lf 1335429) (lf 107212987596830) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 819740901605031964) (lf 57727112224777) (lf 57727112224777)) (node (lf 14966988943) (lf 100063075008566) (lf 14966988943) (lf 14966988943)) (node (lf 2007157) (lf 108861718052886) (lf 2007157) (lf 2007157))) (node (node (lf 1006739467) (lf 963877534855512118) (lf 1006739467) (lf 1006739467)) (node (lf 16308953267) (lf 819742000042917918) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 882780298318929928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3449251) (lf 16376332404) (lf 3449251) (lf 3449251))) (node (node (lf 1220629) (lf 85770228695056) (lf 1220629) (lf 1220629)) (node (lf 2056347) (lf 92366493614120) (lf 2056347) (lf 2056347)) (node (lf 1892515) (lf 15838576667) (lf 1892515) (lf 1892515)) (lf 3211591)) (node (node (lf 10551960982613777399822) (lf 112158642372624) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12101532530700077023240) (lf 810743598760230958) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 128108474212521) (lf 972868788104249352) (lf 128108474212521) (lf 128108474212521)) (lf 3187075))) (node (node (node (lf 2483134469) (lf 918826688060915747) (lf 2483134469) (lf 2483134469)) (node (lf 11745468587) (lf 963856088607408156) (lf 11745468587) (lf 11745468587)) (node (lf 62128917192781) (lf 109958679658568) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826975162423) (lf 108862657576996) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 81000834017446539126980612) (lf 963882483530252364) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 134702322573461) (lf 963857188119035934) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827019) (lf 16845488142) (lf 1827019) (lf 1827019)) (node (lf 3424537) (lf 972891881875308612) (lf 3424537) (lf 3424537))) (node (node (lf 3691175955) (lf 92365419511824) (lf 3691175955) (lf 3691175955)) (node (lf 614467) (lf 7895990184446622285868) (lf 614467) (lf 614467)) (node (lf 7852564549) (lf 936856485035114564) (lf 7852564549) (lf 7852564549)) (lf 3277139)) (node (node (lf 55528894275589) (lf 6346391615862070296604) (lf 55528894275589) (lf 55528894275589)) (node (lf 128107132035209) (lf 918829989817319470) (lf 128107132035209) (lf 128107132035209)) (node (lf 68727060930661) (lf 7674737322161552801800) (lf 68727060930661) (lf 68727060930661)) (lf 85766403489808))) (node (node (node (lf 1006706695) (lf 900814488306286627) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125901) (lf 756691605259616286) (lf 130303739125901) (lf 130303739125901)) (node (lf 14430134419) (lf 963882478899740748) (lf 14430134419) (lf 14430134419)) (node (lf 2007273) (lf 129753513033766) (lf 2007273) (lf 2007273))) (node (node (lf 17043571204103) (lf 117660831187030) (lf 17043571204103) (lf 17043571204103)) (node (lf 65424633258007) (lf 6641611585233067819048) (lf 65424633258007) (lf 65424633258007)) (node (lf 8389369933) (lf 1130534358286712852) (lf 8389369933) (lf 8389369933)) (node (lf 3260709) (lf 9076843033735778336848) (lf 3260709) (lf 3260709))) (node (node (lf 963870385950048390) (lf 918829986595848208) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 97926681115943859833552900) (lf 7896026213243641315372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7986815079) (lf 1044943975603830854) (lf 7986815079) (lf 7986815079)) (lf 3514795)) (node (node (lf 8412490009117514285188) (lf 756690507627036700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15772246155) (lf 819754094670823476) (lf 15772246155) (lf 15772246155)) (node (lf 130307833036972) (lf 129751768203276) (lf 130307833036972) (lf 130307833036972)) (lf 13087260688))) (node (node (node (lf 13355901063) (lf 95668451147822) (lf 13355901063) (lf 13355901063)) (node (lf 131403384971431) (lf 6715398556030482104350) (lf 131403384971431) (lf 131403384971431)) (node (lf 119311441748119) (lf 117655261151318) (lf 119311441748119) (lf 119311441748119)) (node (lf 69826975227999) (lf 114362363281476) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 44531361898505) (lf 8456634403) (lf 44531361898505) (lf 44531361898505)) (node (lf 3825639465) (lf 7379517376979811090472) (lf 3825639465) (lf 3825639465)) (node (lf 1585320401457348688) (lf 1130537657895387172) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3391797)) (node (node (lf 1302683) (lf 963870381587218448) (lf 1302683) (lf 1302683)) (node (lf 15503909063) (lf 963864884700430380) (lf 15503909063) (lf 15503909063)) (node (lf 15503777959) (lf 1130537662727225452) (lf 15503777959) (lf 15503777959)) (lf 3162479)) (node (node (lf 127005875364007) (lf 7895990175650529263644) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 963869282746941492) (lf 130306155323533) (lf 130306155323533)) (node (lf 62129856946281) (lf 9932570644) (lf 62129856946281) (lf 62129856946281)) (lf 85768349966364)))) (node (node (node (node (lf 1335431) (lf 107212987695134) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 900805694897848348) (lf 92919941079177) (lf 92919941079177)) (node (lf 14966907023) (lf 963870383332311094) (lf 14966907023) (lf 14966907023)) (node (lf 68727329300533) (lf 129752439291926) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 13624254603) (lf 100066497790006) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 900806793335734302) (lf 31339638579237) (lf 31339638579237)) (node (lf 761939) (lf 1130517864806744072) (lf 761939) (lf 761939)) (node (lf 3178761) (lf 130857722298476) (lf 3178761) (lf 3178761))) (node (node (lf 5704491029) (lf 783713199668314128) (lf 5704491029) (lf 5704491029)) (node (lf 8389107765) (lf 963862687556223016) (lf 8389107765) (lf 8389107765)) (node (lf 1990851) (lf 16846340214) (lf 1990851) (lf 1990851)) (lf 3424585)) (node (node (lf 1302685) (lf 8322187280) (lf 1302685) (lf 1302685)) (node (lf 110514274869385) (lf 819750796135940142) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960523) (lf 114358336749576) (lf 7449960523) (lf 7449960523)) (lf 3416479))) (node (node (node (lf 4630814725) (lf 92369916264488) (lf 4630814725) (lf 4630814725)) (node (lf 15772016811) (lf 85769423945756) (lf 15772016811) (lf 15772016811)) (node (lf 53331750363153) (lf 109958679756872) (lf 53331750363153) (lf 53331750363153)) (node (lf 13798700558169410289718) (lf 129753378816036) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 95118293049477) (lf 112163273179212) (lf 95118293049477) (lf 95118293049477)) (node (lf 134152566751380) (lf 86868935573534) (lf 134152566751380) (lf 134152566751380)) (node (lf 2056403) (lf 1130537656418992142) (lf 2056403) (lf 2056403)) (node (lf 3440925) (lf 1098997069488488516) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 810742494416699408) (lf 5838921751) (lf 5838921751)) (node (lf 1663171) (lf 783720901618548780) (lf 1663171) (lf 1663171)) (node (lf 15906709733) (lf 138003206406212) (lf 15906709733) (lf 15906709733)) (lf 3424599)) (node (node (lf 99517413531813) (lf 711654508668895260) (lf 99517413531813) (lf 99517413531813)) (node (lf 8560226109437932765320) (lf 95665833803822) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 68727060930605) (lf 8560226073697495678984) (lf 68727060930605) (lf 68727060930605)) (lf 92369915805712))) (node (node (node (lf 4764852231) (lf 107213927120940) (lf 4764852231) (lf 4764852231)) (node (lf 129753983303820) (lf 6420241643651337650206) (lf 129753983303820) (lf 129753983303820)) (node (lf 64327135043605) (lf 112158508449868) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 7674737338654227218470) (lf 2056315) (lf 2056315))) (node (node (lf 9961448974183116652550) (lf 7516979235) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 93696104703966975552176150) (lf 7895990182247599030312) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14832730268) (lf 1130512368188047382) (lf 14832730268) (lf 14832730268)) (lf 3309863)) (node (node (lf 3825393685) (lf 95665833492496) (lf 3825393685) (lf 3825393685)) (node (lf 918844288368394372) (lf 819749698637578284) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7449927751) (lf 1130538759688732742) (lf 7449927751) (lf 7449927751)) (lf 3228003)) (node (node (lf 30239724216359) (lf 6715389547731715719196) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928820162573) (lf 900818887963639860) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826572574827) (lf 90169483231246) (lf 69826572574827) (lf 69826572574827)) (lf 878294296783290396))) (node (node (node (lf 2751602697) (lf 107214061682734) (lf 2751602697) (lf 2751602697)) (node (lf 130853629149326) (lf 783713203023888414) (lf 130853629149326) (lf 130853629149326)) (node (lf 119311441649815) (lf 117656200806486) (lf 119311441649815) (lf 119311441649815)) (node (lf 14093884496544902398014) (lf 130855037943876) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1225023080250851340) (lf 8456732739) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 499739) (lf 900812290088566824) (lf 499739) (lf 499739)) (node (lf 193520556802128) (lf 1130512369261789222) (lf 193520556802128) (lf 193520556802128)) (lf 3424567)) (node (node (lf 10478020865789331144716) (lf 100064014286864) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 44535120453701) (lf 94565516967980) (lf 44535120453701) (lf 44535120453701)) (node (lf 62129453998121) (lf 78074452492296) (lf 62129453998121) (lf 62129453998121)) (lf 3408241)) (node (node (lf 8486285992611741450374) (lf 783712105525526556) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8117504253868195217548) (lf 98963563479092) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1657386792662171752) (lf 127553281785876) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 107212853608476)))) (node (node (node (node (lf 1597579) (lf 107212987924510) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 918820092333621276) (lf 92919873962120) (lf 92919873962120)) (node (lf 999913480043151502) (lf 100063880413238) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 16443662517) (lf 972886381230080022) (lf 16443662517) (lf 16443662517))) (node (node (lf 1155085) (lf 918844288233209928) (lf 1155085) (lf 1155085)) (node (lf 64325255864357) (lf 918821191845249054) (lf 64325255864357) (lf 64325255864357)) (node (lf 1007711) (lf 1130533257969762312) (lf 1007711) (lf 1007711)) (node (lf 3244303) (lf 118760409694264) (lf 3244303) (lf 3244303))) (node (node (lf 99516339626117) (lf 963857187447488528) (lf 99516339626117) (lf 99516339626117)) (node (lf 4228309039) (lf 92367433236520) (lf 4228309039) (lf 4228309039)) (node (lf 1876069) (lf 138004279394360) (lf 1876069) (lf 1876069)) (lf 3293515)) (node (node (lf 352291) (lf 117656066375696) (lf 352291) (lf 352291)) (node (lf 119310502125705) (lf 900815588623450158) (lf 119310502125705) (lf 119310502125705)) (node (lf 15906726059) (lf 130851011411976) (lf 15906726059) (lf 15906726059)) (lf 3539325))) (node (node (node (lf 13221568645) (lf 92369916493864) (lf 13221568645) (lf 13221568645)) (node (lf 59926403915789) (lf 85770363600924) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432137) (lf 109959619412040) (lf 14027432137) (lf 14027432137)) (node (lf 16577781943) (lf 118758262112292) (lf 16577781943) (lf 16577781943))) (node (node (lf 774704907278172292) (lf 112163273293900) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 31339772796967) (lf 86869875228702) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956932425629850) (lf 16845537300) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 9076734941847163109446) (lf 3359007) (lf 3359007))) (node (node (lf 118209782145171) (lf 94563637493776) (lf 118209782145171) (lf 118209782145171)) (node (lf 55530505183301) (lf 810742496564248620) (lf 55530505183301) (lf 55530505183301)) (node (lf 15906676933) (lf 1130534361507938372) (lf 15906676933) (lf 15906676933)) (lf 3391835)) (node (node (lf 125906229469349) (lf 711654511487467548) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663051) (lf 963865986091106350) (lf 1663051) (lf 1663051)) (node (lf 110016824881924623630630988) (lf 82472767504396) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 112163272884240))) (node (node (node (lf 9597689991) (lf 107213927219244) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 7527046288075924013086) (lf 25841409253391) (lf 25841409253391)) (node (lf 12544308434414017740820) (lf 117655261069396) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056427) (lf 13288128568) (lf 2056427) (lf 2056427))) (node (node (lf 11745222795) (lf 8322285603) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418967) (lf 6715425583125804515368) (lf 135801968418967) (lf 135801968418967)) (node (lf 6510338079) (lf 1130534358420930582) (lf 6510338079) (lf 6510338079)) (lf 3391789)) (node (node (lf 153933104447496) (lf 98961684070416) (lf 153933104447496) (lf 153933104447496)) (node (lf 1630279) (lf 918828889500385324) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 1130537660848177232) (lf 16040927463) (lf 16040927463)) (lf 3506533)) (node (node (lf 88859811120685952352403462) (lf 774704904257503260) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827885064449117683724) (lf 918833286473154612) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 69826572574767) (lf 14496677902) (lf 69826572574767) (lf 69826572574767)) (lf 878300893853155356))) (node (node (node (lf 110512261111943) (lf 107214464090164) (lf 110512261111943) (lf 110512261111943)) (node (lf 3691421747) (lf 6715425577628246376478) (lf 3691421747) (lf 3691421747)) (node (lf 135804116164759) (lf 8456732768) (lf 135804116164759) (lf 135804116164759)) (node (lf 3187075) (lf 130855172161606) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 810733698323546128) (lf 3422724115) (lf 3422724115)) (node (lf 516123) (lf 900812292772921384) (lf 516123) (lf 516123)) (node (lf 1892581) (lf 1130537658029604902) (lf 1892581) (lf 1892581)) (lf 3522875)) (node (node (lf 10537312397) (lf 109958679560208) (lf 10537312397) (lf 10537312397)) (node (lf 44535120453641) (lf 94566456623148) (lf 44535120453641) (lf 44535120453641)) (node (lf 13282128667113555558440) (lf 82472499068936) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3228021)) (node (node (lf 31338833174565) (lf 7896017197248293535772) (lf 31338833174565) (lf 31338833174565)) (node (lf 8707854109071898083468) (lf 98964503134260) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7986913395) (lf 972885281584218132) (lf 7986913395) (lf 7986913395)) (lf 756694358199435294))))))
set_option maxRecDepth 524288 in
private def p27377 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d6280cc3c507f5405e1038f7d202b3db42bf5013896a123a808c4eb078a1072807c7470e631e5c398500d87961722805c107097d13ee2a784fa869b0cac1a64fed833a154c7f641fb80da069417081fa8f1715441b144fb8ece1e2c27d500982fe04827eec0df00450d2e195852506953f567ea8730890315447e2447b890211ea20bc417097d3d3619a806f09060dca3aac5e709fa1dc43c887548ab70814028855b1fb91dae26e8f4c884b1e443b54421884212bc21250078a5e115c30e50058322052a801c03f01091bee3d186fb06053fde7fb8fe0a00313e41b14f13834a3c4a7ffc03b01093f767be85ff0c6e3f7436c4ffd8c820ba27fdc64109150d6e199835a9ff300ec0414ff781ae1a7c3884ff5896a12bc2424ff383fa3fc601c80829fdf00e40424fed858a07727f5c41f1fd312d42424359866601141ac4fe784ba179a7bec19d1ef917062ca85c09fcb11dc7ca450f8a1a143c0114fcb9f961c4a1acc3f106b111ee23d84be9fc7139c25f4fe18aae0d8a7efc17f0082030216ec2dd06213f76380878a8e131e443aa84fc83f306940fc447d88fa1c227edc19d00a23df62ad8f7c9fb3118c15e814e8e0f08dc18846998d321c1a7ebc19d0aba07727eac7970e8e13ba7e9c17f1fa301040634fcf80123f3600a81229f971d0c36b4f919f221c127e4c5110bd90d2e015834a88e714842bf446f88e611bc25f4fc79f8615fa7e2c3631f873d6c3b0479582fe048a246c335072e1e52245c48b095a12327b1c5431ec53b8e1998ee29f8301040bf8f809f7f156423283649f7b01840444fbb8ad601941b94fb980723e2a019c19b00653ede01e806501113ed60a7800d01093ece0ce82c7040e07747b685808d3f1e1c34f4fb18a2e142c23b83729f5f003400481489f5b00240a54fab82d2196c26e83290cee3b540c64fa989ce0da42424f1380e23c4a0a8c4e9091105360a8801502993e9e0d180430395174e1e2841e8b9f174c28085ce9f4b196426780ab07c616f41238fa38f361b863bd86e09f43109420e809b01d13e7e2a8857e9f3b08ac1344f9b8a8e074a7ccc2e104413e5e04980be9f2b040c0a54f9389fe14042f64f918f1e1c341b141b38aa2154c72b402f833600bc11f81b29f1f040c0934f8d812603a27c5c09301853e267428e870bde3a0a7c3c1a503f715b40fd47ad8f5a1bfe18187030dfd1e9e16a87a70def1e3437b4f858666151c1ae4f8384aa096c11880c09f03024c0604f7f834e08c4011469780a61a5a7bec2c703b93dee00b851c9ef315741b1c32d06c51e063b987809eef0a1c1884f758092048a7b9c1a50ad214727b8c10b08de114a7b7c05f01311a663c886989edb1d4c3b047299eb61ca234bc32d06c601f4386878f0d2d3dae1c4837d19293da611782729ecf349414e8cd088b311647b2c7990e671e343994edd8cb23b727b1c333074e1e5601f835a8c0f147432e8607097d1a363ca868d1ec31d1c2784f5f898e19927aec32b06950d8619683609eb71e3c38646678cb2199a7acc0610109199632c86649eaf196418b86669eab0cac2928383069500ce14e8527006606d204cc22f013203a2063c10302450316062800b018d3d4e21880f69ddb0c041798eec893305a4190813303190f8e18d85bd0cd50f7e1ef849907c504a626785b51db90496235868f0d850236092800d0251022e046800901153d4602483568d07113c20584868d03001c34186809e9f11fc25f4f4d89e619e47a5ced30e893d263a486af8f1a1aba7a3c53b0432164a799c3351e653d1604c826d01d113ee31b84fb0afd3d0e14783109e830a1c1724f3d83223cf40744f3f8092049a79ec01b02953cee3c78760830b05b40c247838206053a37cc7730df11dbe199835d087e0d6a343c78f0edd11f6343878288031004203847d097d3ce636687629e6f151c02583589e6b06440a4801b01d11b363c886cc9e6711dc1cc83728e73041418846d18206011c15881268d171a2c368409d82e6027235fc7390d7d3a762a6854f1d393cc615685450c0a188a797c1b900453ca62058f289e5b134c2648b789e3f3c7c35f4f2b8baa09da34ac6bf0d2a1d142794f29881209da793c1a503f53c9608481489e47040c0a44f2181ce09da78fc7a30e893c760738f1b845e09da78ccf0d09e53c5e0d2856f03f51a6e3c3869a8edb1e1c3b64f158f221c1a789c56f03f13c463a287358f461cd2787c6b50e8d1b7e3cb86de9e1b3b643a347398f461e4a39bc74f0e711a3e34787369e171bc43c686b69e131c1c3c887629e0f166c2e547798ef217e2782c6f10f1a1e62781c22f04e93c06349879c8f43027c2d38efa8ef31e843d187748d231a443bc4eef86323bba77fced30f253bf60d381a906213bee11782569dcb19647724ef98d221a9c07b46b58f2e1ad277bc1b704a51bbe3cb86ee9deb0cdc19c84be9de711142354edb9db617f2778c5b7048d3bbe2698eed8b6e19aa775c2871dd308bc1884ee782ce134c0bd4443888612fa772c4d30cd13b8e2a1835a8ea71e3c369467f8cfe1d4c27e46e98ef61ba2770c2690eea1b963d186e49dbf040c0114edd8bf219ac76dc7771db31e5c3ca4ed78f461afa76ac7ab0d8f1d3c3634ed38f461e8235dc09f04ad1a4e34986ba9da3059c053817d01ee13de35a87970d4913d627b849509e9) (q (ReplayFast.packedGroup 6 0x42762ef8678a1370a1c15b5099895e0fea84bc53f06b51c0638083da9e0b0c5c7828668a12b15a40fa50938e121c3a848ced30cf1423e129908d8a820742845c31d09a6169c3355089836e0ad2843c36f0a39421630782b6a10701a401150818bbe1de283fc0d31ba941f62198128a0f71c9c27647798ef219e283cc72307c141de19486771daa063a83ac11502f53c1678282a6a0e70c1412a50718baa2e640648f1aa0df16f451e506d8c6219da835c27f0df51cde39b87aa8e031c043ce50698f36419e39283e0a0cb094c831c2330b9141560239054a0c314442e4505f82561894173505d83c209ca0e6c53b0399416e0e681cb09fe00240fb4f538156034c0c78f5320b31a9c362471187421c4276fc0671dbd415e0828292a09f413c188469d80d21a7282ac10702410d3622b834c876301a41d8505380120742828c3110c0b1814149504f8b4608e2825c5472095413623b83930f1141262a39048a0970e8c824c04b06b540a624983e507ce11c6238846d097d3b8e0248ee2882f08648144415882a105a823c17f1f2d14c614f8531036941161bd83628aaf155c01380f10d2d410e1e385a4a08315842c9503f8ade07da81ecf5d1e1215f281dc3ad1fdd40e639984a2a06f00dc1bc81b51e723e7a81ac28705cd40ce2528488a06313fc0e7502f8a76073a816c03d204140ae01e8084a053158c29d902783f207dc0e88eeb039d407e2a381d0a0031eb433a4fb3875a022a6e2c547039d0b1601e81ca83bb0b140ee478d89ce12121ffc03d01050fe61fc84a907fd1e1e3c383c5094a107234ec2710b0715a479343b184e21e3206acdd701aa018c7d98e310b060ec410d8ff10d3a03b46e2469d81aa160c10d80631fe2158c0fb825d1f660ea41d883751c62400402b8e411b8a023c1ea80310d39160e7188fb306ea035403190011c660e9c2c18e34a02f13c47f9c71b0e8d160e02b8e2d0b063fcc7e343f187e20d727ecc1031e7d3e162f98e389da315b40fb44bd846e14720cec4b3097a107a07ec5090b91025604a823881ab375c7138fb3202e3ecc1ba90011c623de438a86d91c6a015c80f80d51c0e3f6471540d59ef21c3c0ce8057065a01847eb8f8501aa370c0c3808f1f2a052c6f580fd1da140067d990011c5d40960328082a0470f4c7aa502180c2020a02cc0591fb1407e7d98221202f0ec47195001873e38ca7e5c17f01193f1e2a883630a4a3f1a34ec69d01ad160e71a8e2d0b06370a7dfc5230afd3bb60188eec869b14bc1a647678d421d9a7dac4eb03293ece2498e329f4b0a240864f9180c6021a3c7c78f1c551e1e1e283f68b0700c477685511f2116062c184f90b011c4603287868d3f0f2404e469d8d3a1a7c78a871120023d7206ac05701aa3de27c2c0ed1b850356388869f01aa023c6e14f3d9e6a149401a87631e2a0d3279ac5250af93bc62b383729ddf3f2c7cd4eed87aa3d523c8c7911ef13b4601686808f4712b425a841e8f2f3b6438147918e2a1b640ed478f9c6a081c713478d8ad207da3bdc4a50ef51e262b783728f0f15841b9477b8952107a3b9c4c909e11d7e0338fb48ebb154c7d941298cb204a23adc3191da11d662a990168eaf0c6c7d2474f80963e123a6c0671e691d0e0338f3c8e830c6c778455b858e156a39fc32d1f7d0f8e32c83e28e7b131c776417b82ce05ea0c4c1690311063e0b4818e8cdb196433641b1833606c20dac19b036905f60b3817c82ef059c0bb417982ce05e21a7c32b069d06360b4818c831705a40c541df833a077a1b2c32d06c9076e0ce81da83b306740ec46758cb619d233dc65b0cf519de32d86768ce7196c33947038cb23bba334c6590cd10d9e19683668cd7196433546798cb619e2364c7030d911af638186bc8d531c0c35447278e9e1d32380c74f0e4d1ac63a786b08d131c0434446a18e021a8233ec7430cf91a163a186848e271d0c38947258ef61c9238cc77b0e311b6e3bd86da8d4f1dec35347178f1a1c5a378c78d0de11c6e3cb871a86071e5c18141018f2e0402391c7970e451c763d1871c8deb1e8c37a46fd8ee61bf2142c77305091cbe3b987888ddb1e1c376444b8f22112a355c78f0d55001e3c780068a6b1d7c29a44fd8eba13f2396c75b09f91c863ac84fc8e3f1d5c27e44a38e82128a38ec73d09451c6e39f84a288971cb422546fd8e5e112a1e1c72107851bb638e83c28d571c6c1e1467d8e3e0f0a181c6fd06050a16376828482031aac08040078cfa001a342c685000d1a263448006a03b14442e54fe180ae3f827d8c06f1f613f5e0308ff09f3701747eb452d83463e6a017c52d005d3dc619c8f709ef301747bc4033841a00ca7a8c3331ea13cce0378f329e8f158c7a34f4580d23d12086c1710219183632e860c8473069c11c41f7834a07da0fac1a503e9074e0d181d283a3068c0e841cd834607320e7c1a3039d07ce0d281f286af0ccc1ab435d86660d722d2c65f0b490dce19a8372852706a414944538672114a0e5c1a3039506560b781949dcb0c74772435586660d527a6c56b1e993c5e0388f169e6f0ccc79b5015860a0b920eec553033a40540ee4fed8952108a7ddc39f066a11d47dd4f3b8b361722369c5510da63cec7cf43598a7e0d6236cc7010db13f661038fec8e1b129c24246d3833a0cb4369870d03ba3f641b2501b8076) (ReplayFast.packedGroup 6 0x47b62d38666a3d709f437d51e9864a063a7eec0e51fb9479e0b882891dd14796269831d23b205ea8f1c76f077147862c586210ca946fe07091bea3bf047c87651dd9bb6430472251db8442018c113518981a60c948c451d99e023b928ebc6e10d7145d61259174a3ab01b40fb51d389ae12fa8e8c11d023e008a2d2c5a50a39473e22b8f3ca39b0c14155825288a7114c25f51cb81ba008a8e4c591205d447e248911ea38f07547a0511b856e0ad488d8310a38b183c33484cb18c5470e114831086170c1418584bca3830c1415a51bf81b6008a8decc15026a2a3a8dbc60f236d46ee265866aa3730a2c30651b78cce19a42db84cb16cd11f623e834ca36b0ad415b8047039d46ce42d885f0a3946c646c88dd0a392d762db8b5ca35f183c3348ee50996289a8d6c3cb0b4946ae1448022a3533ba477e828b0a390b2e13182cb0311450618d84d3228246028d3c4d50309469604f8184a347078c0708278879309d48d18276878f0f1c1e48238897b3bf425e83109ba33a1c6cf80f11ba1468e03481f8a3430a2c188519f899e22c28cec0d3031d0ae68bd82b8a3370c4477e82330a394666582913b1395465e3b08f5b1fc1465603181f2a327070c12d5191961a2b1c8c7c4cb0b6e19aa8c6d0b716ba16dc33584cb1889410e1199042a31710fc1fc4105808e04128c4c4e3031d461e35a913aa03310fc80c5185817a095a76dc5b508663b6c85bc5b5216d460e0df8226a303134c871517f8e06134c78090e2a2e745cc335517d8a3a45dc0f782e4a2f70c1412c46118c221c228bcc2b3035609128bbc63b0c7e14728bac17f056545ce2658c66a2e306dc113516f819210a48b6c4e7084543f605590fca23f0da42454f53864a3d4a840c32721011dae32d876aa22b154c88f4ff780ae3fda81bc533206d3f1e1bc8fc686b7150c1ad509d864e4272885c4db1de534e629191149a5734ac69c504580a6411283bc31720ed41d6271910aa00b0c5483a46fd80ce4012225c3310df905ae198844a820305ac080428583420a12376c32f0dd90f0e19783c28cfb0cbc33e46ab865e1aaa8b5c3192211459e2729166a0db0c8c8365147863a451a894c5652251428e26590a2869b00d41a6516980c23e52826c06f20991cfe02d873ea2bb13ac8ae42fb8a820bea6e2c04b1b891e2603887888a5b012c2964ee3830a3b8c870510989a244228b3c3290ced421618e84d30d6a3b640bd90851dc945962658117063a05ea8b1c1e105c541b6270906c86b70d5426a835aa2c31334871515f89ca3b5c769818d059219da89dc4d1227545760738194a2b70a24841515989b61dca8abc1451f690496092818c89433b4c33c867509420b3437d5059831e416407c515589c604d40c6515389be196c279876b0e8a175476b8f1b0192063a8a8c4f1229f3d2c33b514d860a06dc12a508384ea09dc0499082a29741cc15a5149836e41cc844514789a605f28a2c43301ed450e0be91418d7a1e7c335513f80d23e1a89cd1390845425e0249096a27b1a540c7513b815205f289ccf8d00d6107289bc61f0a3944d6159811d1efd0bee021825103a50b661e284bf07ce108a16bc2d905f60b5a2f2c5950bc91e0e0308782a2673c548954d45887e174a1f4c3e90b9134be1738f169a5734ac6a283791a5d44c602f841e8f2301743c84f7b80323dea3c8c55d0f2144be2e480bb0b9544b608c811711fd0fc629f804507e13f167e28fbea25714947ae51298b3617b2893cf190cd53c36786866a9a9f010c6a74d5b8baa109a23ec47d200d34e669c8d5a9a9f150412881ce9a7334e46a751258076048a891c039010d4486272818ea23f1484104857ca23b134c18e866aa07f01c481f455786fe155a86fc6fb0e8934ae1be83831a5541de08c90de9a730ddc69c4d4b89ca41da69acd4b06f634d2880c0472201445e29f91169e733ce488a436580a60d9288dc17102da011c09151198b363dca88bc3e906a944562a7857e8a1f070c129417382e205cc287511382da05bc0cc511187b20e1c7ae50e989be43a2887c56303ed443623a82e6a21704d40c55109815a05f2883c65f0b4212fa882c4c920e9440e09e81430045440615890d6a1ff08d413b50fd80ee03ea87dc4c921c543e626490e321ef3c3c27850f58992438c879cf0f09e543c678f84f4a1df13d407b86a98d521d421adc5431dc60d6c876c0b9030943ae25a84af091143a60c782499e3e13c2122c24905ea0912873ced31dae0ca485d818f0baa43960648426a027139c80984269f5718940958faaa1c70c64053817ca1c30f141fe4db79d6236dc1bd8ebca1bf132c30c866d1eca436a86ec471083d436e222845ca1b314f42e585110c45435e2a281d2a1ab139c1b8842687c7131478c83e2a1a7432c10f50d183c20ba2867c1e1219b405413a50cb8a76074a864c6e504c5431e2b681f4a18b08ac3ab50c3889e0432860c06903e542fe7a6878905c942a68548798a17b177c85dc32909ca19e285cc3cd013942160879084820b04140934fc98a163f2285bc4cf0cd542d60368f229e57032479546eb8d8e1baa859c3e12163127427650af8456091a856c4cf07c542ae0f18022a1531ccc22e446b825611aa853c1ed05c54296342872ca1470c5c30c8668a1431cdc23550798ef217e424e90790eed427e0db82890565))) (q (q (ReplayFast.packedGroup 6 0x46668cc92398c9e42228ccc1b720030c1477b817f0c9e0aea728d21f1b1b01840a4486f857e06dc10f8221032e48bc0db85910b0e16343278085211245248e080130032005c1458ef72472030215fc2bf050e0b941718d8d0c7e21c4437828702de47ec92a4d8d857e0a1c17182e506c2363431f4dd99a0633c41028c8a8c7f0a1c8fc863f0c8218ec32482b71f2a06647bd816d23f5363614382e302de065c0a291fb050e0b943128649056a46640d19254857f0d849348dd9057e499c15f8d8d24a50b4604c8f8d04ad0afe6ec82d11ca2065c07182be85a30b446eccad9172e2c1603b82ed1b210b460cb82d11ca20afe6c6865913962c6c5828b1f02ce0c742ef82bf1b22376c03c80ef15f610fc73042bf9bb20afc6c5807901de2bec21f8e48857f0afc8004dd99bb20b1c6ef864d1bc90b460cb819105a2394657880771b22362c1038d9b0ca63662168c2d103ae362c7228e0904220b24726864b1ca10b4618f80c9107220dc4e58b1b163e497c18e85df01ba49ec0878ee70d663b4c372867504d60b1c1688e0aa4f70aec15b81c3235549a693d927500c249a456c8b9714ee0bb493bc1331c1549a6929926724d249da93fc36924fb139c20e527ba4ea0184915527983ae49de1768e44a4eb3fe47f8808303860acc939c30504a548be0db803b007248ba92ac28724a949c62b6806903ed49be02f808324db002c074526ba4ce2e5a934c1d724cd04e6271832920da04e49015267983a2a3c6109265864a48fa929cad916362bc45278b1f063e48fa8ccc8e9119e1fc419384e124a52c1618e817523323c04582526385560c42930c43901f1363603b8d8ca0030c7c163825f2001497e4e5831d235e2c3492ec79d0d26459292dc2e70ada07dc0348fb4a4b307cc860925780da3ed292ad1f922ed494e33b90850f4949360e1811f056536360eb82ed1b193a3605b8e8ca48b01840a750938072094a735c0e704e5143e312867a86c3143c47288e106c239ac849830f2439424e8898eea9cd72ae45e2832524891b36033809886c31b3458e8c1f05da0d8272fc1c304aa44bc12943618d9a143c55c8c1f0642493463f8ed51e262c7463d822f11c6237c72f9253079239a42a5856d0ac6175c7358e650c6218a42bb857521260d82929cc1f0baa494685d87ab0d8e48a276ac22f04e63c0c06485d51daa4482927c1c52295493660f8321178a491663f8e9da47e31ea6cfc06100be0652287c16f0d9a2394470850f243a2c7403b816f050e47ec47288e1178a31fc8fc917718f60b9c17285df028207dc2b48d131d3a367a908c2871b22340c74e82e305ce018c7684e9d850e05bc0a0813b1d39143e3668b1d11ca238460f807705da48441178d911a06479c287827704e615a491ac06303f1143e11780e1237e3fc42875211a422364274ecff923e51b3647288e10d9a2ae463f832918f648fc5e2822f1dee06dc91a8e9d249948d60db822f04aa444c1108f030b1a161c2cd9245235319748d44e9d845e3bdc01c81b700c60664746c17f016246ac15946cd91ca23840b7923d0d9939fe6e58d9901d6377a73bce8d1d1217bc74546cd832e06dc47288e10d9a087c11385630b1a193c84491c10576452c14582891dee0104922851d21061714793801301811b360cb88e511c248d460f8c7f064631ec0cb8a39036e08ec14a8bc50bbe06c42c8864f1872470415d914b08723bdc08785a70bf21de404f8777092a1ad40bc41b183fa088478b80630b06491c73f8e951c723a7481b85271cee06c401f86cd010a1d8c1ba857ea47b0a1c84491f90c3e48f2926c2270c9e422415d828b051201049229082a46b08bc77b8039249a164410d9235010949361178ef7036e09540b7822103ca4934841915b23ce47e48fd865d0a3949362cd91372497031c8ae5249844e0884923c0631f0d49160db858d0b0e193c28e859b2295160e0318582a4873ffc15d524180760aea91fc5df233a3b5676a90baa47b47ec28e917703d20b92908d211232a391291dc4e1213948e62e2851ca46f3ebc810523581c209ca097c0b704a504460958ef2820304bc0888100a4671904918c14505cd48be77b922d860a0aca915c05f1f69488684a9220a453139424c43d7899e0f5c335522780da404a912c7a3090d488e8638f1703e601b424552219e2e4304210521d850e47e4775865d2439487e1448103056548469088c1ea2eb05b48ba8310a43b0a1c775865f22f91b8e05381670dc609040d582b304fa1bec90dcc650d664582371c6e30d2645846325137a3e244dc15d517ba2f60aca90cc621037e0aea8d6c3c507fa4064824449f846e46b2165ced701a60b2c24f818e88d718942355217837a0aca90ac1bd0575484e0d582b4a4232c740eb8bc4a41f2b640698a4ea41b299455b917f1371482e60e917f1419482611a8310a40f0da4210515b860a456a902d16724073b540c6505fa2ce417c0c65201a092129c25a83fca3ff06a48d54b05963642dc5824f2ba1763cac89051fd813e450a84cc4a52131469626091a4a3f7197c1198310a3f3071431082b4859705a476b86e505961bea8cec4e5233912862508264810f017c04351f7966245fc4f851f58b6e08ac12151a7817a469a8f9c3110566070c7bf51f1838a188415d4ef99df21b128f7cb31230227c28e5c0e32395) (ReplayFast.packedGroup 6 0x90491d8a0d22ae28ba012c5b70dba1dd40124241864e1b94250422d80ce0522083c319056a0adc0d5810f2435001e46f8007021a041c14382b5056e06ac087822d16f248ac18c9230845b0c740cc8ee70d661ae476986e1045a029c1158240845b2ddc5bd83270bbe48ec33a91f716dd041e46f8007020e08ac1168c1f063e097c32d8c7e84bf029c18c81670dc6043c0bb86b30d721bec370827d24260902116c22b014e0c640b3865923021acc35c86e104821d040d58c1d056a0c7c8f54107821a237c5bc8f2d16ee06645bd9259000e041c15d82b50512048c004803b043e089c2b18f26820f04345a8831d000e06f4083827d05120aac92a85df16a20c7c18e865910b6216442e885f02ce1acc35e8ed30df61e7c91d8675045a19ac314862f0b5e472c3848b670e1e045c6e980d104be0d9c6f68f171be1041e2ef831f021a0adc84287a52476427433a8b6f09b2189409180c7003600540838195017e122424784910832102c0428dd0a4b32d4492c9279158d49568fe8b66a46308ac90dd25502ed47de312923091bf043446f51ef89d206527e8c2ed00ee057246fcbc523ee2f0a365c3270bbe09a22d9c43901f5001e8f7860f021a001c51c89df14763f4451b831b04560c9c2db86670f261e6c37286e10d2209a4012c74101da17e2003d1ef24ea08ac9408c7f18f60c9c2ef800704d21b9490d4007a50231fc8f78c7b064e196c0cc92750456032406880cd1f6a238c46f80a70632059c30782950dc6319493d810f018e13348b081fd004a1acc35c86b70df61b8439982470482436c2d981b518e21b2c8ab80070506307a940d28124e94a0e24a8678a503183c8ec527b963a319403b8fb5099a045c8b0812b0d6e1abc399815d21b60bb46389157183d49d6307810d16f23b943ce869324d345945b342cb9dae0b2c8ce8c20a4bf1a4c3d5520da4ae48e4906925f1476499451b525f8456029c8c086b30d723b5c370919d0e8231f292dc7930b6e199a74ecc7f1d3a2ae292bcb7b14ca49945bb522fa26a46740ea922ea3b347648c05255a3ae09028f7c60f021a47ba905d20b16a148f61068e4ca41b483455c51ef978a27c48ec91eea4730c941938abaa45f1bac131522b96f2029c51c51db8162476c01152058e461a9c1f080f7077e4392092c4e30249480e1178254a0f310cc19385df20f147f6266811702f547ce02f806304e546e618282ad04a9084e03b8212a35340849158082a333045c86d51758386424a7e6cff900763f3289bc5690bd944d62728329050e0b948a18625025648127e8ca370bbe27c2746c0a902f1397e18e913a9bc3175485d463f863a3b9a1b0c44d0c72187c8dc42bf888a04920c9c32909ca480c85d410d8c7e06940c9822f06c204340db8ef703c609540cc8e8d017a141428985c8821b0d840c9863f034a06646f0816d057e064c1b081990c7e3c4c1178fd102da04340fc83c9003217a472f4fd1838a47c40bf82529cbf46a47b9410d834a08bc28685eb0ada397c78d8fdd051204748f382b7096e12c4328810d090a0532158c2b10ca90d860c9863f226a065c1b091fd0fe208bc77b81b704aa07940d280e71e36166c89b8fd122b944d60c9863f1bc205bc0d2822f226a09dc8ba82bfa43a3bac15f8838a2eb15a40fc806d22b944d607381929cbf142427f8e5e960b0de46d7463fa26a18fc0db82212332066231fc193226a08bc139863f23e645d458f8b05184145d68ba80771b220bb45478ed586523b528f9c05f24e918fe14382e50c7e450a8baca4f15e20c8476a5143850e0b8a89ac1931cd708bc7355001894e06126c0c31d09a6450a15fc077191506c68e58fb483270d8415f8193036e06c46c0828703ce4224159860f033205b4926817f0302047477b825b061a3dfc2d3864910e2205c77a88c305ce034c26c84cb0256062c35f86649b0306dc6c08227247206dc6c08227200206626c0c1b7034a018c9178f270a1a06647468ef7060a44d20d8c361032647f415f8197036247f40cb81a502de1fc491e41b1836e06c4113856323e63c9a0d8ca3b043606c2437c5c91f0506c60db823b13e20a540d885df146d064e15f81a5032637840cc816d10de0a1c8fd8d810ac6496c0fb4dbb9aee36ec0788ddc9b03064c15f819902da3784437828723f606946c0887115b2483c8ba831124aa3d144388287249a40fc0fb856924ad36060cc816d1bc221bc14391fb034a360492dc01924ab01b492a82e69b0306646f0886f050e49340b6903f03ee14342b48d81241e45d41888f4524af3dfc08e9253830a379625284a9084d36065278b1b24ca2c7a437c1d503ea431c0f990c10ac601b44378ad9172e29dc03b82ed02663602437cde510de034c5828a8ea41f322c8eecd03042234326f2caf1241e37548ee82c91bc9064e15f81930ac607dc8f9c06924ad35ce6bb8d7301da365a0c9c2bf24b20a1c92d82bf1bc20d8492c903f00da06440c9813b03ee14342b48287032e05bc8f9925303860ad403b925ea4cf0f1421352539efe0c44908c4bb084d47ce143816f052a366c64592111b2a47cc1888f7f038601246c38d93206f083481b4de180c649d2437cd7723ba08446f042bf857e06dc110919910de06628fec1b7063a47f484482b30c1e043c7728f011dcd47f6269831d060a453477b85a723f9)) (q (ReplayFast.packedGroup 6 0x1cc079809f030a129426a82630b9e127c28e42c1879214242e58e8a836b05b414a90870e0e172c6878d111b9e399c74d8e93062202941148243041a149c0da86cf0df20bc416082c30dfd216e60e8c7d1bc22ada33dc007032e043442f885b14ca2d445bb8b7b026648a436086c71db21eac85d906d0baa2dbc1b0867b0fda2b1c6dd82ed1b2248dc70547ed8fda0c1414482771fba047c90a47ed82da45e438382b7056a04740df8fdd0a3a079413c467b8c1e19443278b67099619942f78e8884bf18c433d4107800e0434892825f03321fb49158a3910ba1754143816f0e0e0c6447288e12466236c63f8c71056e041c270810f05fa05dc6e6d25f0cf12176003825f050e06640b787070fda28e447288e1224a043442e88db850e188430f917c8e0f197c38347ed8fda17540cc825f050e4494003810d2466236c15b82b5008e373451b85b724ea4a148fb91c31b393736053917f210a041c63e8c6f0f4a0bf46e3c4e10cf1236e086860f0c4219449178f070b6e3a2a3f6d125033205bc12f8287000e04343f682b7056a068c023885d0fe243fa42ec2b7056a011c053885d061a32ac7cb82768fdb097c1438199224a001c30786210c3e192432891d905ce0b943f8819103de342c18582768f0709b4171425fa24a1e0c51c8199021a48ac60f88e511c205bc0038c7f0cb60c8c3f68e4f04be08a48d08dc702de039c8ae85e90bd6236c6e6851c9b8f307c6e38b1c9c9f239447080070c42187c46cc5e90bd614723f6cc1f000e31fc191865b14721fb412f82291e411fb6472816f000e183c310861f01ce09dc13c927b060a0c3492c4783821a001c9058199224a468c72788d90fda1fc451b85b7251205bc073915d0bd217ac46d8dcd1e0e14746e78de305160d8407582b70f0636726e6d219037e163408191c1044e491485c803b2205236e90b91a10a3a3f4c90c48d98baa04349058007014e46048ec914122fe1acc29485ab11ba235c46d88d918fa3b4c19191b720da19d40fe8c6f0c5218bc1b087090ec645742f485eb0af6147490c858d018e01046e64e4f800e043430786210c3e192491791d91e0e16dc3f88e671d360b1c9098e4ea347001c086920b235e4a343f687f1146e16dc94491a301ce457492b8277029e0c1408182b6a513272c1768e672512470a946c007021a482c053918122fe1acc46e88d918fa3b4c8368c6f24ae46de58d8dc7a36e0bb46e351af8636001c30786210c3e46bc8ec879314761fc4769906d145e13a4073827704f208a4186830b0eae15bc9338a1ea51749547cb52138bd23dca6f0ced31bc2196c19081691dae3b4c89082cf01921bec1148276a36f49549095125821a2de48928199021a2ddc00389df050e46dc15b924b856a011c92550ff81ce457487f9269828204ec0115125821a2de40cc810d16ee2d444ef8007236e2dec9459269251a0a2c14485e90bd646cc90c81bf0b1a4494113528da10a0ad43d281bf20da2dbc1b085e90bd646ca934c85b10be49a2945c10d16a2001c4ef8b77236e2b1c6dd82ed1b224a14944c305250f039c8ae81f900da09ca942c2b7056a011c8d4528384f24a0687f81ed004549d60639162a4d7078489a5269a4d21e948368b6f24af039c92b8277037a4702934c6b524d146de18e91b716ce1e7434991fca4b3079425e525781ce457487f9102859f0c8c2729167059e06328d0c65d2341495602080430575485e1828235017e010490b522f98f6476451b41f983f209da909cf97017e004c11a90ff03f309cc2b481f8a3ef01dc4e551f59fe200e400980be9b7701dc5634d739ae636ec07580ef1b91477e26a91dea38b3fe47f88184a377113c25f5179823e485a8b9c2c902bd43262739266a10f027c0bf9178a03316440424ee38d863a7635781609a97470c15a81bf0b95009626a91ad20323b8c15a4007800e065c01248b1a36e47123d4c0ab228919b6307810f21b50b3621184210796421a132c8b11166008a131c16d1dea13544594025821a47dc864923904c60c6c012828704ca2aec63e8c670b6e132c33587930f363b5c370866d23ea183c9094265804a0c6c1159239245e2adc55385b70bbe132c13282cb8f2619aa012c02524d5098e91c8e9c804b08ac91c831b004a2aec63e82cb0b6e1e4c8b94025863619641158263156e16dc2ef8241004a1e4c134866b0dd212543d4909c84c705a4069919d1a961b0436283030dd20b3413150c9821a47dc5e28a77178e2f0c18d85b721920a1c82f8bb30f2646ea864cbc3021a47dc5e285b70636432453b8bc724522e5a917c0d3245d417e272832920bd3cb68568fa31e59417e76b8ed320bd48c61598545056d486e312848ea41b42e401151c7856a0c440d5822904850afe27182be84cb48e432c8ed30dca090433a826524d618948e350c98d823b6433584cb176519b618d80d3045646740c7818918fa125409585b7228619b40ea90c90f2547de92b8b30a3870ad42a091b49e5b02ac2de82449dcf1b0c357815c9cd301dc58e4dd18442089c0318f26878f0f1c18848df9cc239a42f98e6490bb470c0834859a3ae091a250c5411e0d001e00389f1021a1282373c1bf056912864ef8a39146e16dc18d822b1476483419385df094209a437386e91db21ea4371d2830cd512862ef8659063608ac06480251da6) (ReplayFast.packedGroup 6 0x482e31192098c72113424246078ad6181a216c42d01f547de190832918413c1e00a812696ef13fc2a08dd09127123c249429989ce224c8b642439db2199c36f83030532090a5aecf070b3643fa20dc41b18a62de42dc8c7a8837106c2da8b5c8837106c5bb51b7837246da8ebc1bb0441471e129859b238715042e4401d803a005c07442d585d60b52835c31f20d5371618e8dc4a36f02ec129460b8c16113c14951b5851e0b928d9c1e11da93fb62528feca35f0784781445188a218328d2c64d0ca2183280cd019043d468e32e82910621464600d800d01810e2e19e838a9bc33b5c7698de09e0b186426581191e0946362ea8672a2f30bac152425f89c2097a8afc317216d44d608d8f01214544960d181a5044144862088fb4a23706e405d825aa21300e406050ff89fe17b2379c1370de53e8e14682e69e1708847d1822482ef3c2c0bb45618ac21472866d0af23ae4422855c5910449421e0f090870d8e1eac8b390bb0c4a1754866508786521394356818d019204ac7e8cfd120b9407e8518c669fa30c148b14e9d9d3a1ada7d1c03d21ad1e9e0f0901521a2064482e46f3864618c43d3906c8d631ac43794f978dfe1e7c3334e5185de06b47284f3985b609ca795c0431e4314ec0e84e8b9dae3b4c82f83051bc109ae08c8a2684cf09ac17e82669ceb14ec12d4e698b4e0fe2728cd91058a38aa727c5390c45378e269900482370c54266811b02f51e8618e84d30d6a3b643d04de186523caa6e2ce5f1e0242da3d0d1470f4219aa6ddc22f250d3146025901e91c3003400a80829163010c02082b29127109c1b4844090bb1674213485b887e35ca3f6c0c703691ea615b8047056902fe00f8011017d1d06272832903191b76194915e8d5b0ca4890467b836a00f415944a19f5e3d6220dc5bd18a10f2621f84e906d2039c2e942ad846a02cc34f41f189ce4892083c13702662aba019c53d0b95009608f81c90575001e0838033004a065c55c88e511c2001c0b682870e0e236c63f82b7226a047c08e817f03da008c7ee810d846a42e2079c1a7034a09d2012c007020e05b401982870e0e065c08680f3056e0ad408f811d02fe068c15683c903e2106c25085b7063605b46888025238e3e8c8c6441b800e04345328b7b226a3f740f6826f241907c6086800707920a1c15a81a30e0e07c42db841b004608d48d0911b22fa16962a08d10883707b4853806704f10f261438505102e23a493591b485873f7494142ad83460a1c003810d11ba31f455b913503da07847fc8023163640bc907920883e3001c086885f14ca2dec7ee9281226903ce14386210c3e19242e582e705ca06940f781e111b646cc8d88011107216dc81080771b3900ce08381970066307c55c80f303e2001c47288e118fe48a436387ab217641b42ea82c318e107c660f8ab902662c7473482ed1b22382c8168e5081e700cc08381971c9e001c60f8ab918f604345bc88e511c2188430f86490ca2193c63f92290d8a1b1c35387ab20da31c427380f30a3a0dbc2b8848b090a07c4227814881e705b40038707093e0abc15685a701e50b0618d85b70e823e8c3334263841e36420dac2b32462073a019c007020e065c086867b006606d42ea82630b6e0b040d4830505160a241e4841b023e05fc2d280190a0a205c4498f251e0e04cc70b45a59fba09cc85c90aa8837175413185b7000e0aec90c81ab08363b5c46c881711d248a4449441b86361b743c98245234a19aa1e4c10d020e065c003867b006606d42ea826305820a241848305035216dc18d816d0792043c08f818102fe16943cd86910bf210a4356841b1dea3f72356c27303f2018c6b945a5800e04343359191099630345538c6705da01dc0998de10d5a05721e4c5b70baa0c6c15d8dc50792061426084d51dba173c2198e991bf239d422b8c44879306ac2ea809f24aa353c12281cf0dbe14143bb8fdd0bf209cc0fc8de300c603bc6ce42c182da0adc15a818102fe12841604263983a31f49288ab6836b041c019867b0636001c0cb810d036a06a4182830905160a2413b8275019201a4792885b0b6e21741e48263023e06040bf85a5099619ac3cd86a70f52037c7ee826506660cdc28285130b960ff22d2c8c30fd9098e2db800704ee032418d810d057648640d581bd04c61e6c45842638d4e1b843d48245013e061425284a909aa098c2e785a49163463433584d509960614461908290bb13fc284856d0ac6172c74d8e931d2e399c70b85f30592308454781590652139482c485b860a09dc13a80691e4a09f40d4831b0cb2237460e8c7d156e216c1948169245204cc3c986c1215a0c0c62884d523be456c0c28dbf055608f470341b5820e00cc33d831b000e065c0b6810d0e0e0adc15a811f030205fc0da82c10bef15042e542c18b6e0ad418d8d11238e1b843cd91ad231906d615b810f000e307463e8ab710b648a409986ad0d8e1eac836916718de18941b08fd1163606d416042c386c21fb2160c707056a06fc8d841b58b0e079432a82790ae20894248806b010900ce083867b0636001c32c8197021a188430f86490ca2193c45887930f361e7c35386e10d22216c2db81b5055e0ab407985d51e0e17dc2fc8e671d3637e471b8439006608342938f3881e70c2418281a9000e043413b827501921ea4160822703ca)))) (q (q (ReplayFast.packedGroup 6 0x68c68384798cbe197419a8e7285c3223410c83e925fa152c97782e107d2197c25d830f096212ac0d184790a9e341c68b8d11066a15043034479911a086468642e185c217d468642e183fa11e468c8d3b1a5a153c6a1815919aa120c170447989f200ac1e98f5d1e2a1d8c2c08d0c884b109430885be87d301541f48c8a88e711e417043e9911a0864686888d03fa197c32e8551070215b419985471ee6120423985811986197c68883e91a11330e2f98d128adb340c02981fd1f8e3f146a0815b02b2330c3688cd485c319742b682e10c8d3f160fe83810aa2014c7e252ff86f20d32446c055111a08927bec3751e9a4bb2451c3751ef922362c381a30a76158497e865f0cba4bbc28e8d0709620c2425b92ff06f6192c1728d170b2222ac44686311146194c24252ff8ca634da97ec0551915158632f865d066a1582240c38100a6120297dc15b19914446013852122214bde0ac8cdc99c701443ac4cd9881232820eec051066a197c32e81a325de147428f92f725f20774323847519b107760ee8ce299b301440ee8cd8a5f3056466d52f78cba4bdc6b6864708ea358297bc65d070e350c69b84750c8d4bd61c083871a593f0e7e192e49efb4124976475f86f241246484553993635341bd8d3680ab01543af85531a160dd47dd90491ef94bc66818cbf02ae334a7becd0706f234122a9cf7d0ebe015425884b70aa6123c978837509254bc61ba904925e13df67be8054a5e74bcc1be83831a594bce6a383791a614bc66a683791a6d3efe8248d2c9efb0dd401e8f588ebf0874686455380ca01541ba902a80ab08746868553042e07f402a40598922121202ac753061233c4681805919a63efc1728d17058e3df47cd80551a0e32bc685839f08ee1d7a7dfcd0b1eb63eec7bc8d068aa7085c10e81fd0ec2343467885531f7e34542bf85251a0a3d8c68552ef8cbe19740d183330a8e1472976cd511a760dec64e52eb8a4a148c6a052e9885e16d489352e7a5ce26a42de898aa5cf16e42db898ca5cb14941bc8f9ea5c7154c2bf436780b611941b352e18abe164a23ec2a108f93ce61828f38a5bf045c74e91fca5bb177c3b552db8876034c96b52d9863616dc89352d789be131c89e52d5822e18fc891cf0f22b13b8e099849905d63b8a7a5c3ad224530a626f84f31e96459a4bfcc2912fe10ac4c54c29886e10c461452d3841638da8a7c4dd229d25e621a843b12f14b4687981789fab130c26d8fd521b5456e099832125190ae60db82b89cd31d1c35a8ed9228e447404f8e688de709fc379428b851623648ad52cf8bf21a443a552cd8992130c48352cba1764b267a584f48f5b196c11587ad213942a685186192151493e034910ea0a70c9c22941f583ea07cc27f90529d1b130c2638b1089a313447465105862a4412086c0df021911461488450893f17a424f46d380ba1b4a8a9c32922a5420e0799082a1bb139c86e50e789ca439a893c4c7224d42fe03790bea34705c48d145398a72493a963c6410909424626e909109e10dce23b8372a58b0c6c33452c3898e13243fc417d863205f272ec4dd09be29526cbcd9704023922723cd931c8e081472e52c18962107a93dc0d324f54afe26e84df124d4af678090aca50b01b47ca46bb8d6a42148a383050d7547a606991e8a4d7139c24344ad895a49aa1b9c06f06e53c7e78f84f29ce715bc28e4e6da0be1e4a6cacd951ce60e041c38e6c9cfb39cc10883871cb939ce739837b1cf90d5e94283569b2b366c6c983791b294aee27f8372a0f741ec3d5514fa29e13ca848d0910e894ae684a81f702823ed295bcf1722ae1e227f4cfe9084d4ad600d800d01854ace19a841ca54f01a4953441d896212ec20e52b1898e132450c52af82de3dda956c149090d4aae90792aa9d6b4ab475a837b1d814ab61c083871d554aae6838c8b1a1a3a9468252a9898e130c4644ea580a63f1a711cdb51c46056475252a7a1823b4481a52a5865243a2936c1591c253cde93689148a873cdc1aa8f510a860aea951c1811dea4742942c04b25094546073819888a713748a8428985120c241458452a54347fc15b82b50346474294fc4d507e94a760fd8484a53702a44d7529989be1a540c5424989be09240c552979162030294ac4c7099213145115293898e13144c6400b801600240745291898e13242618a2a9d8f3aec76383811b694a3e29f83549e3f3c7c0c6528d89be09240c65289807a021a942c04500920ae2726d2851c8a39341088d8aa50b4a146cd82071b214a1610482051cc94a0e033806922854a0626384c5154546ae77e91ab062149ee19290e8a4eb202c40090ad103d49b685689249893131c26284c3189149ae25a8426a4bf398c6cc815b1be90e3603c84370719489626d8466a19b02b42dc90cca43305bc90c8194a37b428c4c94107820e46f216ecf4505b9007600e92250a39496602f926d0109495e0f0901520b949462a081d2a48b01b4793452d8a5a074c2a083f4a4330b7c188422da45608b2827c01b051a413a097c1b9025d0b7e16f9218a45f00e47c0522b8036005407452259ef6007c0745219821218263048292a42f01b4792425f8646097a90ac0d320b14676193919c84d704541354f97887e022a11ec313047a0a7c14b8f969e0f3fe401d8f069dcf3b9c0c65213808e094a906c14522b9) (q (ReplayFast.packedGroup 6 0xf4431a40359e5240fa001c5611a0a000c1fa835f00aa197c25d865d0962068c2bc80350a76157c28e8011205e16942f6841f0762039c68883d3117e3b5440540359a1a000c2bc835f097612c420f8055076233c401a80550412014c645457986be000c20e456d89764b02029c05f07fd00d6682800307ea09ec02a865f0cba068c32b80350a76014c1e9856d15e9014e01a80030af100d632b8053006a000c1fa827b00aa19842a286630aa216fc6af845716222c0c2da8f3c8b7f408c78485be8cc735746b583d308ae2c0a330c6570a56014c01a800307ea0cb413d80550cbe19740d186611aba0f4c5848833105e2c2c7ae8b070b52147438285f10a961d4c6b4867f1ee6159467c8d6d0c523e6a330c65700060fd402a856107a617d4583465780060fd468886358cbe470a2f2cf73083916fe2a885f51e69169632f85c88adb20cc2b645798ca63562029c0530ac3000c684405380a60f4c1ea805500af32ac6a78d1080a7014c00183f500aa20cc13d8af5008e0d7c32f865d03460d9402b83b686cb12ec25891310105015e29d856c80a7000c1fa8cc700ae33243288003198e0d7c13d80550cbe197418481a319a20adc02981d1002200f4021851d190e0edc65385570abe333a02bc055061215042a29231199a33441e98b031612186457140039a1615841d68365000619346a180571d4a32922b0c365000610a413d80550ac2193402bcd270422081c65280571a01158657f8b0115f6131c26e84ed0e8a1d1c7698ed90cee19cc179866b0bde2bf21b2c0030b4a35843268d6c869701547d941c98aa2411202bc0550af1014e57f8af70c322b82001cd050392014c00185a5085209ec02a8561241e2bf49728b0115fe2bec3b184c709ba3c543b582f325d20d2a029c5a51a1a342c1d68651000615642d2827b00aa4bac2df80531a7e324468c83b1042215fc3b08f5b06c9014e02a80530762015a029cca11a46014c1088fc68b7f342c32892eb075a000c2d2827b0bca18d469185bf19f918d6208805780ae483c7e345e599ea34642dfc05d0eb1015e02a805300b6015a1b2c27b00aa1cfc3c5805300af015c6588c85195a00f41d68fbc8007342c0e486250baa16941af80030ae213fc32892eb06ca16fc13d80550af2483c7cf87611eb61cfc7f08b2116362bf426382490922294458a8b0f032e4b544e645bf8bde34421b2c5a504f6015432f85c906ca15e601e83ad1f210d961e8920f1f3e1d8c78a834b99160d2c68241c98b4a3432001cd0b000601540d1865d0cbe14740088f7b0b4a0d7c95583ad0111000e2d28541000634442f78d0c800716942a285410a3e156413d80550006359c69e8d6f0af21d8c3b08f151eb64bfc39f8fe1199a337465a810300ce1bf41ff846306ca327a001c5a51a161894214835f04f6015425884b70006123c2488c3f187a2bf46178c370cde132c27687471db2428c5ec81c91f7a483a001c5950a8a141428f8d0b0ab218942d28429065a09ec02a86570346000c6418d6b0bfe179433786711a3e16fc02386350e1e1c240cf81a111d6235c330866321be13b231ac62506121cfc7f08cdb1966019c0818f95029e46fc0fb82e48bcb17fc4778b230e121e1431a82ed1a3d000e2ca8559065a15e43b08f5b0d0e1cfc7f080030cfe17fc6708cb700ce1b443138c3f0bca2c8c1d6825d194607dc1048cfe8da330d41b283ad1945000e2ac85790ec23d6c001878a8b4b16941d58d0a8d3708147ed45a58b4a1a6c02a853b25c201cc13d830d1e8e09d46ec8b0115fa177c569469b80aa14ec9708d128b4b01542d283af251212c41af80550a764b8490845a58ca6326a2b6c5850a3909ee2d2856d04f60dd482486530aa50fd602a84bb09560fdc6a783f48b4b16942b6827b1145184697a8c9506f232422d2c27b0ada0dd42d2875f1929169613d8375070e0e047df43e9a5e60fa22b6c3750ac30154045447d896248421f4cd3b06ee3572057c2e11a1900163be877f0cfe1a6c00280ae84f709ec1ba90491a0909ee13d838706ea322c02a8fb683bf1b640ef434d80aa022213dc05505c209ec64e83751f6d0b860d1853b0ac109ee1c2833b1aba3584039837500aa0c341848d1f09023df40378f3308ee35b4778856f217e102c6b48cf904f632cc10282c704c22b420e0cf13221a1e2202ac30d06120154446821903820dd42b6856f0f124bbc1a683e9193a0e146ae82e11ac10fa61ba87890ade0c3418483870706326c1708c96869b0dd43c4856f061a0c246488d3b071234c469b82e19e520dcc23a8d2e83830fa468381a3111a11e40df81c10a8a15042b7847d05c24bf410c81fd1a1a340c68a8d111a1218441a68f330b4918462f784091a25120697c8d1e869b16043b18f15069a44440ac8cb91f9632a223ec47d05c24bf41f4888d1a5a34c468c856f02b233547998d3688fb0b841f4888d0346151c23c8d4720963532170d2fd111a0fa40d182e10a8a11e468d815919ae056c3688cc485c34bf4446821903fa068c17084810ada15bc23c92ef0a3e07040df847d1a1a17d42be87631e2a13e468c815919a911f60fe8f8f0b4a11cc23e8d1f1a32349466085f5239d11f66828d171a2a11f465f45bf9ad634ec6b68ccb08fb17fc23e45a59f1e4bec68e456d87d2341a27cc02b204512062d283e9111a) (ReplayFast.packedGroup 6 0xbe2b0827b005a0ddc1c28375066a006400880851b6100b62b0830f00f600b4017827b066a3aec1bd854d1b6900be187827b06ea0cd400c8333005e3fbc2a38209870e2c12017c30f04f6008400c80110666007c461833d04ca0fe42d3925d223900b60fe833309ea1d1c35a8ed907b218fc8a38ee5223a00b404f852f0b4e0fe4104870b0d1600bc7188de310f206dc42a91810f7d1586187827b06ea0cd419985611d5e3aa42908da90702194c758456184f60dd419a83330ac215ac75683890a42369a2b5c335066615843298eaa8ac309ec1be837f06ea0ccc2b085211b59158613d865306fe0ccc6d5854d86ea148203dc27b06ea00640088089061e09ec03d8335066615346da8da91b5e0de42a3454d866a15341bb83831b62155e3298db28a9b0cd41998dab1b4e0df43298dac80f70c3c13d83350666155c03d874709ea0e141bf83891d56194c756407b84f60ccc35a8ed90a9a451c88e809f0b4e0fe403d88328aaf09ec03d88388a9b09ec19a8333069a0f6475483811d5e151e3298db6861f0c3c2a388c285c70b8c31f454ba57a45aa2a3c429061e13d43a386b50f82460442b8ed9223a169c2a345218032004404244798e8e13d2181c19f03420c0a187c429061e0fd627a83a58e8e1ad48b24365864a4b6a13dc27b07e90c3e89a839c85c30a1c84242d584fe0b5213dc30f09ea0d94170827b06661d1c35a8ed9228e447404f85a723150d961b283a50e8e0f6635a8ed9228e0f6488e43a5861e13d2170c30f09ea0d943a382e111590d96187852104f610fc1d2847909ea1d1c35a836488f3134c23c87c91cbe02a435c86b50e4a1d1c85883dc874b008400c8011003e0e9413245478d6a134c80286bb10f5148618784f9866639ba23cc31d09a64ba485b85b5093a1c021ebc7c1227622b2187c27b063a134c1eb830f06d6124446788c3088a47f408b84738d6e1ccc22d436b87ae134c1b5834d08e50dae1eb84d306d611ce3a3849108e50dae21483330d6a3b641b5430f8852134c199830f08f2230c27c87470d6a3b648a3911d013e169c1fc88ac89f313c4240c4dd119911e613d83d709a644d4170874709220e74239c34f09e10fd61ce913511850f5e21483d386660cd41d983b5003200442c88082874b144c28685050a2e1f1c6e291b0873b1f1c003887e86d7451c88e809f0b4e0fe41b2d16511590d3e26e84db11a90d3618e834b8d6a3b641eb9146861f0f541e98d8085c73c0488e42e18d6a3b6431f84571dc909ee13d889f05c20c7426988a509e21d1c35a913b0f7909ee13d82e1914a1374455427b84f6134c19988a51cd213c213dc8a508520c7427a87470d6a47f4450420988ae0d3a0eece9108ca384a027c3890a4a00ac7ae8699009d02be2cd859f04ed023e08c8115139101f657281171389013e02780ef071201f2043c08f01d63fda02bcdff02b63a7a02ac31b0b6e131c33540539d06083473040278b3643fc2e44003804e000c68440518c7a1212001c003009600d62a3876e804f014c645802700064bbc01a856f1a0d00d60138035015e341a01ac0271a0e000c9778547066609ec32f84bb061e12c425581a30c0e159c6618d0319e201443ae8d16804f0d7c214865f00060ccc32e85470bca322c02b803500064bbc2a5805504f634446a78cab004e021c8ee8696810f157c6898dd90aad015e01a805501e2015a01ac0351916014e2148053000601540258364806b0774039842900064bbc10480af006a0eec04340358abe00d2104c1dd00e610a400192ef0ae6021c1b583ba83bb000c97781dd0ad2021c1c983a50a9609ec10485f50a4247742be87611eb6341c7bc8cf08413000c04383a51a1907760018087072600d2043d049000500d6214841c80070e741708d0d073a021c170800300e600d413d85f51a0a13e478a8763241e1602043cd11010e00d402a8d4f1a0a0f5465540879a0a0e741708d0d000600ac039839d05c200d421481dd077a0fd47aa8f150ec618d4292808704f608249718cfa8413021c1ce800304f6068c23c85451ade34e474d847325ee34820eec03508520fd413d805515ea021e1ce82e10006068c6868d110412150423c8cf08007000c02a8087192a00f40418035085212ec2589130810f322c029c055007a409201ac0031a1200d40ee80871aa2014c64e408780aa14ec1708c95075e4b840438d5483bb0e7401a8d0905c20b8c68f820519f215bc0ee42e3806a34241708d6105c209ec02a83090732120458084771e9a2be485f8d6d0c622bba0eecd611e66120201ac34d1a1200d400181dd192a0d2c6a641dd80a6336201ac39d069a342401a85210ac210241cc857304f601541848d230422153479981c105c6337c67e8aef059207722b0c34d1a1210246b2454d8ade15ac67e8ce31ae10d3668480350a4215cc13d80550b2a15341a6839d1a0a322c681920f065615840ac8cd31a160e6423b8b01105a3d3457c87090c4e345a2b0c54d0bde1654290827b00aa1d8c3b8857d222a08446798fe7207d0e760018d06869b000c0298087075a3532043c03d0baa015425d84b1010e109a029c03d00ca0e741a640358006341c1708d0d081201541868053006a0154678820919160e747db40539a0a014c292827b1a2615342bf405384f601543b18f151a22353c65580312256))) (q (q (ReplayFast.packedGroup 6 0x4a7c2d392cf09e9076621d84dd03b64b2c199833709aa0fdc04f929f0b4e1c2c0ec88010eee1b7c3bc82fd05e6091a0edc4f50e8a3b4c85d860683b30cdc199929f0b4e17e2063c5d5018e144c28685ed00f61c3c3e787b5065200ac26087ab0d8e1c9c27a91550d4212443e14153818e194c015857d02a506ce194909082a7054c289850d0bda01ec12e80c7066a193413781b31cb63b3c75e8ea70aba01747bc82c703be1c520d9c25d066a0ccc0d981db1d523afc7508e570a4a0b1c10392e31eda0762137c50d0a2617b401586710a0a172403d870f0baa0cd4010801900220cdc28b827104de107c2b684b309b213b41ec82550622409c0db92570525076e724825d0f22081c730415380560dec1e9807b018e193432884f900f60cd473c8333066a01ec695869706ea006400883e906f23b3c7538ecd0bfe022428985050b9201ec765850d0bda1c3c12e80c7066a008400c833703fa076c72d827103c21dec86e830f02a6119471241db8ab2008400c805d03b60b1c36a86d70e5e1c4c31b836708c6052c71243d38ca6031a1bdc435085622da03dc40d018e0f4c1bd83750882195c01584290baa0cd419b84f50e8a3b4c20b84dd21ce19e4191860702de448477a8493028a226c016807a86f70f4c20685210882195c1bd452187a6144c286840d0bda175421f802b0852144c28284f50e8a1d1c7698ed90b9214840b681971dea0f640c18efa8a43105c33f84dd0cf21fdc3f387f905e642da240c5b50bf10f4e20680c70baa0cd4199865307a60f5e1ba852106410f4e015865307a611043a9837a87a7000c21483ad087e483c11383d30cfe1f5a1e9c5130a0a17243ae43218c224bb2063c75f07a600a40638321087e1f92190c0c707a600a4016843f1151031e3af83d3085200ac2ea85e5018e0c8424084f30e8a1d1c76986b507ae0bcc33c88cc89031204015467f805a17942148417117613743b584f305e61f2c8c3874686431d7c01585e507a610a42ea87f70fce1ff426e876b05e64ba43fc41b586324332063c50d0a2617b41e9840d0ebe00ac2f284290baa141401080190022172426b841709ba13cc3a287471da61ad476c86730c4a0c8436c816f22423bd4063814f06121d643d381b50da2428c33f46d9805610a436c4417882e23e23afc3d3085200ac01485d50a261434282816d0bda10343a985c90ebe3bd40c1819709ea3bec1ec476f918a16d4456475f80560f4c20685d50052144c3a985050b9210a43aec671032e1d641ec855709e50f663a287471da63b6493a90bb07b223e23acc003061a09523a9c429087e195c45388a911560c3400184dd25b2214405e82528e7f234c8c488748e4b231443587c106ca2322385c3370666135405e83f687a71754289850d0bda00ac387802907a622ac350880906521c2a387c335066e13ac073841e8e171dac26388a8817f144c2828333017e172c1fc46d98bca13743b584f305e60ca43a387b50fa6461c405457d8afa1b62178c2f10f911c0643485b510e915f6217857c8cc7132433146f9898e456a2a3c547111e04d440246d9916e10c43e446d18ff2046c44346cf8fba00b443a46a18d421f2421b88a68d4310ec21a87bc8d3725fc21789788d2f0cd419986971b6e0de434cc3811b511a5e19a83331d52082475e468b826a4a32343c7cb21f6218a33fc879109a45ac3ef46078c0e1f4a338c4c7098a22ea337c1191dc5198e27786619e1e441232bc16d09aa3bd231ac13725bd181e016881e8bcb132426287e68b4b0c9490a439d824e0612015c02b11ca0c5c1ce42658b4e0ff2015c7c711ba179442f85130a0a008400c8011003e172c472802b0b6e099406180ab1b9d00ae01587f109aa23742f2885f0a0a144c19b83330b9623941fe85b700561fc42d2817f1bf117963e3839d052a00ac3f8816d11ba141401080110a2e23a44728197102e4994438822f1bc21e4c85b88b3017a094c00181d1062246cc149402f866a008400c8339092200bc95645a5918604641ce45819e1e13d22bec43b0f7d15e6064818a8ad70c9c84845618e8e156e76c90a28aaf137426f88228aa710c4279454d822e4b4207ac0c901e914c610e81d089831ed485d87ce882f00b43fe43d9917e42b4432437b915200b43f242f19036034c43941dd83ba22dc2de886083bb16d42db88548247077473d40d78f6200b43e540578d42035a015c02d11c900a60088375003202141ba850d0a0a0cd41998d991d6a164c19983351b323ad4325864f07b207f40108019002200a4015837b1d8a3b0c2ff80571cb208647218531053e1b3c37c8781200e3804178812302b20af42a684c080af0cd434d82c702b61b5470086f900ae0a54178405780420044093402986660cd46cc8eb50c96193c1ec8d350aa6008400c80111d563ae475b80291c82105c72a855b02b6118c2328dff1c3a053c7a0812680530ccc19a8d991d6a193c75b83d90042006400880290a620a7c36786f905e2056402b82bd1c3a048c2a6c1970291151e0998137102513066cc83350666387c1bd8e1c87b3366419a83331d460dec74f4321866a0ce43c6430f915e23442da88d284f7137c1908f1e80f71f842528021003205243fe83230322130419a83371ab64242017c33506724b1a016c27b066a1584016838506ee0e0c017854d0aad) (ReplayFast.packedGroup 6 0x37c073840f054601243088aff16022bec524832925ad103e5758aed148e12cc5734049802201242498edf091d0706685864d069e01c42b98003061a12c425584b703c6089c0e0827707fb3ffc7f781850332064444941c18022197432f81a503ca14741a785730006089c0f081e30612342c32882b500e212ac2ea869d0382169c2b68429010a3ffc2208039054606142e383fd18022d145028bf908ca259a1fec3fd167e2d1c59c8b41099607721fec31b07fa131c26043fd940245044b141c1869e15cc00182271a161944801854880e315bc3c4807106120dcc0e0847505ce3c5c1b9915d0ae6000c25582271ffe021401c818503310f6676882e703e50f5e081900886f72b848518af686b316dc68842078006080e103820319d5081e001820d040e3392101c20d040633ca1a7cd0d0ca6342a19cc0031a0633a414f8d148547000c1518ceb19de0a8465d42a39ece0a7c1518cc0866f000c6748cab047e344219acc4114362f6c89a8c328667158c10d9234861f193c15a42f180060c3412983590eb1076601f8f5882f301b41734153822e05e206bc01104ae09540498f2e811f0dbc809407d811e01f203dc0110a824462016c00d1f5900ae30191b48053066c299803721490086143905e803f1894885401d887613d200cc64121a100460088019032e035a00cc01101ae006400887b50f9200a4015870b08521f3c19487cb098e454c96e87ba803300ac00887bf098a15f43da80290032007c00e80e922a61f3a00ec02b00221efc262857d0f9200a403d8f1b0f760c9496e87ce8023054c016802900f6004478d819909aa02f4385840f061d00460a9802d00f6144c2868505066a008400c8011066e145c00e84271bca10842738429087e052c04281d910360bc446888a7026a01e46ba41d980560764411887706ca23e20ecc02b03b2200c4368265865243c48aa420f8e8a13d20ecc02b0aae00a419b833307ae420405e826482a700b40cc802d005615f42ab807b0a26143428283370a2e05b41ec801d053219c427987450e8e3b5c7698ed902a60ff410783390cca183c015802d02da0f640ec80210032052c28985050b92143428b801d0052452c8a483ff069e07dc8a1434f8a1a006428b8333003e3c9c3238e9b06f63934723865308ae39fc7ef8e04867300ac2be802d0aae19c427987451da60ce4295834e87fb0c5c851876f0cd5083e015820f11050f66014807b0a26143428280210032004428b822f1e0617243ac82550622409c8d7914d052500b60148197005a01ec78e83d8805b1fdc01688ec87b300ac21d92c3082e030c36743d78056155c21d83d70fa6208c26480c287af00ac19280d3031e3b5c3a2843b09e648fc26487fc869f1c04439433991e622fc2da88f884df01dc07c420f90ce222c0edc4dd2139073e21d80c3864e4b7205fc4dd0aa5021e35484ee805300a405f84290056021c01687d90fee4b6426e87fc810f035c03d8335066e1fe443184c909f21d6c26c90e4805f0c648fe4029817e083c0178657005610fc1eb84e7092600a2017c02b255202fc214807b0a26143428283370a2e076c0cb802f07fa007414c834f09ea09bc2e887450e8e3b4c76c852b0cd60c6c424402f8056076c0cb825d017e11041ba8011003e030c28985050b964aa4214820f066a008400c83330672073c8e4802f044a0ee40f08491029213d43a383d91db2151c93a8dc11b0a38840439298805f004428281d3039e076c0b6842900f6146c00c801f042e155c13c827509e6103c18287450e8e4a8c01782b71dae3b6430792751ebe181a19cc02b03b602fc22085130a0a172c21483350042006419c867f0ab21644110822703c20eb40a4926b0a8e385a33fc019002207f40418e6725a63672303c8f911a6179619491548ba322fc41188651ea621da2e6c4c72589157671a8d9b04163992138c78f04e207fc91e4559904e20f472e92d9108114ae193909d10360bc48744521864e1eb227cc4c9005a43cc34343e99e32015205fc0bf07d1130678684f48967131c95243e98a2614141f485cd09663a1427c84c11d0513e603d8e868983004400f80c30bde22dc43087c901563722259c5130a0a17341f4865303b63b22232c4dd21f10ff63df87cf0f721f243dd84dd0b7242021f4c57d0055083e03d8335041e10721ebc429087e214445483d71155083e28985050b960fa4107843f03b6358a1f4c429041e00a442888a9115600ac1ebc4dd25b2229a107c6530a2614142e5846507d212ac19a833706660ff468883d707a20ccc68283351a1a341c295800300f600642a88ce91a2600dc2f7903d03fa083c7a58c8a88cb144c28285d100060cd419981db1aa633b469e86530ca2359c6908d6f053e40da215c68d0cd50fa603d92b287a70df41c48da686f7211441a863110550dae6cb8e3086cf132c222811921510c3e8898ef5061a000c12942719c8a080c732426f90ea22ec4318f53103d077e26e867283bb0c8c3b541db83ba23b443185b911750766392880e82a7207c39f87ca818f1724901407b82a6143428985ed00f61c3c063881b11e61754965802a82a707640a9807b017f144c2828337066602fc2e5929e83b301ec06381530e161fdc01588ed06d61a82063c0c702a6143428985ed00f61c3c2ea8337066600ac21d81d9082e)) (q (ReplayFast.packedGroup 6 0x2bf2338c4dd2101104e25a84130909195e18a913a8aaf0da42ab45e78b72419a2bdc5ad01a63be228cc5df0325145608a857a8a0f01e41c743598ee2179a19cc4df09310c3e26e867884070c6c97441a983520cdc28a85070b960c3c10191250ce20d6441f430f8a2a141c2e585191c9e0c3c19c86571a210c3e19c884a835306a40d1830f066e080c892883f0ce2145428385cb06b30d6441d4203834a068c1018d0c8ce306940d18670866f069c0d48336880310047f446cf834a003c00b81a32032449216ac63105a91a8613f8f048d2f164432a468780f2059233fcf5905d1195e44285b711011576117827702da0c44146828f00f602c405b8022851706e410f4251815602a44f240dfa5ce24f44a285b5128d01c68898071045e3bf477480df04a20a2a1dec4c71479098e1318d831c36056c6f4426384c635ec0ac8dfc84c7055c0aa8da284a3098c06f8251057608bc8d0853d00e20ef42ae91e7085602dc8a8455d84a20aec29e8efd23ce166c89785c908fa02f40cc43bd84ee1074139428b84aa0714021828a81bf01c47758ee9045e3bdc12981c3077a145c06f81f8810f021c07c43f1800e25f21dec22f04a601c477d854123423bf426c8f1b00d23c0a131c22f00e2098c8e68337a2260c42131c0710082479c3ca42118aba084410682628423361c08fc2111c5501c6184830d0cbe000c02482b5056601c43ac82530a7a05fc1f886510c9e172434383ef077901c6184800305660ad432f830d0cba047c038827704e618841a7411f8612000c15a860f0566197c32780330c420cdc343867f023e047434b81a50cad1a5e1868697097a09ca34bc65f0cba0c341a784bd04ed1a1e001865f0cba088489281e505e119fe087867f1f9a483a33fcacb23ca2702338c2210caf09c441243bd9f9a0ef2009c01300120302323c4e706d235122bdce9d0c7d156621b84f4819f065c548816d112e30744b984df0c8e2e6461283290af613d43a28ed71da637843569155031a459c85d830d0192305c09586250baa033c2739013180e08d41b884d5078a303c25f8559089e2f448ef80228af710c42bd8c068ba71aa407c457b8652137c2148437180a15ec0c791550192305c27383690ba515ee26f8ed70e8a15ec2784647864a034c2bd90e88c3b12447d44611867a3aca303c4db0a65180e227813d0911174600d80150a3916b626f91e88afb029c42c90fa8af7130c60745599846117626e84c30d1a428a1eec36924d50d06807845c80f708bc1398efb00f6094a19fc22f0162037c85c40cf89ba13144b9843109e61d1c39187451da63b5c1e8865b113222542bd8a9102d20ca40c686ad2176459c06580cf0ab204ac09680c90baa18942aa8b5320260a640558369077e301438e83dd07c20d0419f86010b5a42922bdc4dd098a10c427987470d6a15ec0cb8a0e8af702a40a98c0e872b0e5432a45598d5a467483890ba857f04d415f424d849a0c422abc7a31f51154e1be843d0e521e2a2a4c509050e142c27f840e8a8f4b5c17991268a67130c278453186a202e41fb452b888a136c23445238612000c15986228023004476f428b80220a2a28ec0112541146e008919a8a2f00448ff4513802246aa286c01123a1141600892688587004416144f98022236a26cc01111b10b3600882cc836300440d844c18022476a25ec0111fb912ce00891ca88fb00448df4475802212f2185c01106151196008921c88570044841441d80224462207c01122f90ff6008917687b30044881437b80223dfa1a7c0111ee50bc6008851c804700440114005800a1872163c54f0a4615ea103c03d0a610126685864d06f60d3c024857300060884103808b19160e246844207800601241a7857306f60bc41108207011632241c0840b19ed081e685800300920d3c2b9837b05e2088418482e501160b1c1038c8d0702102c68d42c7800601241a785730442022c1bd8ca50702102c6ab4207800615cc1108207058e19441ec42f186f60d3c0248d0b0c9a19441868273000615cc1108309056a0b9410383d907fa33cc6728cff053e2ba4573843505e10ff668182c71a2d0f660018309056a0ce456f437b80920d3c2b9800304420d3c024820715f60d3c024820716022bfc68580030612131c26e84f10e8e3b6432882b506f50c8626384dd085501c6020904680930d3c2b9800307fa089c1ec812b0642483c57f804901922bec263824903222922024c34f0ae6000c1fe822700920f648ea85691a1601c423e43d9869e15cc00183fd044e012468580710cbe12ec258830907b201a420743fd80c60c84024834f1a160ff47ff92f087fb197c89b8071011607f41fe8417832249621fec00319d2344c6838caf0a4e465c7cf43219a161934190806300920d3c038865f097612c425584b707fa103e89b8426864301241a78d0b00e215cc001920f044e3dac19080030612194415a864d096212dc178840f05450bc65678ae915d62bb45738327098e4b720e0c4cb215101260e08d0b069e01c4024808b0baa342c00183090ca20ad41a78573241e105c5708aeb15da2b9c7b5832109ba131c27882f10ed61d1c5748ac31db21cf220bc6510671103e79f84930206123a024c34f0ae612dc25584b11a1601c43268651061a09dc03483fd241e03240e0800306120ad40d2841d0852) (ReplayFast.packedGroup 6 0x2c4c03b8e508d4730540a6810705d6382a251c2cb09ba128c39d84c70ee61a8c16584dd0ebe131c3c5915b182d1e2e16584dd0ebe3a2c3a2877d8a66317a351c4dd16e210ec27987451dae48a47458b4e89470b2c3b98ab316e631d421d86a30946306436e820e8947137474584a28d470b2c559843b0d462acc0a6927718311a8e16590871d162c5c73086a300ee43f46c88f9718991dce26e8639098e1cec19487730ebe2ef406990e88ee72cbc9328b708e77298c3af8ab08c732acc5df926518e9128e3a2853318c111ce3128331a06a4a147a042cb8596268426e899a85970b2c4cd432f82120cc2165c32f0596065c48f445982123da479c833180da053a197c32f1282267c4d0899d0662254c22c807112c10cbe4cf832f12110cc648481db1da60cc2197c99d065e015222cc909226a2642198c7450ee50b2e4ce89a10596254c85e87ab0e4e139419842cf8652196c0b48ed71da60b3c37d4331933614cc4c842cb93360cc44b0899f062e0e4c4d084e5098e26749748987059625042db8320859708bc8c28de10b4e0b2a198c99b1342267c4ce8071128201543c98ed91dae0cc4914896e8727061c0cc43318d821e948b387410c4a04ac81a432f863a1e7434991fd13210bfe17f8331065e11ca198c8f7065f0e4c17f84c906620cbc32d816709ba405a1cbc63d0c72008a1cac7a908f90cb61b483c5087e49f2195c4e903460652180d0eb22d902ce05980b9002d0bfe180845909460e5c3be878b098e137432d8331065e1cec80b82ff08a6189426382f709e21d1c76c86690c1e1d2c38c832b065a065c3d9838d100e12441ca478b8cb61e2c0cb88108f17131c39d477d88b2128c1cb8197103a196c3be873a872f128c1cb845887270e4c4714397832e2054460839709ca05a432d88e306620cbc265903906560cc4265845a8f031054247477d8986231a1c9c7c5000e21f41c988c08947116425188f68e770cc4197816909be405a251c7cd11ce131c32c8331065e065c4788821094605a426f8ff28d93113c09e811d1f49128e00e88e688b31fbc22c87af0fde1fec26e865b06020cac198832d065e405c27882ff0e8a1d2c84884531da61c642ea8625071a1f8c25187db213a1fd2251c7eb02d21f44274832b065a1e0407384ad090a34a41d1842088b3130c3f4439389961162180c30107261fa21cacd49072a34ca1c9c301072604d40cb880c87270c041c987e909460cb419884db08d21a3c3a484f1098e1df2251c32d0662136c234873b0d921d04465439391820c061808393102a065c3f743978f8a0464003887c8727128c270846306560cb4261878b072634cc6948493073e0e5c647439389461e2c26184e108c60cb41c984931a921e3c1cb8c988727128c3c584c309c20cb41c9839789e20cac198832d0e8a1d1c39a873108d2055422d4393872635241d38c9287270e4c1cb8c988f1f019495d848c8f17130c270865b06620cbc80b477d832e2072251c8f711ce136c2658331065a11642518607111218943a2873508d204ac09b90351139128e198832d244a3c4430342d783ae0b5a180c331065e05a427181350efa1cec34786c90f16063418084a30986239a22cc32b0662428c30c84588f1b01e46da447388e6232a269c287246511ce269832b0662045c23991648f17139419491550d861a3c3be478186d21faa3bfc5b522391df6198832d026a11a23bbc07705de059222fc45f092e11823bac17f2426049a3b7c00713491c3e6338c7f147644d45fd46e38e1e26ca1f2c3e520163cfa367c5491e1e195a267c4cf017d167618e91268af7428c0e0879d09361c9c2994275a2c643440f083050c4a463413a455d89ba137c5564549898a02fa1f8c3f117ad08062a48da5040238fa2a4c1ff040a3622105ce290416394a286c0471e4114163ba87771da63b6437144f9887643d226cc59b10b9130629e859d0045003e007855c897b003c2a440d7801e035a008c00f002112ce007850c88fb003c2824465801e13e2207c00f09b10b3600782cc8363003c0d843fd801e13021ecc00f09790cde00784b285e3003c23e41a9801e11920d3c00f081d069600783fc8347003c1ec4023801e0bc200bc023001f068c0fe81a5001e005c19b80831bb1068e36781a30352069c12a85a70af620fc3be809f1b02065c3ea457b8ffe20fc0d381a303521df404f82550b4e15ec6c087d48af706a40d388430efa027c05e88370f6e20c43b78431017e15ec3a28de110511df60d381a304a606a2365c22b0d951de626f875e8ee316dc76e476f898e467a3afc43b25b11d76095921a8eb7078c07282788ea746142d391268e7f089401e82208e7b0b6c18847298346008c11a837b206207da392c28d218518ee31d828f05cd1c560068009029d1c3e4de90a3136d14c68919104895f096c62883f880a7014c7184413895e104a291c65d0a450936001824c899b13542984153899a054a104c38304111bce17586f2860f0ec4183470b819235ca380c03b2041180e27486028ba300342e843d780820f5a36cc0cf141d081e29d82068daf1714821423f800633a211ec23f0479130605b84c08483196c12042c382e2413a079c0f305850b3627382cc86af4a3c1ab43078ad24ae2144c30705111b5629b8b768a7314dc29c430b861a0c2a368c4370876))))) (q (q (q (ReplayFast.packedGroup 6 0x11c0c2911f0f7d00560dd81b90f5e192c3268397044a47ec305860905be00541ee80848f5f1eb411287af09223d642209259010a0dc43eb47af8caa208c311844d0f5e3ea47ac47ad8ca6193c2c3882323f61eb2411c60b090a12241b88f2483d73c5c6e89249044e142c27f85090ad207ac31185c91f42195481d825a90433c5c329864b0ac64914245481f8442087c329864b0b22161c2209259103e02141b88fea903f02dc7d78259060116b62ae84f30e8a3b5c2d68aad01862aa240ec43b08622c1a390c1190e4213ba1d2c3a50a65206e1d9803f0775205e3f583d8902b051c09f87b090270d3c80a4811922226b44cc83f5135610d44c1480fa2ca2662406caa114e2073c552480b945242744f64809937e16b44fb48079482076c4fa48058b1a475a401cdf508ae39c2400d20104b51ffe0218f808ffb2f745f584cf13f91fe63fc89988ff72ab454587b7158112be05d911b095d1fe64888969226a26b23fbc965132a243489a89a88feb240c4bd895b226a26023f8c999132a030c4a847ef866e1ec23f5c17123751fa63e6848921c211343e4428f851e46923d8c7b1016a005a3f3d12d120e04544af47e58466095a3eac7d5234d1f8e31186548fc315fc3e047df84ae096c023837a8fbb019c79147db89be44f23eccad5149a2c441b28b0e8faf1e8c24747d589aa02f41e283f68ecb0dc42bf42c78eca0b1a3e9cbe118ae1edc62347d1808e06123e7c91d214624623e6c4a7206515ee4cc8969023226b44cc857b12d11f2e26e86608f93171c2e280228f631ec400b47c78a6626522e9c4c70986265a1fdc22f04a507168d380bd02da0714155824d23f60e5c245848f092248021fbc3f7212e0fea1adc5d309e90d5e1ad8356856f192415b42af82da188415791fb0b911f1600192628d3336dc10486991d5109662f6802704b11f0e19b844f082a49aa3e0c4a7089e0e723dfc4a902da110414c877b0ace3f243da85ec8f7b3cfc01d83b88f7716142c580228f730dbc31e848a8f6f04642bd46a989ea1aa407d47b5852647ea3d9c1430322068c3d8c37b0d3d016625b805900911ebe22691a5091104be117812e8f5b1834011425984660962306c44d0c191e56256926a8f2342e400b457f816215fa3c5c4c30f151e3e273926b1f56121219ec33d07191e2e2628c4a8efb01942454773898a248c217907b03b51db61b483b88ecf0dec188475584a6096c29b90628d430bac35047538c4a1e9a0a7c14f0361002600a8009024d1cb62ea84ac8e433d243bb432f865e09ca38fc6d7004515fe05b801681b303642ed87670afd058608c8160848f02ac2dc82468e1301e46cc46db80ee0bbc0b142ff8a520bfa267ce5f1e1e133a2e0c5032039141628285f885ff0bfc2e044f989f21a0235fc5ad0d7e428a34ac4df0d2a16b2351c65d1e850bfe3b6868480530bfc014442585fe1092344c2ff0d111a1617f871e8d030bfc39645ef85fe1c2227ec2ff09f916ce17f872089f30bfc342447985fe1a02224c23108f910b603c92608253177c2da8433025217e417a82f31dc1085603c842c842701e42d9420f8636463a00ec055003a1e72080c2ff0bfe1854390872d0e5e1a1431b844902010076393801c83af075c638820f032e0b2c517800717de44d462e41d783ae13e410782cb032e084c03885ef042601c4117816f042a28d44ff84dd062e039c8ae912708b2169c3ac8310842b1e8423c421384262dc44ee843b07ea2d920ebc4f9041e0b2c0eb81970429198618b92e8842b08542f7c43b17e228c489a8c5e842b131c10a8a3517ea198427a421589ba13cc3a386b50bde030c10a45ef97e24414518421593de44145c442138d46137451a917f18ed075e0eb843b18ee13740cb8a3104261d1c3be42138d6a459462f41d7832e131c3a9875509ea1d143a3874b1da61ad476c90850db6451c31f8ee5223a0a1c04f810f0c1e169c15c917b0356084c0eb8bc115ae2e5403b81dd05da17bc10a41d783b62c640eb8c1a84272ef460b8b1503af0bb40eb82128eab131c3aa86a322fe137463b475596ea2cbc0618b708ea7131c4f78a35064e4b7451844f98596083c63c8c750ea62efc0cb8c75087631e426e84f91466132427987470d6a44140388bf28ea710ec19392dd0992065c519473b85fe0c6c3a287471da63b6485d9167258a19ac2ff85550a5216ac3aa46a38ebe43e451844f9946631d427c8b728a8f1e843a344a3817a3bea107c4a3041e31ca251c20f2226066416584a318f22ad426f84c718ee10ec3af84f316ea1d143a5822f1dae1a9c24c8c1b0a8e2c6403b80f901f6032404f8f1b1df6094c03d8639851e09322a3c22f0876137c82e807101922fd42a383170b6a1d4c62744a3841e0b2c63c8ab517820d9463b420f8596128c1078c71000e2abc5f78c6f24ca2eec1178de10f26428c62e420f894606641658639045e083c3518de10e8a1e2a351c22f09ba2ac43c5843b0e8e3b64351831700e22a0a351d0b70ea62a72107c22f156631d46f0843b041d18e631c84c70e761e2c3a28ed70d461dcc3c5c4c709ba13cc299843b18bd1dce26e87450e8e3b5c82f8ed9233a0c141438bbd171210ec18b8753216e2ea239dca75039e2ac2351d19d24522e52251c2cb0946001c5578bef18de49945dd873b210e1a8a39dcbef16de) (q (ReplayFast.packedGroup 6 0x8c0dc8233090f094c7e08262818301246b991130332004c27491571e4e087c0db81b90b5a030404b91d281fb002407e43fd8a221ed21f2cf171f0e122a07ec19909ae03f40c883cf00be021401c81b90f72094c6e8830524650f3e0c8816f0092089c0dc87c281fb13a48ab819502860d5c04280390372096c6e886d501f90d5e274819522ae45c4113822503763c5c0fd87ae83e73c5c860909503e6431c91342b18e120abe5708b0115fe117457b41f58402363a029c3690922139c029409d8466005c1e7809c838b003412b80b789b21722029c557090e10843d1863d220e17b2008ca55148a030c528400989ce00241b0816d00a602f426a91a723be0f1408e91cd23f247ec1cb802306de0164188823106f60044328846f038a0ad2008c7b90022018473f4053801201c40cb80b70922194432984410d360d5c2e882af02fe15fc158909b06e2022c910869903ea3934569805314910abe004849106ae1a6c2208049032e0d84038816d055e022c6b981f5239a47e4188851b1e8a0dbc726869915fe2bf4524836515a507d684d83e4816f00240fa809f016e05fc8f8835d05620ff4214844106d2143432583b900e61aa2286c17f223e3f5c92f43fd82fe02dc8f8835d030602c40cb84e706c201c40b683fd0c92192c15b83970a3a0c241e58371097e107c1d9847f00be1a6c13143fd8826155c02483fc88273e34033837109150ff627382cd08261fac3b2841e856306dc84f82bb0c9e0ff20fac19700120d840b682af03ea110428691cd23f247ec2e483970f760ac412d450d86d247c40c284a71f520f74320864b1f5e40848f141f580120abc0cb84e706c201c40b681f5023a47348fc91fb0b920e5c01187df06de1ee40a38ff5045a107a0fac19700e20614243869b011607d2243c4a706d20f747d4877b0c8208b20fac185032e01c40b68d730fae07d432083e58e9a098a0fac4ab0f9a07d411642af836e3bdc12d922d055e47020facf41250620920f5d22b0016049a006c2570a82094a004c00d09aa02f40cb816d09ce0f1400481f503d608bc77d85eb07371a8c3e441f58c8205b41e284e7234e1354196808f00921f5409f846f0eea1b3420041eb8c823e4c7e48623038e159c2af856900b219542378ffc838f3f242f687c90fc9002600691a7017a00240cb8f23011e071c2f5822f1df61dd48d187c8838f00340cb91a7017a05b40048f23011e3e4c7e4905723f644dc2f683970abe447c7ff87d51c9a08942148e8d03d61a540e3408fa34e02f40b68009078a139c26a832d0dae01243ea83e50fd612fc8708775089a171c3e48099072e023a0e3c7fb00123c8c2738f931f92415c8fd91370bda0e5c2b3855f223e00ac7ff88011c9a08942d38a510ce207aa072c1ed028e3ff2006c00d087610c43e9400d801a07d432081c7223e110407241c7828e071a072c641045e0e6c07281c721a20b9c88f828d01161dd413141c7845e05b4351833f027e005c3ba857f030a094c25581c70e7a103c781439b845e05b4351905d1e363da403d81ed02fe15fc7f8813f04c507d60068c49045e065c0fa84df09e61d1476b8de10932304c5ea87b7184d07d60b6822f095a312419f87fb09ba07d427985d50e8a3c6c7818ed301ca0e6c2208f290922121c93544ad896e182c188448789223ebc0a480111e4a113c1888fa90c4a192433b82a3064629fa1cdc0e509ce08bc0b6839b06223c94305802b06d23c4c20a812f03020214131439b897649fc02441f589ba1dac0ee82f3019e2a349748a92813b005c2bf809c83a329f453d8a6d14f21f2c538405381a63772015c48f0c9a121a006c00d0c82156c256819709ce00ac0f5805303a2194c2868f2b040e3c840c287d7094e11041cd848483a31d3c32081f5207e0964248844101161f5c34c81d1211a2e8c7c98f8884b319542a287ae83eb3ff48168e4c80a719043df85630422014c0458f0711c2018c7d98fa90afe4002015c4e7032e156c0fa8609001a12b462482590056164410c821d08823ff40958147027e4a642bf870a8c1329ec3db8a6c805706e40dd80030c8212b40b6802b09221104304821703ce2094173828d024e098a304c4911ffa3d64112402b89ce190432a87af0c460dc401588250c7500362ad84ad001916b6226860b23f6008a256c43b08622eb20facbb50aba2edc5d38661170d07c61cb860923f5005604280610ef900362ad819702da00540f581f103ea0034726808b007a0ffc810849106d2074402f83dd1f2612b2006c64b001a3c820f8c1f11042465410841f189ce09c4329864f0c96208c8fd860d0f761104045836a83d71f6456787b715b50056273816d03d61d3c0dd80151e2e085c10c81f1092213d422087470d323b645d28b8321462e7a0f8cf1709ce0ee43d78441227e07ec0f841eb89ce207c41081ea8ab7065c2ad843b0862315c5508c470d7e2f822adcc49032e1a5405fcc490b5a20343fd80bf01861d1c543855b1579158e81f86530ac647547fd42598f7e19040b681e703d21f8412c808506d2447c02c882484b302dc0058081007609642208fed03091f863df81e70c8205b411386530b22012422087d7104a0b9c244828d0fc1209609f837b0e791f5e05b800b1ae51efe32090151ffa094c0a3813f0afd1ebe9058654801b003405b800b1f5e) (ReplayFast.packedGroup 6 0xba4173821920e50fae05a80bd06ad0f9e90c84ad09090d762c7835c8797455c0cc83b38afe05fc1a9c13f0e490c1e1bd80d6855f113c1bd84ac845b08b41ee420b9df61ffc12a42059b32398c1028e4a8403200c74741f58cba1f243ac4051894e1294028409783ea08041054011897216b2004c0090022025c0cc81f1055748346dd41f1845e12440f891f3010a3fbc0dc83fa83e312440cc8653044e08940dc81e309d2039c8ae835708ee04f41e6841f0fde110204bc009033207c427480110ca61944326849100120aac2ad835301160abc19b844f08a200ac20c840b207e0dbc72687c90da23e2404b42af89d202ec18383b3055e10a43689011207e3932157c0bb060e032427483cb091e404422691170f9215c49538d9525220abc19a84dd00ee021a1e5c0bb08160dbc1e7804704c50ece05d880104b600ac0e1840b095d0c1e1e284e908321044183848f1c9a129c36883f704c50d4e00880090556156c07180c903e213a432986510c9a12441a98337010a113c2288227044a00ac0dd84190ade1c7a1a9c0bb223606e405b85c5044e0f3c89b80730ade4044214835a855707c41e284e902de004424880490ca606542378477027a050c6f2841f0f620fac1f683e72236096c0458307038639346ca82ae851701a402f822483e30044248869b0012135c22084e902de0124329864d0516038c2ad8781096a113c236927d066e3e4c01383550556022c18381f08557035c05b8233226d0a2e008800909ae124434d844109d205bc0248653032a437423b83cb079a108489b832b1f260d5405b808b03e3393434c828a816f06e41104011801200440cc407d845e423c77d404b8006089a008c04b01ce012c274819522ae08bc0b78071095a3c6c2ea800900224a441b486471f520714324921907ae0a8c2b6842900fa02dc0ee87fd13f20fd45e940b7940e2f946e28c0080fb2f440ee8bfe8097012c004819880970024008929109d201f406481f106d2038c904804500e63fc41ff808304a600fc11987bb076610fc2ab84ff03ee09c405b404586d2011421f83bb0322192c88f404586d205bc2ad926b223e129c25b864b0f860ee4025804481833b943328a250b6a28fa05bc81d018203e4353874b09e613745858b251b8a274204bc9cd161e0fd4590407d801206640f8809711c200242b392230022191c1b484e706ea06540a18ff91fae0ffc1298557245a147c2c5827100fa37c46f686d31bed025e0048199002200242b3836909ce48240b780b70006025c325858b0b0a3ea42d6851b0556497a05bc36909ce482432380b70772193c325858b0b0a1eec7d485ad09b2452a05bc0451f0614fc05b4045808a0d4c2ab41f1802200240f8855b07ca190488f43e58a7201fc2ad859107ca088488981bb036e0f743dc85ac8a73156c2c89171044a089c03481bb07ca190434b863b0c4507c600885910012159c29c807f010207c492382171e4e0f9432a850b09fe142443787b1243e188a0f8c011001214e4040807f0ace16441108003036e06ec889819909d2065409e81f106f6414432a45c79f6a04f414987668acf455c0cc45398b220dae113809786d2191c3a783b8802b12e4256401180220054024800922a208bc7b49113033207ec39e92868023025c00a800901160dac29c84290816139c904855b0d061ee4245802b0f92192c93888011c9a02ec19b80108a730054045853900ee36622adc191033114e600a80970da2022c00481990322388a1b5c0150116025c00484410d3606640c8853906d6488c81f8ffa86d739341b585458c9614ec820848a8a731e3414540978012025c00a808b033207ec0a1813d0f6202ec73f42b19f264b82008ce8d00221a544e18adb07ea1f62145c9c715ea2c042678afe818327345838b23099e2c8204bc01500121104045819922ae488c34d809701820d8429c92e1059903066b98f2b06d60ac204bc00908820054045819909d235cc0fd91130092030407e83110516195492a84830656025c20f428b86c218848dc8027059903f61828231252d03068ab92231c9a0ac200ac009002a4544060407b845e0fec03d869f0372468c00b40c7845e3bec00680af0b9103067b4822f20ba3c6c0388049222606640fd8311095a13a490c813d0526181424285030a221954204821b1e8e156c0634015818203f400a81a380be496404284e9017600fc88d85c50b8e0644145401581fa03040d1864f0c96161c10e83cf017600521e7c25b04a61f24182860c834703f406080090a8a068c0fd428b8f720e5c3f441fba3de06620d1c061203602140dc911b0442094c2e381fb245a066427492b70f5d03f6060800901fa0546145864b0b1a161c0a880230f9208cc36b911b04ae106405a84130346122a0a8c44d033206440a8428b844a01a40cc8191079e0f9432087cc82e305c439c40fd8182002407e864b0b0e151427381c70332499c0ca8603256e0a2c3d9455b9ae6151605d854481fb002407e4545816a0d5e195819881fb0d5c0cc40c1801203f42c680c1043a15149178557a0ca096a2a2c0fd018208742c3858d0c9e00240249113033213a48ab81950286406c04282bb0072135c2d6825b201a12fa2a0c1b723823bda286c4ad097d0306004844101fa16342c380c10c961a6c0cc819109d2180c244844d066e))) (q (q (ReplayFast.packedGroup 6 0x1662ef856a80a7444c047849106d200242e98011032e4afc02c926f00a610a401584f30e8a3b4c04e857b013614347fd4059801200442e98197016e444c047849106d2139c07481f30c82158c7fd8059042212e40a840e9801200442e980b72226139c047849106d248247268dd90c961eec88f8fa9046604ac25c87a30c8e10a40e2802b08320fdc04d40b7922624c449589330bbe06ca047c0090ba6004405b808f0092022c273911301d212e40ce924f24e240fc9538211091e1f9c3fb90550fea412473e85771af9067672686530a8a025a074c08b0ace07cc074408f801200442e980b702da012404584e7032e067425681a31c9a0ec423692a7011e11020d1c64b0ca6104c3dc851f0b25067602484e701d207cc81f86410ac608440a8863b2026123c1738f93083a1e8c18291850881054681f81f302da15348ea85691bc903a62738e4d0562192c32980970a76164c1b78fe8816f24b4498892b126610d4061409d87ee04ac0ef409ba2b625da04cc4411c0500ae49189170186249a008c09d002202640158011013a164414584910136088405b81b722260f9415781970459026e34e832c8057004404e802b0133026c91580e900d207a416880990f92444c31c40e98c823ff480a8f410ab61dd48d3409b8c82064491982e90c760c14146806903d246dc074402b8056004402f809d001249640d180850136065c7f78651007e3c5c2c192cd102215043c387f70852030c3f8894b028f1edc4ab409b80be068c0428653016d00ae0248011028e01a478b88212226089c8b881b9055e00ac25284e9013500ae3a6802a828f004404e821f044a06ec0db865302a2192c0b6819709ce1eb2008c09d0c8e0274008814722ae079c0ce8085033200ec8d3419d83d219041f680bb0372089c32783ce828f004478b809d219215a41f581c68023027400881470c8206720a3c21f044a06e4325881505d101be4d48925217a26b2008c4e7013a0044037803d036e051c1b792670aca3d6424784a7089e0fac1ce81fa828f0274008806f007a051a0b9c4351329051e1e283eb010a071c86a406f89ce0884037864f0c960fac1e7401189ce0894008806f86de157c9334011844a087c0dd864b036e06e427380110ca61224242806f0f62444c09e87ac813b0cdc0b9809d0016051c10c80690132444c00182dd104a447a10cc36909ce42ac02f8f6f1f1a026477b82070922190412c4147866e02740b984410d3601240a380691e8a0264889873d1eee085c0f58262828f02740b98147082e3ff20a3c69b066e027406481730012087c11281b70c960ba495f812b252615ec94c82de813b05cc04e8147010201fc88983cb0432085c1298305061a209432082e6843301fc1e58081052606ec1b482190c8a0b9480a828d0f2108662738219004608cc0e242938eaa08820ced01505d20c1c7ac4147813a05cc0a381e903ce085c10d83af0882140c7c9842105323fbc129825b060a130432082e708ee19520a3c441013a05cc0a381bb007a0864166819d0c8a19fa10cc6432369067604e84e7088217b42cd85a10466095c20f83711fdd051e110864b202a0ba420c8252813b02742c8836a813b11040b98147013a3d1c32586530eaa106410c8027060102760248173028e079c0f48337044e06ec0dc9113104a0fec351831100460a3404e8198828f05cc10f82250372192c172901505d20a3420c81470f2105ce19b8173245606740348f4505a23e3404c8f2722263bdc2858293049906760ce8173066e3dbc02f8f8d1dee0b4436a911305a248ac1fe85c8833b087c0ce822485bf245c3b9891a833b06dc0dd833702e6139c005864b0ca6444c0ce848b090a019c157419da45601ac1e682d082e7067416f8f170b06085c10d924700c6374427f8415010205cc27384211bca0a6480983ad0976100220ac063075f155c04242df833a105419b807f0102444c02983ad075e08840dd81b7055e3ea41ee82df23f60e5a20ac4e70882067419b84150f4612840154415833a0dc42c58084833b067420a882106d712441b54415a156067619b844109ce105478b819d0ef61e8c2109107226d1056273821f044a06ec0db864b22261eb21abc9ab085e263a19bc357066e19049198305051a064488f81b108821a6c0dc8307090d0f362b8824c866f10541ab8191032e13a40b780e30b160cdc7c0844f04a600ac00183cc882b0c341ab8191032e13a40b780e30b160cdc227802b079b135c20a4357832e13a40ca91570286162c1ab84e9032a050c09e837b22ae05bc1e68299004e3f243ac8255036e171a2c5c1b90b162084793822709fe155e01c85568b1706e410f80b7007216342ab409981323e341294585891612147d787c08ae34184149400f9ed207b4007420b845e082a03dc22f1e360fac0ca814300f607e22b6c1ed1ed1153620c81470fa220920efc48b0f2a18942ea81de8a7313242a6451f8a6e39d228dcff907fe0aea286d021246e0a1c92644d9954a456c60544b9832212b2257d1ad238112b6005874d0d9a019c7bb82d11f1a423a236d03f076201a47d043078372424a074c7c9060d026e27380e90132026c286444d98b6195c6004419828e0f2a1f6c81507d90fee182823305ce190c01143f78f1e1cb40c943ed85d20b9c14681e70f610fae05d83ea8433) (ReplayFast.packedGroup 6 0x16e412280fb042a0f8407b85f90bfa149c03a83c101b105260748011098a137427987471db202dc1e6818d0b9e0d2453492e90cc2106433282f314b2183c3b5914f0ba217543128a61219e1d6c0a4911f088229742a18610831b131426e84f30e961a4435387470e460044521807704de03ec064809f07ca0d242fc85fd0baa15cc2bb829914ba0efc25a84a909220da41ed818524d60cec38083b8816f131426e84f30e8e3b6479b4037898a00dc214843106ae1a6c19480b6806f00dc0748011031a131426f84f30e961a4435387471db21c8c0cd80ab215a1304640419b8022131426f84f3031a1d1476b849916ae19040cd84ad1599066e07284c509e61d2c353801100ee03ec04f8251021a05b45b68721168e0d8414384b30e0e48c40d3418d89be131427987471db20f9a01bc0e90716131426f84f30e8a3b5c35680cb1da61d04096813122ce12643a586910d4e1d1c76c87230dbe0044231818d015643f485681af0b720f7c2fe8245042a13ec0cd80370d1106be1a390871641063626284df09e61d1476b86ad01963b4c85d91670aaa18942ea80c90e8204b4098812b0972196c24c874b0e321c9c0b4801108c610042eb8307053206341af83bf0e3a180431b87850e5e05ac19e8b49109e421c81a85b308f207c45628b3b0b62186c0d785750a6910063a28ed70e8204ac26f84c5068e421c81a8ac916861c845b4438b898a137c27987451dae12e424c87471db200440748401071642b44ba80e909be13142798e8b0e890e2e26284df09e61d143a58719002224e48438307031a24a449f835f127615dc1c544018e8e3b64200440389ce100c2028411097e11fc867440383c241742019014898316e41f080f70bf20efc06485d50531100e0f084e704f23f442018f4e833b06741f185b9190112e61e58440895b078486882e5025615e479c44a58a662472250ca5307c6290a247cff90cf5122e52d83e31525122626f866e890f40148b58b44868f1d143a38ed70d6a12641a342038db2080c4eb4485947e198450344778fd6005a236cac1155a2a2c3508a94884b137483d8672883f16e48374413832e2b0216bc6b5005d0a0e47d843111f627044ed872113a9068e17682d681d3068c0748bb1034603a44a78bad00222cac26e875f175d03a6074878b25264a540cb928124ca07ea074c1a3050603a462c898f08761a5420940e98506068c193909101d249ec0cb880c850700440d1828318b2263c5b18a2508761604871428380220c9c26e84f121221d1c07485df0d6a2d7c8718a208203040414186888827065c55243fda00a2cf20e2c3a516b506d65c2900513d5068e26281a3085e10c40da823b135210042a5879d121a1c9c0e282e7832e248a0e2c4df09e106d60d18431085e00444a241b38f6e2a1a0d1c4c5036a0b9c0e280ab038e2f242dc81b3174a2f342a4874b0d22139c1b481a30bf1071e26281c6838b06d400881c485cf06d400884c508c624d45998b35108e37142da89d3166e13742a492e90e8a1d1c1798ed71db2453c3b58f5f0bfe175c2ed8b2d0c2a17bc3c2863724520ff20dac4c508260b9c34a841d218a320456081b5032e290220ec01116fe2e045358dc5032e279220cca671b8a26ba173c413002226ac4d6894905ce4b640cb92be882f065c79b44138022131426e80c309e61d1c76c84010d2a0f342098415a18a43d40cb8a3c88272df4267819713c110064d490ad12890ff60cb8a5687f7274c2678b34838b07144ab43f782a62daa1f5c4f50e8e1ad41f543ed92720f8c4ba43eba2d60f8c48743e7935a42b44a443e581564a6a1e7cac1215a29aa1e6cabd215a299a1e5c369060d0ebe3bf866113cd0e7626f84c522b6309c5ea86610db10dbe5608a8b22be2afa1b5cabd150e1edc554434ba2b6309a1a4c5b50b7229a20d8c14506a606c21a3c6d922d62d4a19bd29d24d50c1e7698ed709ce439c3a0830722cd0c3626e84f30e8a3b5c27390e718521d04183c4b50eb90c06486916b1289068e2ea81a284a3094448880ad12910b9e4888949036a26aa16fc56310410b7621b850684f70c8c13d42d585b6485a166c01103ad0ac602f8ff0855f08bc82e42938a52109211ec659047909ee09b82d484b30c642be423386ee16fa116c0111279086626f8f60831b0ca40c64205863a0d2c3a3418d86d2139c76b8ed3031e0634064812b240e1e8c2ea850f091d02de8749091019202da0fdc4c50986311a0f8c349068e13e20efc133098609ea0e2c935129e07144ac41c787c642b42de849d20d1071626e83e28367085426286a50d4e1c8c3a590b283471d1c902874a833b2dfc2da8b8082a3316402a8c5a81d3262c4c785df129d02761b0862100450266110902b044901ee4ba87a1120100460088071002208bc00485d30af6137403d84f10e8a1d1c6f08ed9013901ee2738011045e00240b782ab032e039c906807b03e21f9c046809906d232fc1f340998d360262022ced9008902de2ea92068163367c28d409d8f9e2492047c1b722e2023c11080630a3a02c42a0408f807648b48ba40538bbe4242022d08b0d75004600480110ba60274273808f09220da49048053033201148d4803d0072094c182823324661eec0f98270808b014c0cc80090022174c04e808f092201142b381f304090276498892b1266)) (q (ReplayFast.packedGroup 6 0x3f408689d12112290430780c0821b134472f811718d903f614391f900e21314166843109b613bc3a586a70e8a3b5c03b810d101209bc0b780c923f63ed40a0813b0b9203f207bc0f7090a2902086c0a901f503de72f844c818b03a448882cb22b21d1c76c89ab0efe26b203dc92702d601c44ac402b805601ea05fc631214102de06781db129900ae0cb80b7005610c407481d7098a137427887451da641b43a486af0e8e3b640d3816d09160f3406180bf018a0a1c383846521361ea415a810f0f8a08d428e81ed214e0b9409581a502be06fc03b84a0818b10c426284f10e961a9c3a386df018a29a454480ab21fa0c4c87784a1048e0324114905c818b0f8c3308a58817f295c1f18a7a816f065c01580e903ae131426e84f10e8a3b4c83681a7016e01c405f80cf1526198453f40bf80e208bc21884c509ba03a40eb84f10e961a9c0d3816d0d4602fc54480c5081e2aac3908a5303c22012062cf1b235e03241378a52817f10c426284dd01d2075c278874b0d4e1d1c76c87451da6069c1b590b70cc20bcc33c85d51e3646bc064826f148d02de015843101d2075c26284dd09e21d14769906d034e02dc06780c314dd02de07481d7005610c426284dd09e21d1c76c81a702da02dc53c8a7b03a216d4143866523f647e430781a50ba240d47a0806d029502de26e80e903ae13c43a287351da6069c0b68327039e414c33c86250baa02fc14390351e822aa48fc812b00da14ac0a58f9506be48ac2e8921f0a4637947bb824b030900ae074802b085e075c26281a705cd00ae26284dd01d2075c27887471db2069c20b80e903ae13140d384dd032e1314492892300561984038891880f701ec26e84c509e21d1c76c80b70862031447d90ad121d031635a834d22d6251a05bc205098a137427887451da641b43a38ed900f603140cc80b7033606bc2e78215041605241f189e101ee198433289d50c1e45740868287072905260a489e2842b137426281cf082a2782105c4dd07f60f8c4fa419b898a137427887470d6a02a426790f507ed02de26284f10e8e1ad41f683eb016e23ec170894680f7081403d842f086226a40cd890c80f7081426e84c509da1d14769906d0e8e066410a824500f6082c50880710459082e26e84c509da1d14769906d0e8e133c36c85b50415091626282450506133c61180c317350a0e36c80c313d109164b980c31299085626e84c509da1d147698747033205bc0748215048a08bc03886a3053204842d3820b140a3c74073915d081e031c7b483d70a7a0a8c39e420b9db2137426282830cd50486038822f02de1d6477d820b04aa0c4400991911e360abc02183ff08b20484890826285331ad426e913b05070bcc33c85d51e390916102821509ba131427687451da6066412282990506201c51e429982de0a1c8fc91fb034a172481a8141027603f63ac92af01fa464c1bd428389ba131427687471db20a0c1d789f28507137427687451da6073c50183671015091626e84c509da1d1c35a80a9099e054c63480c3176d085626e84c509da1d1c1228071042a2434487866111fd091626e84c509da1d1c1228663050626a4061895685073b643bf82e112c9091648680c311f908b626786cf17a5085633187a112cd081607481d6840730948ad8abe83f70d2c56041f1957e05ac5e541c58c1e436a0d7ca1107c6275a0d3c3290d15066e102915882d70c94345413f886a13d2012c64102da12f41438361206a03943838023027e11949188025002e0ad411a87c481d305ac008803701d2263c62c8b63032e28948bf8c5a81d303a40b580370336065c26e8011018a06bc0d381c50ebe43d451141c780ee0bb40b141c589ba00444ec81c516c1069e94a822d034e24120d7c4e908521a6c073810d06d21244903832b2412206c2f487ba834f0c6427987470d6a47f44c2419b82d600dc0cb801116be262c26e90f9144105ae0b58011006e263c5528c5916c6137c3af8c5a82d70044074803704ba13740cd816b14be246c3af8aa282d703a412e80370336069c624843b065205a426e865b0022118c614876b0fb60c3427985d50bb6175c064835f06d21d1c3a582990e320efc8ad928d0e3604b430086370f0a05ac0e3875f117206bc61541c790a62d640d7c5ef06860e320d3c4dd25262614299915b0e8a3a2c4b5419b89ba004455088b516be311c0fd85330e76315a0c6c905200a25720b0c9b5200a2a0206fc3fd13b103661758160806f004401b80e901b210a4217843106ae1a6c26e80e7241a065c9038973060217541918dcc8033051400c40d981b2065c01b40d98022173c26280c501be036405581c7029243d48b5849d09ba1ae42f38c80829302ac20f8dce81b3004406f8011006e061c074841d09ba03640c681490a921d1c76c87230e8a137432d8011098a133c3358f5f04060bdc0ee85d501ce0a641df83db0e3a11544ed418d89ba004407b814993c602a429c8b6a81ef133c2da89e081b315243a386b50e8a3b4c26e8011098a0514269827501b20a0a06fc0df01ee0fac26e8251038e26b207bc8fb128e252426e859c81b3397c24340b791f6401449b4037806e02dc2178431124502de01b8011016e29ac49380ab038e2b0205bc0e9002202dc26284dd09e61d2c34886a70e8e3b6439186df04ba0f340a480ab21fa) (ReplayFast.packedGroup 6 0x137426484f10e8e3b64848865b02ce0c74190866906060bfa018c20309d60f4407b81d722b21d1c35a8031101e26b2018c4c922b21d1c35a8ed90e921abc07f81b5087645643a486af0e961a443a387310d6a1d1439a86e509b613240b381c511ea31b4222811702a647f47ea845b0062028417a82f305f2405c1028269019203ac0b142058a5e11142ee85d90d5619f43b487050ec21a042e18f5d0bfe17f4233857725c907168ac87470d6a05d48b28045040906d64d58b7f19020c748a3863f0cd219ac04f810f0c1e169c84d82b9184a031459140ff81fe43ec02a89aa81ef06d419384dd0992075c848905309e2177c31887470e621ad407b916505c2303a07bcc6916fa308c08b81c501ed080e008817502f6091c1018b7f16da252421d83f4840705d4008817b048e080c4d5899900aa3c040174203802213240ba91d922fe080c87d90f90c1e31ac2d386b70936045c1fa873308b610a421b833b187e0fe49458646848f26b40fdcc8103f610ec2c0417b8022132426e817b036a0e945b481cf127d06d619384dd099213c487c90910e8e177c35a802f132905ee00884c9036a073c0bd8b7c836b0c9c02989a882f70c9c26490fb039e1acc35a8ed30e8e06d207fc4db21f226b207ec1d7048a0c9c32d822b063213240b391592122414c19087450e8e1d442f086310b761bec35a830301fa03fc0bd424583ae136c8ac90f90e8e0b5c4cb424397e24b545f4423189ba0e92116c1db0db241b4518421584621a7a105c4c3176d08165b691811459080e115825883f729045c090fb135907c68fd81a4838706dc1599089021e183c7ea41bb8a6625420b1c16302bd06d62ac84dd0cf214cc2ea832d185d06be2998bb6835347ac82f41a3862e196412140958a0202520cdca6503362a120d0c1031ee9053e0a7873704bd053e270814e833f02346f7419b835a293a0c6c6eb1f3905860d68af082a316340dd82268293067c0d086fa822710cc840849520f1037e2f5856f081609e2060c36d0771003e054914509ee195a002c0e90056037c627800f1816316c26384d9032e316c26381410e8e3b640a88b630e921abc35a87450dea04dc26d8c59117a289406083a50c7e451c88e81490c1e043c089809f0b4e16bc2d48be505723bec5858bb1018a068c31586330009003e074802b01be313c62d84c702821d1c35a8ed902a22d8c0078aa5032e2894060863f200a183c087909b17c9003e26381410e8e3b643a28ed7026a45540b5824905e62ec4064866b0b4e1e843ac800f144902fe26e83230c6202fc24b845282433bfc02a40df9892037c0cb816081bf03a401581d702821d14769906d0e8e3b6435a80df1412302460391470e0644740ed809f1696169c77d8b9281bf00ac074816103ae05043a386b50e8a3b4c06f8a2318ae40140d781db17c601c45d740df805605043a38ed90e8a3b4c0b784dd0336076c02a80df05c227640d489ea81bf3b64015819b00aa1ad407480df031a10ec0da81210f42169c4fd8317224d066e35a8a21200a0b845f04161805603a40b084c72502315c62685e51dae1d1427a843b252505860158161040a069c55081a7005605043a28ed303b629c455187471db2015452f822f20da2a343a586a702da1374074807112362a0421d8317224e169c3ac800f06220324146826f0dfa09d45254161a52a00ac0e1819b034e050455187450e8e3b4c35a906d02c20b8454641c389ba00ac0748a1d0386313205fd06d026e02fa0e8c44502821d1c398845b0e921abc3a2873520a6189431690350d0204ac389852b208a057a0e1c3a5188503f632d832720a61bfc313862d01f906be5b090e31319067611a8016833728940d389b482c704ac0ca414f826e18c477940f782de0a1c84d87a9056a47ec8fc87c5034a03da0a4c2eb0a29050626d84f082772b6c5db810d850e06dc159866d211103f614285b281ef112481a408f9f1e3e8c093407b82e2049a020c28723f205bc8fd81a5206a04ec0a0812b1e8207f403b815f021e426c159852303861ca4957402b81d200ac02081d700f6023c0cb84c509b610c427787471db21b7c1e7819d0d160bf4179866b1702091c640408f80f603a40eb84db098a1a341f3407b81d201040eb84db098a13c43a3874b1db21a4403d80fd00e204340a481970862131410180f703f616d433285fd0c1e15cc0474149898a136c27887490d5e03145ce816b032e2a52086c07101d205b41438197249a47e48fd81a5206a3d0403691371f2a052c84d82b3003648ac84f85230a2640fc125925281fb065c26284db09e203f43a38ed902ea0e741b740fd832e03f426284db09e21d1c76c87451dae0dbc8c490750192043415781f1172219845e6410d95da2c8c3308b2481fb065c03b84c509b613c43a486af0e8e3b641b7868b026a0bcc0b182ef17fe4ba4600407b898a03a402081d7135601ec26d8661135903de52a915b15e5031609b81c680f725a40cb807a808303a406284310082094407b8a3513ca136c1f18a4081ef10c40eb84db21ea14e45b64041818a10c426280e9059a136c27787450e8e1d2476b86b51db21abc07e80f700e204345098809026e071c4e881b71482030430785410576004c8c88041029d03de3a386b501ed03f626280c5059a10c426d84ef0e8e3b6435a80f7050e)))) (q (q (q (ReplayFast.packedGroup 6 0x14231813b028205e43a28747210a3b4c06880e9137e48ec4dd40e9850e47e40b691a723f6069419840d182821d1c76c809b01a22afc02a8a6a81a305043a38ed90e8a3b4c91d881914ce034496240b7800a00c401080b70021031654980bf158102de026813b028205e402c87470e922ab454a87311db21abc96a8055137e29ac8d380bd124e043c06290db14aa183c2a0409b9552015453040879522015452d406f984610ec4ba404d952202fc55f40418b22089a01bc32508c605ac09a849708e60492015c3d1005500460eb801107a200da008c04d004200c407483250022130c2e980fb02f500460cc80e909aa444c008832509be49ec87484f1251a03243a2812b0c8e3b4c024806f0082021c04d822b06360b3c05b417b89be47a476b874509ea10dc21d8c2e81f7137c323832d019217540c78ed70d8e1d143d584f52176266421d8c6a810f456c49c404d804200c409d81790332004407484d523be05ec26e801101d20164829856b09e220644918a67155215542ea85e10e8e1d2c18d8ed90d4e0c8427383c5065a19a42d385bb00922a6430785ff052613f43f5843700f21e1407d80870c6e027c06484af009905ee55f8a6b00b200744934179957a01645604153898e130c634413b898e130c555411d88761a52086c4c9077903fe095911e81fb132426189ec804300845c68021006229b407e8b89171e131c0d38b9081fb00845c78021006229b426f801112961d7c59340218062047407e8021098e137c278915b01fe2e7409d81a7059903fe3a38745050e0b8482f89f681fb001401084c709be13c48ad87470e921cc435780fd059a469c09a81a7021e057c5dc8959173a01dc0868adc81fb137c26384f10e8a3b5c07e832908a61d04312812b206a25345cc875f1651008626f8bcd01fe3b5c19c80211735047653e84dd000a29ec08e89b1074a29ca08ec4dd14f629e40b6891702a61d7c52b82cd234e02f405f8a73021e04745378fd5050e183c8fc82b523f609343e281a50fbe05e480a413b898e137c8ad84f102762ca45cc87970e8d058e21f849282a7245c21d8a78827726c44fa86f913d103fe3a281ae81fb256459b8bcb0ebe2f32051c4c70415028621d8bb4808303241438f77206a450c0a9864308f643247c985a3069d00c6018804112962e3421d8b9109ba2e3c96c8b27032e0b344f392d5170d0106018804112ae065c05088fc8083065c0518011059a03f43a387490e621abc07f84c9008a2f3405f8b9b008204ea07fc9f713ea02fc26389e90082270c08689ec8147030c26480a309ea13c421d84dd1795028e3a386b521f62cdc0518b348187030c4fa40fd89ea10ec4f991591779030e4f9801d13a5028e1188b2c814325441188958812f28144ea875f1405020e50290f9168900c60188083032e0b34008809712d24b3402c8964812f028421d809681432ffc50180a317f9025e94880970186300450383f517d9025e501824317f9020e0188005032e025c041843f014203f474080ff1d11020e0188097010600140cb804903a207dc27a87451da6080c03c835b01923ed4052816f00da07142b491371e4e168c39e40a5814a089207fc43b0be625a4966856a81fb00145ff8a03168605ec07e40a580c20262050c4912522075c0a087450e8e3b4c35a8ed9040603fc193856b20a6076c2f086270bc6280c0508bfc8107025c0188005032e020c0b14097806200140cb83c509d615cc3278653012e16440e881f709ea1d143a58ed30e321a44101807905ba1aa41ad839106be027c064833b1f6a109c05285d51d1e17ec4018be8812f194c0188005032e058c0e681b7012e10fc10283a1075247d48088b5d07f10816046925e812f022c04b41d1a5620742101c96903b625920fbc435086e25920e8cbdb12b6073c5ec40ff968e03fc503408383a2416c108808b00c647d40fb80831da2142c27f8509007e172c1fc83ad0fc5074613882c51c9906de325865305be40fc88781d700da048a0b1c9c515da2bac26e83a515c904de28082388243076c21d92c88203275c00e86d881db26a448683a5132903369488141026e1d143a387351db2442c4838995127e1c0c4cb40a59b96377c73f80ed203610fc74040a3864e132422990910c4e18b42f080a0806300c4066404d813e0294051869f002e013408040d1864e131c84885e120a6189c30786152136043c0e840cd832e06dc10180110242134c002801108c60c9c26e81630e8a1d1c7698ed903b619dc18786d9147a1fcc4f0862f0c5217542f084c706364b141968a29064214a450b84fd00f210dc1ad86a9019a03440528100840706dc1018053a59a0c9c029890c840706dc19384dd000a058c3a28ed30cee0c3c11686250baa3d0481a855b038b0f14275842324ce10fc95b41b7836e065c5208197122200440e1c9e5003a28fa0dbc19703ae244452084c702821d24357800509d60f14516820313ca28fc21d81b713a201040e241b7836e070c182914d05120fcc129420389b61d7c51f41c5818a284a0b1c16309e90486486890f11f604840ed41b5921a243c02a88fa82c710ec1de84f082a712ec1e340f78d6a3b6407b8c6d005e2e0207bc4c9063a0e943358b6d0b6e31aa018c0310009028626e84c909e21d1c35a90f91cbe0282075c5b30d0a112c37690168143) (ReplayFast.packedGroup 6 0x994081410d804227d406089ec820702740808bcb177210ec01084df098613cc3a38ed921462f3204ec101013a49940a9927b020102760808103013a49ea081c101023a0d942618c6c820304044a881470041040600284df064a15ec0808965213a177c3d581930d8e1c9c0c780c9026a0b2c323813f12b504062bd85d300b226a43db899481f71edc4cc40f792ce4b6449b40ed8986181c222834081d31edc49f40e1845e3bec889839a81b701840a540b7899602da068c021171500de14a803680230a5400840cf816a0852066c4c30e4103163de8126803b2a6c00e8a98812f025c47f40c18ac2181a05bc61921463d9423040b19422428c50540af940e41b44fc408788760fa203fc31b0ee101be20783d904ed0156514875f1455013627a84f10876043200fc01f052a01c401b4033a2e6059200fc005009a02c4019806f03ae04d400f8055098e069c345814122b60bcc3a28747019e1cd476c866918d6183c03f405582a6069c640401f80de075c0268033010e131c0d3868b0282456c17987450e8e1cd476c80550cd2183c09a8b5721362db400f8330810f02c403781d7009a04d404384c30ba610ec27a87451dae1d046364087826a0a5401b816d0066069c0a0915b0e8a1cd461382870e0e31b4232807fa21611cc84d406f816201348ef8175052a00dc012806f02a6456c36c406f89be135403784c722b6021c5ab8b4d065214cc1e284e721d21d1487380c906d20dc403f4087898e015476c821880df01bc26185d318da3044099833903263b5c2ea8745065a1564618406f89aa456c613806f06521dac3ed85d501920f14273832d21aa01fe156804908ed013605891df00660a5401b8087157a299c26380af156205043a287470e6a3b6403f804c815f0c6c263803310320f4414a803704ba009455f8aa915221374299832106461d1c2d5909108a63b642aa85cd05260d62043c0b123be00cc14a8037015e131c05b81d702821d143a38ed30e6a3b6402a807f010e41b4535407f89b605b4143870700fe026a05bc4c723be13540198295006e00940608a6b122a296c21d80b68183030400e92be818301543ce87270ebe1292057d1df00660a5401b89250876030455984db09ea1d1439a80af156605b41438707155601fe232909b00fe17441988235002e189408890a6818300cc492843b23be135414a8037004a04ec5608a93016f07742ea83c509ce0cb402480990fd60ab486a8016816300cc0cc40af818a2aca052c0990c8d02762618c6a8133139c1e2881680ff0a1c7bb8003056900ce019800480a30dfc7604033852a00dc0198197050e05bc38384652496426a019c1970065012e0b9897a806701fc0199291052a00dc038846300a2050404f87470096183c04e80e709260a5401b80991cfe02bc32a80b1010a3f3c05291f2816306f492040af86660874074409da52205043a38ed909b6118c0da80af034a03dc31892d512d9026614a80fb006d01fe14a803701ce01fa025ced909b6027405f804b12ea24e40768703036901fe0cb8033052a00dc0b7807100a2027c06880990c4a192432681af015e39fc040807f0a2e005c38382b7056a17dc0818217032a09e42069098815f4a440a087471db2136c07680cd12ea015449c40a5860a0ada04cc295006e00cc0388051013e034494881410e8e3b6435a84db02de06bc2c880990caa4784307861f0182020403f85170e0e008c0f282790baa027405f909100960bcc09281b4813b3b64948824701ee4b144f2404ba52205043a387310d6a012c87d817a813301c43288099075a020403f83a70a2e0fe43838d4a813316448558179044e460c0f18003037a145c00b845108e9014694881410e8e05ac0be804b017e070c123404b82022842019c295006e039c02580330c9619343248295006e075c05b82cd23de050c09e80510132490c1134099852a00dc0df80af072d00ce14a803701ce0a5401b81d7016e0d8416691ef028604f40528051006619542c3858d01b500ce32780330132079424f809c80a307e40ce80b1060a08dc01988b1013a014482481a1056501461fc90e101be0142052c1d7052a00dc8f7813d0286194432980b1014a07940708085007a4902070c1d7052a00dc1b0918301b7008c057c0af093d02c60fc819d060a1ea2025c295006e075c0b78491016216440db80db01c2012c04082f10a2e180c38386490dce0e5a0dbc64703ad03060b7822702f2000c79884748163075c2488295006e13a416680c10c92192c05880e723de050c09e8483033a0d441dc40c181ce124430191e106c247bc0a181f9033a0c1411b830b06a2123c3dd80c0833b06740fc41af88c603ee07d915c834b09144a3416b9db21ad4966816b036905f63a386b50e8a3b4c26490e3228e2d548368b8082f746645a6417983ca162411240fb80e2065c38a87ed060a0cba025c04b01f505ae8a3817d128d03ee07080db02de089c07d8224824b47f44b640fb84da06f42894033815e00ca074d1c104e5034611a869e816f1b248ef82f1055a0caa01bc01109b6118c0108031000a02dc192813522aa05ac3618ed7092e1a3c3a2812508d213d4312835f085203441438037206a3d0484d923100da4a44291814b01d248ac161842081a305ac26184c718da04e460840b78062008400880b7050e)) (q (ReplayFast.packedGroup 6 0xc60778dda804300140cd401f86f615fc1294019800a258c8de89a4802300143b74007800a001a006c00502c22d42002c01f000900263ac8048800b001402584c700621374006800909e21d1c35a863f00421f9c87c83a5167d001602584c7006213740068009002223fc501809708760b3427987450e963b4c35380af22a626cc0b7800500323da478180c90baa09bc21287531389012e018800903321374006800900960b34026404b800a13740068009002202fc025804d8106259a025c0e702de3da400c8bd280630034004896917da281c5ff843b07ea3002010c011059a151c8ac401d9cd6006611786a303de1f243ac80490331003600c84dd003a0024948801909ba13c43a38ed90e8a3b4c00680b120da0b3402580092522137427887451da641b4166832308a609fc3a486af0e8e1bbc22e890f13c6046417583130eee00cc34382a5139e01cc50c81ab008100660068005001200443fc80310a62075c00e910509be1ad43a384f5086e11b41e48334801b0024948802109ba13c43a386b5220a008426e8009001a0b3400c804b8096241a00cc00d03ae0024948802109ba13c43a486af0e8e3b64008845d121e04643bb89cf210e0064371400d80124a44010808d09ba13c43a38ed90e8a3b5c0028011001a241c51585e5062e0c8433489b70b4e183c1518049009701544ed404982de08bc77d8311017602d414682f10ada005a006c46300124a4426e84f10e921abc3a287351da63b5c008845d088a243c2f2811900b21ddc006803784ea11ac3d340218062004429881d7003a137c90680208063002451687b71481007626480ec801b00244e480c1139d00260cb801d0012007c0088031006e0124008801f00120074018803709ba0014543875f14b20b3405f800d14fd012626e84c70012007c0d381d700962fa4024853280971374263843b09e601260248744806f00145458bff17da10ec3bc81df168e00345ea4031803a131c004801f000a4afc4b4891912ca0ca40d39091059a075c87485d501ee0f148b7402b878a3f8a00ec02b003a002400f8bfd151210ec132804d17e500ae004801f12cd0076004801f1801002600483170f6e131c01b803109ba001400884f106421d1c2d38ed9094619a430b8613003a065c04d84dd09e21d147698ed70cb600ac0b483290d5a1d0485d91670292032c09685550b2a03aa00ec0310012004400283170642169c25184c709ba13c43a38ed90e8a3b5c2f287b7032e026a004c19700962af401b804b00a6015c21d84f50e921abc3a28ed3001200c426e8aab152629a408c832305d6036433b86870256189488f801c80af00dc21d84f50e8a3b4c029804b002200c426e800509aa05b41e28aab019a294c0f0805706121904172405784ea100c2378e8080a7012c55e803103ae1bcc0258a93006e012c0eb843b0022001400f84f50e8a3b4c3a3873100621374555813b0232111404e80cd08b6183c529833b04ea00b47c7820102c637ca025c0370062012c0eb804d89ba01243a2853309ea10ec634404989ce00141e284d502da3b5c1e583070d5a01241b8847101920492025c0110de6069c13285e5026a130c21d86c3181e1abc84386db161d00de0188005002200dc3db8317132a0c842d385b7094603a201bc197124a00c400284d502da0f1401b80490096075c27384430ba60ca40b484dd0cb600ac008825d202e4a3484890e90b2e02441e1813100ad012e0188925034e0994261804a806f00141e2803109aa004421f84cd006e075c052849106d212dc3c78924806f00c449285d3034d00c601887b700a6013418b87b7098e001400884db02821d1c76c866b0b4e128c01b405381f600c2026c2cd032e31ac5b6855d0ebd00de2638c6b010e2db2018c9ad006210ec64040318062309c209848918d900c601881d7032e19045608c6d09be004429980cd0e8a2c9476b84ac80630044002846309b613d43a287491dae1abc0cb8ac1026a41d436d80c9164a3f440f084ad005a19343258e81044a10fc7ac400d82da08bc35191a7017a094c0068003008e05c4037401181461374080804d006e004401880fd00a60b3405087470d6a441406140a1806e14cc05084f280a700dc00880310a620432026c0110202028c26e8037006223f488286b50e8e06ea01bc011032e014c051803709ba013201bc011032e028c01887450e8e3b4c35a81db220a28a43db803681db43dc8824053814613740088031032e014c88286b30d6a3b4c3a381db0f8d028e08080ed002200c405187b702060b345168b6d22fe31aa081c011020200c405187b70a6228b2080c197002103b6008803101f6028e4d680110062065c05182cd03f5028e2988a40813b04640764059937a14c45594037a522016451e402195821edc5564011813a00445548abd006e06ca008c0a3013a0044090802114e61edc53d40118202004404e87fa8203007c051809d020204ec0e7802114f603045394101955a2a2c0608ac081474afc04e8923122e249c84e87ab0e4e129204ec01f013a028c0108bb50f6e2f22051c103013a04040028111059a075c21d84df014613cc3a386b5023a030c26f8329014613540b6843b09e61d143b585d50fb603241e284e707960c1c86a804908e204963f580b3030a3ffc73f411da20a0082088c1010876) (ReplayFast.packedGroup 6 0x4fc11d805705d6003202bc13f053e0a5c04e80ed024205a409f831309ca148409d813f06263a2c92d811c80a70164029800700ad01be26a90d7220243b2029c19704a201640d7809d00de028c9328053017e421c0fb86a103b502fe02c80d7011601dc054c2ef1b21001600280a901f902ee2d1881281630d9c0e1401d803a05f2022c007005f01140178199017605ec048809d046a02c403882310bbe053c0e840bb8332011411a80f70186378c35986f5001e0b2c13d8090808b00bc0cc80f70122027405a80c3008a1e9484e823100e205ec08a82e30b4e002413240458d6a01146f1817a805f02740b080f7005e030a006c00d03f102d627080b1801e0b2a055c19d032e03f200ac0150156065c0d240af8122034c043409d843202c404e8101015d02c6081816a813b087404e810302d6086405a819b017646743608ed90161019e0338f948177027410c80b50336040c0b580bb1d161e4c058d0a3016102d60cb821d016a001c05f816a8207001c10e41018d4202c2074c3050f0501467638051050a36c2071c19d05de048206ece930be23a52062c1470326020a05fc279016102b60ce819302c501fe08e91e501d1013600780a4802b005410280ad01ed005605580a70201003e0cb800e8023113c32580c4801f003c03f831d002a455c064814504ba0044026817323fa1ae43538641223e0944216816a809b0054007807f1bc61af43cf86b90d4e455c064814504ba190488f90a3009a10b4058407f821a045c080800f002203f418b8015241a02fc8ab80e301ba051412e81870c8248cc00280fb04ea447c13e830509961864081811b05de09cc05a85df087246dc03f811082370a9c3588686822f005490680bf22ae0324007825d021a04a405a40e78866177c2404015801e005400880cf038a0014175819e819f44d435081fa811b09ac0e14015802203f412e800f063a0054068808d02fa44ec35e879f0efe05aa046c01101fa003c12e80cf006705ac8bf818e802b00440b181f9063e03f412e800f063a05cc08b91650d661adc76986af02d6177c12086750452189400a80330c3a0942019c0790065003e105800f042a00440b28115011a0474177819e811b00440a480cf02ca0c5408a822302ce039c8db8229060a02340df8cbd02361acc835923303bd039e0088165011a06c46f782eb03bd033e8ae80e7045e0aac09e8143019e46dc00b414984ba0574053814882bb0524007821504ba08640df91610d661ae437286a70426028c32380c901ce088c36580968153045c0b9400f84ba0a1c00781df041608641758315022a195c05481770d721adc0d586a70d5e0a247da812b02ba01cc03c80770146010408e428981924512007c28704ba455c064820b001e0862143c01102c90976061819701ee00440bd913503a107ce84e8230805f1c0c3ce8693005e074206cc65b0cb2025a008c007032e03dc2698235002208740e8811704ba47942d385b70c1e05848a4807101b207cc93c8230850b0df46dc405187120142104c2850d3208241e9426184c204ea142c699050a0e141bb8db2850b36b41bf8eac8507113c0934279a26a086213ac47d1f46005a0ddc2eb02c5054e0c7808303761bcc0a9420f82d60594107817284e703a40cb812084bf058410e85b7018505de08a817704bd063619280d3031a4622136c0c3046a05ec35081d084d7088c10086a101a109a66bc84571b25099610e80c30b6a081212fc27f022a45e2082c199032a001c117816d017a469c2518253020a093212ec00700220b8c07b40578146013402b4005800a09aa12cc0050e1d094600283f0849300142a94107800a041a123c00523ed0916002841a8487001491c4237800a224211ac00512e108c60028954845b0014598422b800a29da111c0051789087600289a28433001463d4215800a314a105c0051471081600289888407001462e4201800a2e5a0fdc005141907e60028bce83ef001460141df800a307a0eec0051841076e0028c2c83a300144c941cf800a31120e6c005154d07160028c0c838700145d941bf800a31920dec00518cd06ee0028b6e836b001451741b3800a31c20d7c005152d069e00289b8834b001454f41a1800a2a3a0cec0051509066e0028ab6832b0014490418f800a2d020bec00517bd05ee002896282e700145f34171800a2fba0b5c00517ed05960028bf882c700145fd4161800a250a0a9c00516a105260028b78828f00145324141800a2d9a09fc00515cd04ee0028ad8824b00145634121800a293a08ec0051639044600289de821b001451d4103800a2852080c005143d03f60028a0081f7001451340f7800a242a076c005163d03ae0028b0c81d300144e540d9800a24ba06bc00515f50336002843c818700144d240c1800a2eaa05fc00513e102ee0028bc2816b001451b40b1800a318a057c005183902960028ab88147001461c40a1800a2aea04ec00518f9026e0028c54812f001463f4091800a269a043c005178d020e0028b7a80df001461d4059800a25f202bc00517ad014e0028ba08027004c02991ae8027004c02ac22f02da1a8c8d781e1100a103a009d1af055e07841178093002646447c0910901ae06e479d85370445014e11791c71df501360028a15226a30b2025c00517de2a1409c8bce809300145fd901f18fd))) (q (q (ReplayFast.packedGroup 6 0x1c038806b002201cc0cb803500ca01140f0800b09ce0da41418336808b087c1128047219500d6039801100d601c40038069032e004c0058369008a164401a4069832e01a405e91a703d605e4070406989aa065c0b6808306a6061405980b900d2434c14540838106011c001802b850600aa041c21f03c207aa035c07300d502060bf925e80df01cc73f401180e60044035c06502fe39fa01ac76d006a089a008c01100cb01cc92f401180e20da42738007032e05fc3ee858500220f7202ecdd301de37ca01bc1a5013649940604015802a02aa00bc0170522103a00bc12f03c6005a010c05d02010026093808f051a07c2002c00f013a00940cb8259000a008400c81d7006e06fc6e2917f05c618fc0e781410b4e1acc0048ed32476070a01bc197013a00840c380250032040c18a84e1226a47f422286b30d6e3b4c39a86af24761ddc11180370239018e1b381c480b7020c07681ad02c501161da835d0089010e0f0905d07b2192c39f40218416003c0da802501fa0d9c07d4015828e02942db8065028e02942db83130c1e199c3cd86e1002a027c8578020802b051c05285b71cce343c00a82951b9e029c0d3806f0002038c11e82eb0342193c121822103c208aa00ac147034a00542dc8dcf0042044c0504021852a051c0318021014a00042db80428043016c115814706260a5404f8021014a02842db8e971cce0a7c74c82c10c9e3c2c32482fd03c21a7474d8505034218c40db80cc80c7016c010822b052a175403182fb07de01ac2c88653019a3a02035c05b0442237c0f082eb0341016e0a3829502423e9c02d4063814a051c2db809f052a018c021c04321ae019674c86190399018e2db8e670baa0c5c71b829f1d32199c160864f0f3608a474982270d4e09dc2f9807301e900861158147014a16dc18b8295034a173c95a84330eae3cb483e8edb1d0a08a40d580210baa15cc220842b0102089a026c0a5062e028402681050456090c2ef8505019a191c0e6907703ad013605281a5216e1e6c34880e7018e08aa00ec04d01fa007400c404d80c6033c0ef820b05d60c5431a91fd03661acc76b809724520132031c1bf01f607140b98de30d663b5c12c86f32452080c00781cc80b706b4000404f9bb601cc0ac815b044a375485a8dd2807f042c6c6403d845e47ca01cc0eb039a421c0de4033807200f4939402f9ae60062000ce33007e00043298e35074638b41cc8e2f005e3f0c01f8001074638b41d68d870ca638d41cc81c91c5d00be01f8001075a00ba000c03f000238bc1cf8d87006601ac715815b02b237ac70381911fc900ce6eb803f0ca638d40318e2d000238bc1cf8d87006638c402781171c5500ce01f80011c5e0e7c017cd870ca6047c71a400180c638b4718865306be00bc03280d5000200cc1588dc2806700043298e3507aa016c1d88f850065016e3298e351dda1c147ad8551007e389c02e80f68003017c3298e350aa200fc0fe80811f8602243b18f151dda370c049801701ee3bb46e181fd047e339c000805b04663d547038e3707a204247dc824f062102260fe865325ca38d2032c491007d018e01f83a71b0e38ac0ac815b1c0e37ac0128fd8807f194c71a823f19ce00fc6c380bf01ba02447178e2d1c62018c7038fb106e610247b884ff080e102c16c835480c700fc3298e351b0e024471880dd1c5a02fc717823f19ce40a43298e35007e361c06e8e2d1ea2044201fce2b0ca638d40318e31018602d47168e2f1ec600fc7dd80651c76022471e85ff03fa08842a78789209a118c2468e070a7e0b2471b86370bea1cbc16340638ca638d40318e2d0146037c717406383b2381c329811500c608847d940df8ca601942048e39022a381c799840b01be15bc6eb82711c4e0884130411787aa370c0ad81591bd63f4c703411582ae3ffc6f5411182aa37aa086d0a301d5040e00e80aa82033bbc07bc37506c5014e1c7805281bb0e1c02940d7868a014a066c43900a5030e1c18052817f0e0402940b586fa014a051c37900a502461c4805280670df4019407f82d206a203cc2451ccd01c603c805280b33e2406e8f890be617d474b40319cc200c46c84057a4da3662028c14d020e385a019c0cd04921cac0009132803b015c0288033000e00741938162803b001c0ba81650332001c0ba816f01a202746e2801c80af00cc00381f90646058a028c007031e02748bf81648067001c0b2800700a206740ba803301a2058c04e800f02e248ec3d286b5000a18fa019c00700a2067401987a10f4a058c0078f1d02e217546e34033800e00ca028c175072501161dd805100a500be1db820900a500960038019805e065c0ca805703ae024400c80450c82009481a823102561d0436387ab217a027202bc02f032e065409a84e308c6006402281d101220ca43a082bf0d821b1c3128ed90f560cc484d860f013a006406181d109964274962823100e20582022c091018600bc11a8197032a074426592290d823b6402281610636097c3354045805e065c0ca823524521b1c3d58019008a01c4118909d0139011627280b50329006604e826d005e065c0ca809109ca00643c98ed31d1607ca006c1ab008a0484003813f001a0a6c14f8125013a03b408e9265027608bc6f082550f2647b2022c197008a04fc14e829f00fd01160cb8044801b) (ReplayFast.packedGroup 6 0x457c2da879b0d4e1a44073822b0022068400980e502420ecc13780c900990046052800d8d420732005c03b011d000e001818703320024003809d0c82002c0068049037a1e4c3cc879b02323b5c35786a70022057c3bb812b21a203b2008c087015e0c9407c818901fe0332006c00b01b202741949265001a070c11181190c320c5c85187930f323b5c769905f00fe1bc43a086ad217609f42cc8131025a032c2ed81c1016e0aa42238028801b061c0cc86410016002407290871d161e4c00680a901d6428c08e400d89ce022c8e2836909221c32005c18703320024003809d02c605940b992650996034407290871d161e4c107818f045e3b541d981ef1df6094c03e80e10b4e1d3c1ff804704d21992001c0070016000c04b81630d4206f2001c00b0266061c0cc8247000e0274272922924ca064c36186af00220344001800d0036071c09f401b8baa3c6c0648009000e04bc0f2801b02fa10cc82c401b89aa07d404c4011801648a436186f70266091c175827f05a60754006c09d24ca002c0c38199000e000c76a808c8017061c0cc824701b200240038169013a07740fc823703be499418b8201038a046485186190f261e643cf8ed71da637841e583070e2e1ccc3a086ad217608a4066835f08be04c409680cb0bb6175c37f805301ae149414084f88007001c00182eb02c6063c36e8793041d000e09980010012065c0018d911c16018401f8faf0c3a0212001c64d1cc500060b681970002002c0eb813509c602740038009048e45543608ed9001a04e4001809702c63b9c8af810f234e026a006c1d70002065c0038026801705340eb8135013a05a4003824702a645543608e0b19a63b6400181f903be16dc02881a31eae170411482a10622415c6f34003827206ea000c001001a00240cb8003001600447e8916321a203a4146804280230af40fe81d7026a138c04e80070022462406985a50d8a0334374801b1c12007c0c680c4803f17742f980211c2a1c44707401b83aa086c13385f31c29002e0018001001a075c09a84e3013a001c0cb805500360044004819701a616946ea805f00160b4400f8207042e385417485f32252386200dc135245641fc008c0d10162088a001c001001a075c271809d000e00240cb916901b60a340018055234e00dc21985a501a2088c0438e6d22bd000e0008197005a0184042800d0b22036c146801b22d2075c04e800702da004400182211f3207a40118197095612c425d865f030a17b4685903b2271008e2c8828d00360c4416182390a2214042cf862300b20eb434b40038006074c09b8310802307f40038197210e025c0b18367007100060068001032e002404e81d700220154017874302da008c3298591019a36d473f80bd0881008e0a8809d044e08940f381e905b6052c8fd824d021617b4011828f1ced00be09a8d7e802304d40184001802200340eb8135000e00240cb8001005e00c60a68d7e8003075c09a809d000e35fc01687431aee034c11680d1044616dc0438d9d0bca494436080011db20a7c7ab402f832e0784112821f219600b432590d0801b00240178d91005e075c09a809d000e00240cb816d006205340168c8b0066072c000800d00b607fc17782110a32362c32980d103da3e5492f403380660bbc0b180ad0a3217540688f0305b63ba2019c0ed0a3204ec117873d1da900c609a80091afd00be0eb8135000e065c0b688e101b600bc6698031058a0004006820d1c2a194c388864b024500c6470809d000e00c417682ef03f2058c05685190baa034407980331dd100c604e80ed001a1464000813b007a0ffa017c19711c2036c0eb81351c1500466c88009801201cc0178081001201cc03281810022015a017c00900e600bc01880110302497a018c00900e60202008c0090022065c0378067030900be705800902b2398a004c01103ae065c0ba8009026a001c0174009802201dc0eb8035032e0044027802d001201cc012803100823e54036804480830094004807100e6061426a804124a20914733815b1bf100c60258025001200440388073032e05b40c1817f00ba0094016807100e6018c077806902b600c421f85cf00f101a66f98cbf0756089c11281d303c2025439e40639bb6056c6e9405d805a1d0c7c581e1078a10fc296821e809f01d403880771c16056c02783a307320eac7068e0f1f8e3852025c1970022001c0eb805d0096058a02ec14d020e382c1758027804e0772027ce111bce03c40bf8dbe8013004403b81d7001200d6012813f023a0d9c075400980e60044038859122e2075c0cb8175001200be0558017814a0d9c0e64009813a01cc0088071008206e42c891712156075c0cb816d09c604d400480c91e8a062c36086c71db21eac024906d213a42ec2ea8017087e009c8d780370446457c06840278096018c0ef40178006016446f82fb02b60c4416a807b00e6098c0788dbc801301cc0048031005e056c0bf805c801301c40398041000642ac0a8816d00123c6c19f80171dd10026038859100e601040dc80350732000c8b890ab02a2065c0b6804f0012009c125831103ce0a342bf40278c9a06142538de5051e009c05d8256809f0234069804e806b01cc03880bd10b50046008849100e1004603b8011023a001c09f806b032e048406480ed0d5a1b0476c810c8023)) (q (ReplayFast.packedGroup 2 0x1c00080090205000600180008013065c001801703ad000e007819902ea000c04e80a5001200440128103002a00340d08641039a436408c86191bf6002c6d0400d80060032008c00302da02740038103002213548d380bd020a07ac02685a70eb2096c023802a8023000c0038103014a028404e81a50866) (ReplayFast.packedGroup 0 0xc8001000e0664002801c8003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27377 : (runProg 6 (evenMask 217) (s27377,get4 s27377 0) p27377).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1494 := (m.upC 28 1 [24, 12] (by decide))
  have Z1495 := (m.upC 28 1 [24, 60] (by decide))
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2548 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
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
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 55] [16] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4613 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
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
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5930 := (m.poolC false [51] [12, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6187 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 53] [12] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  intro h12 h24 h44 h64 h72 h76 h80 h96 h103 h106 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u32 := (R u96 Z1606 96)
  have u95 := (R u128 (R u96 (R u80 Z1642 80) 96) 128)
  have u94 := (R u128 (R u96 (R u80 Z1648 80) 96) 128)
  have u92 := (R u128 (R u96 (R u80 Z1651 80) 96) 128)
  have u88 := (R u128 (R u96 (R u80 Z1652 80) 96) 128)
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u96 Z3297 96) 124) 128)
  have u126 := (R u128 (R u124 (R u96 Z3303 96) 124) 128)
  have u120 := (R u128 (R u124 (R u96 Z3308 96) 124) 128)
  have u112 := (R u128 (R u124 (R u96 Z3309 96) 124) 128)
  have good : Claims4 f s27377 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4196,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R Z5122 u112 112),Z992,Z992⟩,⟨(R u103 Z2004 103),(R (R Z5652 u126 126) u127 127),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u49 Z2907 49),(R Z7258 u44 44),(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨Z183,(R Z4454 u120 120),Z183,Z183⟩,⟨(R u29 Z1261 29),Z5238,(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨Z2232,(R (R (R Z5871 u120 120) u126 126) u127 127),Z2232,Z2232⟩,⟨Z3319,(R (R (R Z7660 u24 24) u44 44) u88 88),Z3319,Z3319⟩⟩,⟨⟨Z429,(R Z4756 u72 72),Z429,Z429⟩,⟨(R u29 Z1476 29),(R Z5381 u127 127),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u113 Z2507 113),Z6444,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3613⟩,⟨⟨(R u80 Z710 80),(R (R Z4866 u72 72) u126 126),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1828,(R (R Z5508 u126 126) u127 127),Z1828,Z1828⟩,⟨(R Z2653 u60 60),(R Z6768 u92 92),(R Z2653 u60 60),(R Z2653 u60 60)⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4251 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z5161 u120 120),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u103 Z2026 103),(R (R Z5701 u112 112) u127 127),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u124 Z2987 124),Z7365,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨Z249,(R Z4564 u106 106),Z249,Z249⟩,⟨Z1323,(R Z5281 u120 120),Z1323,Z1323⟩,⟨(R u45 Z2305 45),Z6016,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3390,(R Z7697 u92 92),Z3390,Z3390⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4779 u72 72) u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5413 u120 120) u126 126),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2523 49),(R Z6516 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3670⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4893 u72 72) u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1854,(R Z5546 u112 112),Z1854,Z1854⟩,⟨(R u113 Z2719 113),(R (R Z6826 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4308 u126 126),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1116 u24 24),(R (R Z5192 u126 126) u127 127),(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z5788 u126 126) u127 127),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨(R u124 Z3035 124),(R Z7524 u44 44),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4655 u106 106) u112 112),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1364,(R (R Z5312 u126 126) u127 127),Z1364,Z1364⟩,⟨Z2329,(R Z6192 u92 92),Z2329,Z2329⟩,⟨Z3462,(R Z7776 u44 44),Z3462,Z3462⟩⟩,⟨⟨Z555,(R Z4807 u72 72),Z555,Z555⟩,⟨Z1725,(R Z5438 u112 112),Z1725,Z1725⟩,⟨(R u113 Z2555 113),Z6560,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3737⟩,⟨⟨Z925,Z5073,Z925,Z925⟩,⟨(R u45 Z1880 45),(R Z5576 u127 127),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2757,Z6927,Z2757,Z2757⟩,(R (R Z4024 u72 72) u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4356 u120 120),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1167,(R Z5215 u106 106),Z1167,Z1167⟩,⟨(R Z2162 u44 44),(R (R Z5841 u106 106) u126 126),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3175,(R (R (R Z7635 u24 24) u88 88) u92 92),Z3175,Z3175⟩⟩,⟨⟨Z343,(R (R Z4702 u112 112) u126 126),Z343,Z343⟩,⟨Z1406,Z5342,Z1406,Z1406⟩,⟨(R u45 Z2394 45),Z6284,(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3531⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4832 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R Z1786 u39 39),(R Z5479 u126 126),(R Z1786 u39 39),(R Z1786 u39 39)⟩,⟨(R u113 Z2604 113),(R Z6632 u44 44),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3793⟩,⟨⟨Z967,(R Z5098 u120 120),Z967,Z967⟩,⟨Z1948,(R Z5621 u120 120),Z1948,Z1948⟩,⟨Z2802,(R (R Z7112 u24 24) u88 88),Z2802,Z2802⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4216,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z999,Z5129,Z999,Z999⟩,⟨(R u103 Z2009 103),(R Z5678 u126 126),(R u103 Z2009 103),(R u103 Z2009 103)⟩,⟨(R u113 Z2934 113),(R (R Z7320 u24 24) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4467 u127 127),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R u93 Z1286 93),(R Z5245 u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2238,Z5980,Z2238,Z2238⟩,⟨Z3327,(R (R (R Z7667 u24 24) u44 44) u88 88),Z3327,Z3327⟩⟩,⟨⟨(R u65 Z446 65),(R Z4762 u72 72),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1495 93),(R Z5388 u126 126),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u113 Z2511 113),(R (R Z6464 u24 24) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3639⟩,⟨⟨(R Z745 u16 16),(R (R Z4871 u72 72) u112 112),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨Z1837,Z5515,Z1837,Z1837⟩,⟨Z2664,(R Z6799 u44 44),Z2664,Z2664⟩,Z3855⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4258,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R (R Z5174 u106 106) u120 120),Z1042,Z1042⟩,⟨Z2030,(R Z5757 u120 120),Z2030,Z2030⟩,⟨Z3012,(R Z7494 u44 44),Z3012,Z3012⟩⟩,⟨⟨Z262,(R Z4584 u126 126),Z262,Z262⟩,⟨Z1332,(R (R Z5294 u106 106) u120 120),Z1332,Z1332⟩,⟨(R u109 Z2315 109),Z6040,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3399,Z7733,Z3399,Z3399⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4784 u72 72),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u29 Z1569 29),Z5419,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2527 49),Z6533,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3689⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z4899 u72 72) u120 120) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1860,Z5553,Z1860,Z1860⟩,⟨Z2736,Z6840,Z2736,Z2736⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4316,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1121 u24 24),Z5198,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u45 Z2090 45),(R (R Z5800 u106 106) u126 126),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u128 (R u124 Z3079 124) 128),(R (R Z7570 u24 24) u88 88),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨Z300,(R (R Z4668 u106 106) u126 126),Z300,Z300⟩,⟨Z1370,(R Z5323 u120 120),Z1370,Z1370⟩,⟨(R u45 Z2333 45),(R Z6208 u44 44),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3467,(R Z7798 u44 44),Z3467,Z3467⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4812 u72 72) u127 127),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1730,Z5444,Z1730,Z1730⟩,⟨Z2574,(R Z6573 u44 44),Z2574,Z2574⟩,Z3760⟩,⟨⟨Z929,(R Z5081 u106 106),Z929,Z929⟩,⟨(R u109 Z1906 109),(R (R Z5582 u120 120) u126 126),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R (R Z2781 u120 120) u126 126),(R (R Z6974 u24 24) u88 88),(R (R Z2781 u120 120) u126 126),(R (R Z2781 u120 120) u126 126)⟩,(R (R Z4036 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4388,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1172 u24 24),(R Z5220 u126 126),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R Z2211 u44 44),(R (R (R Z5848 u106 106) u120 120) u126 126),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3181 u64 64),(R (R (R Z7639 u24 24) u88 88) u92 92),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4708 u112 112) u127 127),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R (R Z1411 u92 92) u95 95),(R Z5348 u120 120),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u109 Z2421 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3540⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4837 u72 72) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u103 Z1796 103),(R (R Z5490 u106 106) u120 120),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2614 113),Z6660,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3810⟩,⟨⟨Z971,Z5103,Z971,Z971⟩,⟨Z1962,(R (R Z5634 u106 106) u120 120),Z1962,Z1962⟩,⟨(R u103 Z2829 103),Z7180,(R u103 Z2829 103),(R u103 Z2829 103)⟩,(R Z4163 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4231,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1009,(R Z5136 u126 126),Z1009,Z1009⟩,⟨(R u103 Z2013 103),(R (R Z5691 u106 106) u126 126),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨Z2952,(R (R Z7335 u24 24) u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u1 Z207 1),(R Z4493 u112 112),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u93 Z1299 93),(R Z5254 u120 120),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u124 Z2276 124),Z5992,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3335,(R (R (R Z7671 u24 24) u44 44) u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u12 Z463 12),(R (R Z4767 u72 72) u127 127),(R u12 Z463 12),(R u12 Z463 12)⟩,⟨(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R Z5401 u106 106) u126 126),(R (R (R u93 Z1499 93) u94 94) u95 95),(R (R (R u93 Z1499 93) u94 94) u95 95)⟩,⟨(R u113 Z2515 113),(R (R Z6476 u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3645⟩,⟨⟨(R u80 Z755 80),(R (R Z4883 u72 72) u106 106),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R Z1844 u44 44),(R Z5520 u127 127),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u124 Z2674 124),(R (R (R Z6818 u24 24) u88 88) u92 92),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4278,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 Z1076 93),(R Z5179 u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2045,(R (R Z5772 u106 106) u126 126),Z2045,Z2045⟩,⟨Z3018,(R (R Z7504 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨Z281,(R Z4602 u112 112),Z281,Z281⟩,⟨Z1353,(R Z5299 u120 120),Z1353,Z1353⟩,⟨(R u109 Z2320 109),(R Z6144 u44 44),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3437,Z7742,Z3437,Z3437⟩⟩,⟨⟨(R u12 Z517 12),(R (R Z4795 u72 72) u120 120),(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5426 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2531 49),Z6540,(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3708⟩,⟨⟨Z905,Z5059,Z905,Z905⟩,⟨Z1864,(R Z5558 u127 127),Z1864,Z1864⟩,⟨Z2746,(R Z6849 u44 44),Z2746,Z2746⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4332,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R Z5204 u120 120),Z1140,Z1140⟩,⟨(R u109 Z2128 109),(R (R Z5807 u112 112) u120 120),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u128 (R u124 Z3090 124) 128),(R (R Z7576 u24 24) u88 88),(R u128 (R u124 Z3090 124) 128),(R u128 (R u124 Z3090 124) 128)⟩⟩,⟨⟨Z306,(R Z4680 u120 120),Z306,Z306⟩,⟨Z1380,Z5328,Z1380,Z1380⟩,⟨(R u45 Z2338 45),Z6224,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3496⟩,⟨⟨(R Z563 u76 76),(R (R Z4819 u72 72) u106 106),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨Z1751,(R Z5449 u112 112),Z1751,Z1751⟩,⟨(R u49 Z2578 49),Z6580,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3764⟩,⟨⟨Z933,(R Z5087 u127 127),Z933,Z933⟩,⟨Z1924,(R Z5594 u120 120),Z1924,Z1924⟩,⟨(R Z2785 u126 126),(R (R Z6978 u24 24) u88 88),(R Z2785 u126 126),(R Z2785 u126 126)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4404 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z5226,Z1193,Z1193⟩,⟨Z2220,(R (R Z5855 u112 112) u126 126),Z2220,Z2220⟩,⟨Z3229,(R (R (R Z7645 u24 24) u44 44) u88 88),Z3229,Z3229⟩⟩,⟨⟨Z366,(R (R Z4719 u120 120) u127 127),Z366,Z366⟩,⟨(R (R Z1435 u32 32) u60 60),(R Z5358 u112 112),(R (R Z1435 u32 32) u60 60),(R (R Z1435 u32 32) u60 60)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R Z6404 u24 24) u88 88),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3566⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z4844 u72 72) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u103 Z1809 103),(R Z5495 u120 120),(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨Z2626,Z6696,Z2626,Z2626⟩,Z3820⟩,⟨⟨Z981,(R Z5110 u112 112),Z981,Z981⟩,⟨Z1969,(R Z5639 u120 120),Z1969,Z1969⟩,⟨Z2843,(R (R Z7229 u24 24) u88 88),Z2843,Z2843⟩,(R Z4172 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4237 u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R Z5155 u126 126),Z1019,Z1019⟩,⟨(R u103 Z2022 103),(R Z5696 u126 126),(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2965,(R (R Z7339 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z232 65),(R Z4499 u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R Z5273 u120 120),Z1316,Z1316⟩,⟨(R u45 Z2299 45),(R Z6001 u44 44),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3352,(R (R Z7679 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z475 12),(R Z4771 u72 72),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨(R u29 Z1508 29),(R Z5407 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2519 113),(R Z6496 u92 92),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3656⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R (R Z4888 u72 72) u106 106) u127 127),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨Z1849,(R Z5528 u120 120),Z1849,Z1849⟩,⟨(R u49 Z2694 49),(R (R (R Z6822 u24 24) u44 44) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4296 u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1091,(R (R Z5185 u112 112) u126 126),Z1091,Z1091⟩,⟨Z2049,(R (R Z5781 u112 112) u126 126),Z2049,Z2049⟩,⟨(R u124 Z3028 124),(R (R Z7508 u24 24) u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨Z291,(R Z4613 u126 126),Z291,Z291⟩,⟨(R Z1358 u94 94),(R (R Z5305 u112 112) u126 126),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2324 109),Z6172,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3455,(R Z7752 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z531,(R Z4801 u72 72),Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5431,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2550 113),Z6546,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3722⟩,⟨⟨Z921,(R Z5068 u112 112),Z921,Z921⟩,⟨Z1868,(R (R Z5571 u106 106) u127 127),Z1868,Z1868⟩,⟨Z2750,(R Z6863 u44 44),Z2750,Z2750⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4349 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R Z1146 u94 94),Z5209,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R Z2157 u44 44),(R (R Z5813 u120 120) u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7598 u44 44),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z326 u39 39),(R (R Z4694 u112 112) u120 120),(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1385,(R Z5335 u112 112),Z1385,Z1385⟩,⟨Z2382,(R Z6268 u44 44),Z2382,Z2382⟩,Z3506⟩,⟨⟨(R u12 Z573 12),(R (R Z4825 u72 72) u127 127),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1761,Z5464,Z1761,Z1761⟩,⟨(R u49 Z2589 49),(R Z6604 u44 44),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3771⟩,⟨⟨Z958,Z5093,Z958,Z958⟩,⟨Z1943,(R Z5613 u120 120),Z1943,Z1943⟩,⟨Z2791,(R (R Z7095 u24 24) u88 88),Z2791,Z2791⟩,Z4132⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4436,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R (R Z1199 u88 88) u95 95),(R Z5231 u120 120),(R (R Z1199 u88 88) u95 95),(R (R Z1199 u88 88) u95 95)⟩,⟨Z2225,(R (R Z5862 u126 126) u127 127),Z2225,Z2225⟩,⟨(R Z3235 u64 64),(R (R Z7652 u24 24) u88 88),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4732 u126 126) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u29 Z1472 29),Z5376,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u49 Z2490 49),Z6428,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3585⟩,⟨⟨(R Z693 u16 16),(R Z4859 u72 72),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1821,(R (R Z5501 u112 112) u126 126),Z1821,Z1821⟩,⟨(R Z2649 u60 60),(R (R Z6752 u24 24) u88 88),(R Z2649 u60 60),(R Z2649 u60 60)⟩,Z3829⟩,⟨⟨Z986,Z5115,Z986,Z986⟩,⟨Z1973,(R (R Z5645 u112 112) u126 126),Z1973,Z1973⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7233 u24 24) u88 88),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩,(R Z4184 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4200,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z993,(R Z5123 u120 120),Z993,Z993⟩,⟨(R u103 Z2006 103),(R Z5667 u112 112),(R u103 Z2006 103),(R u103 Z2006 103)⟩,⟨(R u113 Z2921 113),(R Z7265 u44 44),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4456 u120 120),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨(R u29 Z1266 29),Z5241,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2235,Z5930,Z2235,Z2235⟩,⟨Z3320,(R (R Z7661 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z434 65),(R Z4758 u72 72),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1483 29),(R Z5383 u106 106),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u113 Z2508 113),(R (R (R Z6452 u24 24) u88 88) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3620⟩,⟨⟨(R u80 Z712 80),(R (R Z4867 u72 72) u127 127),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1830,Z5511,Z1830,Z1830⟩,⟨(R Z2654 u60 60),Z6771,(R Z2654 u60 60),(R Z2654 u60 60)⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4252 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1038 u88 88),(R Z5163 u126 126),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u103 Z2027 103),(R (R Z5703 u120 120) u126 126),(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R (R Z2997 u106 106) u126 126),(R Z7370 u44 44),(R (R Z2997 u106 106) u126 126),(R (R Z2997 u106 106) u126 126)⟩⟩,⟨⟨Z250,Z4568,Z250,Z250⟩,⟨Z1327,(R Z5283 u126 126),Z1327,Z1327⟩,⟨(R u45 Z2312 45),Z6020,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3392,(R (R Z7698 u44 44) u92 92),Z3392,Z3392⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4780 u72 72) u120 120),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u29 Z1566 29),(R (R Z5414 u120 120) u127 127),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2524 49),(R Z6520 u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3672⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R (R Z4894 u72 72) u112 112) u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1855,(R Z5547 u120 120),Z1855,Z1855⟩,⟨(R u113 Z2720 113),(R Z6831 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4310 u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1117 u24 24),Z5193,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z2083,(R Z5796 u106 106),Z2083,Z2083⟩,⟨Z3041,(R Z7532 u44 44),Z3041,Z3041⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4656 u106 106) u112 112),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1367,Z5314,Z1367,Z1367⟩,⟨(R u45 Z2330 45),Z6196,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3463,(R Z7779 u44 44),Z3463,Z3463⟩⟩,⟨⟨Z556,(R (R Z4808 u72 72) u112 112),Z556,Z556⟩,⟨Z1726,(R Z5439 u120 120),Z1726,Z1726⟩,⟨(R u113 Z2556 113),Z6564,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3756⟩,⟨⟨Z926,Z5074,Z926,Z926⟩,⟨(R Z1894 u39 39),(R (R Z5577 u112 112) u120 120),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2759,(R (R Z6947 u24 24) u88 88),Z2759,Z2759⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4364 u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1169 u24 24),Z5216,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2189,(R (R (R Z5843 u106 106) u112 112) u120 120),Z2189,Z2189⟩,⟨Z3176,(R (R (R (R Z7636 u24 24) u44 44) u88 88) u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4703 u112 112) u126 126),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨(R (R Z1407 u92 92) u95 95),Z5343,(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u45 Z2395 45),Z6288,(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3533⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R (R Z4833 u72 72) u112 112),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R Z1788 u39 39),(R Z5480 u127 127),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u113 Z2605 113),(R Z6636 u44 44),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3794⟩,⟨⟨Z968,(R Z5100 u126 126),Z968,Z968⟩,⟨Z1950,(R Z5623 u126 126),Z1950,Z1950⟩,⟨Z2805,(R (R Z7113 u24 24) u88 88),Z2805,Z2805⟩,Z4151⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4220,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,(R Z5131 u106 106),Z1003,Z1003⟩,⟨(R u103 Z2010 103),(R Z5679 u127 127),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u113 Z2939 113),(R (R (R Z7332 u24 24) u88 88) u92 92),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),(R Z4468 u127 127),(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨(R u93 Z1287 93),(R Z5246 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2239,(R (R Z5984 u24 24) u88 88),Z2239,Z2239⟩,⟨Z3328,(R (R (R Z7668 u24 24) u44 44) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4763 u72 72) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u93 Z1496 93),(R Z5389 u127 127),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6468 u24 24) u44 44) u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3641⟩,⟨⟨(R Z746 u16 16),(R (R Z4872 u72 72) u120 120),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1839 u44 44),(R Z5516 u112 112),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u124 Z2668 124),(R (R Z6806 u24 24) u88 88),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3857⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4268,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u29 Z1044 29),(R (R Z5176 u106 106) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z2041,(R Z5759 u126 126),Z2041,Z2041⟩,⟨Z3015,(R (R (R Z7501 u24 24) u88 88) u92 92),Z3015,Z3015⟩⟩,⟨⟨Z263,(R Z4588 u127 127),Z263,Z263⟩,⟨Z1341,(R (R Z5296 u106 106) u126 126),Z1341,Z1341⟩,⟨(R u109 Z2316 109),(R (R Z6056 u24 24) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3403,(R Z7734 u44 44),Z3403,Z3403⟩⟩,⟨⟨Z512,(R Z4785 u72 72),Z512,Z512⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5422,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2528 49),Z6534,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3690⟩,⟨⟨Z883,(R (R (R Z4900 u72 72) u120 120) u127 127),Z883,Z883⟩,⟨Z1861,(R Z5554 u112 112),Z1861,Z1861⟩,⟨Z2743,(R Z6841 u44 44),Z2743,Z2743⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4318,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5199,Z1127,Z1127⟩,⟨Z2107,(R (R Z5801 u106 106) u127 127),Z2107,Z2107⟩,⟨(R u128 (R u124 Z3083 124) 128),(R (R (R Z7571 u24 24) u44 44) u88 88),(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨Z302,(R (R Z4671 u106 106) u127 127),Z302,Z302⟩,⟨Z1374,(R Z5325 u126 126),Z1374,Z1374⟩,⟨(R u45 Z2335 45),Z6212,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3488,Z7803,Z3488,Z3488⟩⟩,⟨⟨(R Z560 u76 76),(R Z4813 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨Z2575,(R Z6574 u44 44),Z2575,Z2575⟩,Z3761⟩,⟨⟨Z930,(R Z5083 u112 112),Z930,Z930⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z5583 u120 120) u127 127),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨(R (R Z2782 u120 120) u126 126),(R (R (R Z6975 u24 24) u44 44) u88 88),(R (R Z2782 u120 120) u126 126),(R (R Z2782 u120 120) u126 126)⟩,(R (R Z4044 u72 72) u126 126)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4396 u106 106),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1173 u24 24),(R Z5221 u127 127),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨(R Z2212 u44 44),(R (R (R Z5849 u106 106) u120 120) u127 127),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3182 u64 64),(R (R (R Z7641 u24 24) u88 88) u92 92),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z354,(R (R Z4713 u120 120) u126 126),Z354,Z354⟩,⟨(R u12 Z1416 12),(R Z5350 u126 126),(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R Z6360 u92 92),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3542⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4840 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u103 Z1797 103),(R (R Z5492 u106 106) u126 126),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2615 113),Z6664,(R u113 Z2615 113),(R u113 Z2615 113)⟩,Z3811⟩,⟨⟨Z972,Z5106,Z972,Z972⟩,⟨Z1964,(R (R Z5636 u106 106) u126 126),Z1964,Z1964⟩,⟨(R u103 Z2832 103),(R (R Z7203 u24 24) u88 88),(R u103 Z2832 103),(R u103 Z2832 103)⟩,Z4167⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1010 u24 24),(R Z5137 u127 127),(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R u103 Z2015 103),(R (R Z5692 u106 106) u127 127),(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2953,(R (R (R Z7336 u24 24) u44 44) u88 88),Z2953,Z2953⟩⟩,⟨⟨(R u65 Z221 65),(R Z4496 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1304,(R Z5256 u126 126),Z1304,Z1304⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5993,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨Z3337,(R (R Z7673 u24 24) u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z470 12),(R Z4768 u72 72),(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u29 Z1505 29),(R Z5403 u112 112),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2516 113),(R (R Z6480 u24 24) u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3649⟩,⟨⟨(R u80 Z757 80),(R (R (R Z4884 u72 72) u106 106) u112 112),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨Z1846,Z5523,Z1846,Z1846⟩,⟨(R Z2677 u120 120),(R (R Z6819 u24 24) u88 88),(R Z2677 u120 120),(R Z2677 u120 120)⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4280,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1077 93),(R Z5181 u126 126),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2046,(R (R Z5773 u106 106) u127 127),Z2046,Z2046⟩,⟨Z3019,(R (R (R Z7505 u24 24) u44 44) u88 88),Z3019,Z3019⟩⟩,⟨⟨Z282,(R Z4604 u112 112),Z282,Z282⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z5301 u126 126),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R u109 Z2321 109),Z6148,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3451,Z7743,Z3451,Z3451⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z4798 u72 72) u127 127),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5427 u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2532 49),(R Z6541 u44 44),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3710⟩,⟨⟨Z906,Z5060,Z906,Z906⟩,⟨Z1865,(R (R Z5567 u106 106) u112 112),Z1865,Z1865⟩,⟨Z2747,Z6850,Z2747,Z2747⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4333,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1142 u88 88) u94 94),(R Z5206 u126 126),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R Z2133 u106 106),(R (R Z5809 u112 112) u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u128 (R u124 Z3095 124) 128),(R (R Z7581 u44 44) u92 92),(R u128 (R u124 Z3095 124) 128),(R u128 (R u124 Z3095 124) 128)⟩⟩,⟨⟨Z308,(R Z4688 u126 126),Z308,Z308⟩,⟨Z1381,Z5330,Z1381,Z1381⟩,⟨(R u45 Z2339 45),(R (R Z6248 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3498⟩,⟨⟨Z564,(R Z4820 u72 72),Z564,Z564⟩,⟨Z1754,(R Z5450 u120 120),Z1754,Z1754⟩,⟨(R u49 Z2579 49),Z6584,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3765⟩,⟨⟨Z934,Z5088,Z934,Z934⟩,⟨Z1936,(R Z5596 u126 126),Z1936,Z1936⟩,⟨(R (R Z2786 u120 120) u126 126),(R (R Z7041 u24 24) u88 88),(R (R Z2786 u120 120) u126 126),(R (R Z2786 u120 120) u126 126)⟩,Z4124⟩⟩,⟨⟨⟨Z141,(R Z4408 u120 120),Z141,Z141⟩,⟨(R (R Z1195 u88 88) u95 95),(R Z5228 u106 106),(R (R Z1195 u88 88) u95 95),(R (R Z1195 u88 88) u95 95)⟩,⟨Z2222,(R (R Z5856 u112 112) u127 127),Z2222,Z2222⟩,⟨(R Z3232 u64 64),(R (R Z7646 u24 24) u88 88),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R (R Z4720 u120 120) u127 127),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨(R u29 Z1468 29),(R Z5362 u127 127),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6408 u92 92),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3569⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z4845 u72 72) u120 120),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1815,(R Z5497 u126 126),Z1815,Z1815⟩,⟨Z2628,(R (R Z6719 u24 24) u88 88),Z2628,Z2628⟩,Z3823⟩,⟨⟨Z983,(R Z5111 u120 120),Z983,Z983⟩,⟨Z1970,(R Z5641 u126 126),Z1970,Z1970⟩,⟨Z2846,(R (R Z7230 u24 24) u88 88),Z2846,Z2846⟩,(R Z4173 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4240 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R Z5156 u127 127),Z1025,Z1025⟩,⟨(R u103 Z2023 103),(R Z5697 u127 127),(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨Z2966,(R Z7345 u92 92),Z2966,Z2966⟩⟩,⟨⟨(R u65 Z233 65),(R Z4508 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1318,(R Z5275 u126 126),Z1318,Z1318⟩,⟨(R u45 Z2302 45),(R Z6004 u44 44),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3375,(R (R Z7680 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨Z478,(R Z4775 u72 72),Z478,Z478⟩,⟨(R u29 Z1509 29),(R (R Z5408 u112 112) u120 120),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2520 113),(R Z6500 u92 92),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3661⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4889 u72 72) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1850,(R Z5530 u126 126),Z1850,Z1850⟩,⟨(R u113 Z2708 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3877⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4298 u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1095,(R (R Z5186 u112 112) u127 127),Z1095,Z1095⟩,⟨Z2050,(R (R Z5782 u112 112) u127 127),Z2050,Z2050⟩,⟨(R u124 Z3029 124),(R (R Z7509 u24 24) u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z292,(R Z4616 u126 126),Z292,Z292⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z5306 u112 112) u127 127),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u109 Z2325 109),Z6180,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3456,(R Z7769 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z550,(R Z4803 u72 72),Z550,Z550⟩,⟨Z1712,Z5433,Z1712,Z1712⟩,⟨(R u113 Z2552 113),Z6548,(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3724⟩,⟨⟨Z922,(R Z5069 u120 120),Z922,Z922⟩,⟨Z1869,(R Z5572 u112 112),Z1869,Z1869⟩,⟨Z2752,(R (R Z6889 u24 24) u88 88),Z2752,Z2752⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4350 u112 112),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5210,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R Z2158 u44 44),(R (R Z5816 u126 126) u127 127),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7606,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z340,(R (R Z4695 u112 112) u120 120),Z340,Z340⟩,⟨Z1400,(R Z5338 u126 126),Z1400,Z1400⟩,⟨(R u45 Z2383 45),Z6272,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3512⟩,⟨⟨(R u12 Z579 12),(R Z4828 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R Z1762 u106 106),(R Z5474 u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2590 49),Z6606,(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3773⟩,⟨⟨Z959,(R Z5095 u106 106),Z959,Z959⟩,⟨Z1945,(R Z5616 u127 127),Z1945,Z1945⟩,⟨Z2792,(R (R (R Z7107 u24 24) u88 88) u92 92),Z2792,Z2792⟩,Z4135⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4444 u106 106),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R Z1200 u95 95),(R Z5233 u126 126),(R Z1200 u95 95),(R Z1200 u95 95)⟩,⟨Z2229,(R (R (R Z5864 u112 112) u120 120) u126 126),Z2229,Z2229⟩,⟨Z3237,(R (R (R Z7653 u24 24) u44 44) u88 88),Z3237,Z3237⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R Z4753 u72 72),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u29 Z1473 29),(R Z5377 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u49 Z2492 49),Z6432,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3589⟩,⟨⟨(R Z694 u16 16),(R (R Z4861 u72 72) u106 106),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1822,(R (R Z5502 u112 112) u127 127),Z1822,Z1822⟩,⟨(R Z2650 u60 60),Z6756,(R Z2650 u60 60),(R Z2650 u60 60)⟩,Z3830⟩,⟨⟨Z988,Z5118,Z988,Z988⟩,⟨Z1974,(R (R Z5646 u112 112) u127 127),Z1974,Z1974⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7235 u24 24) u88 88),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩,(R Z4187 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4208,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z997,(R Z5125 u126 126),Z997,Z997⟩,⟨(R u103 Z2007 103),(R Z5668 u120 120),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u113 Z2928 113),(R Z7273 u44 44),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4462 u126 126),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1278,(R Z5242 u112 112),Z1278,Z1278⟩,⟨Z2236,Z5960,Z2236,Z2236⟩,⟨Z3325,(R (R Z7662 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),(R Z4759 u72 72),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1493 93),(R Z5385 u112 112),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u113 Z2509 113),(R (R Z6456 u24 24) u88 88),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3632⟩,⟨⟨(R Z722 u94 94),(R (R Z4869 u72 72) u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1831,Z5512,Z1831,Z1831⟩,⟨(R u124 Z2662 124),Z6774,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3852⟩⟩,⟨⟨⟨Z35,Z4254,Z35,Z35⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z5164 u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u103 Z2028 103),(R (R Z5704 u120 120) u127 127),(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨Z2999,Z7371,Z2999,Z2999⟩⟩,⟨⟨Z259,(R Z4572 u112 112),Z259,Z259⟩,⟨Z1328,(R Z5284 u127 127),Z1328,Z1328⟩,⟨(R u109 Z2313 109),Z6024,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3393,(R (R Z7705 u44 44) u92 92),Z3393,Z3393⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4782 u72 72) u126 126),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u29 Z1567 29),(R (R Z5417 u126 126) u127 127),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2525 49),(R Z6524 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3675⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4896 u72 72) u112 112) u126 126),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1858,(R Z5549 u126 126),Z1858,Z1858⟩,⟨Z2731,(R (R Z6832 u44 44) u92 92),Z2731,Z2731⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4312 u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1118 u24 24),Z5194,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨(R u45 Z2084 45),(R (R Z5797 u106 106) u112 112),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3045,(R (R (R Z7567 u24 24) u88 88) u92 92),Z3045,Z3045⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4660 u106 106) u120 120),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1368,Z5317,Z1368,Z1368⟩,⟨(R u45 Z2331 45),Z6200,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3464,(R Z7780 u44 44),Z3464,Z3464⟩⟩,⟨⟨Z557,(R (R Z4809 u72 72) u120 120),Z557,Z557⟩,⟨Z1727,(R Z5441 u126 126),Z1727,Z1727⟩,⟨(R u113 Z2557 113),Z6570,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3758⟩,⟨⟨Z927,Z5075,Z927,Z927⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z5579 u112 112) u126 126),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2770,(R Z6952 u44 44),Z2770,Z2770⟩,(R (R Z4031 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4368 u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1170 u24 24),(R Z5217 u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2209,(R (R (R Z5845 u106 106) u112 112) u126 126),Z2209,Z2209⟩,⟨(R Z3179 u64 64),(R (R (R Z7637 u24 24) u88 88) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4704 u112 112) u126 126),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5345 u106 106),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u45 Z2398 45),Z6352,(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3536⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R Z4834 u72 72) u120 120),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨Z1789,(R Z5488 u106 106),Z1789,Z1789⟩,⟨(R u113 Z2612 113),(R Z6640 u44 44),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3797⟩,⟨⟨Z969,(R Z5101 u127 127),Z969,Z969⟩,⟨Z1951,(R Z5624 u127 127),Z1951,Z1951⟩,⟨Z2809,(R (R Z7116 u24 24) u88 88),Z2809,Z2809⟩,Z4152⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4227 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,(R Z5133 u112 112),Z1004,Z1004⟩,⟨(R u103 Z2011 103),(R (R Z5688 u106 106) u112 112),(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨Z2942,(R (R Z7333 u24 24) u88 88),Z2942,Z2942⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4476,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R u93 Z1292 93),Z5249,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2240,(R Z5988 u92 92),Z2240,Z2240⟩,⟨Z3331,(R (R (R Z7669 u24 24) u44 44) u88 88),Z3331,Z3331⟩⟩,⟨⟨Z455,(R (R Z4764 u72 72) u120 120),Z455,Z455⟩,⟨(R u93 Z1497 93),(R (R Z5398 u106 106) u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u113 Z2513 113),(R (R Z6472 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3642⟩,⟨⟨(R Z747 u16 16),(R (R Z4874 u72 72) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1840 u44 44),(R Z5517 u120 120),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u124 Z2669 124),(R Z6807 u92 92),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4273,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u29 Z1057 29),(R (R Z5177 u106 106) u127 127),(R u29 Z1057 29),(R u29 Z1057 29)⟩,⟨Z2043,(R (R Z5769 u106 106) u112 112),Z2043,Z2043⟩,⟨Z3016,(R (R Z7502 u24 24) u88 88),Z3016,Z3016⟩⟩,⟨⟨Z267,(R Z4596 u106 106),Z267,Z267⟩,⟨Z1342,(R (R Z5297 u106 106) u127 127),Z1342,Z1342⟩,⟨(R u109 Z2318 109),Z6108,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3432,Z7735,Z3432,Z3432⟩⟩,⟨⟨(R u12 Z513 12),(R Z4789 u72 72),(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5424 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2529 49),Z6536,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3699⟩,⟨⟨Z894,(R (R (R Z4903 u72 72) u126 126) u127 127),Z894,Z894⟩,⟨Z1862,(R Z5555 u120 120),Z1862,Z1862⟩,⟨Z2744,Z6842,Z2744,Z2744⟩,Z3886⟩⟩,⟨⟨⟨Z88,Z4320,Z88,Z88⟩,⟨Z1128,(R Z5201 u106 106),Z1128,Z1128⟩,⟨(R u109 Z2121 109),(R Z5805 u126 126),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u128 (R u124 Z3084 124) 128),(R (R Z7572 u24 24) u88 88),(R u128 (R u124 Z3084 124) 128),(R u128 (R u124 Z3084 124) 128)⟩⟩,⟨⟨Z303,(R (R Z4672 u106 106) u127 127),Z303,Z303⟩,⟨Z1375,(R Z5326 u127 127),Z1375,Z1375⟩,⟨(R u45 Z2336 45),Z6216,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3489,Z7805,Z3489,Z3489⟩⟩,⟨⟨(R Z561 u76 76),(R Z4814 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨Z1736,(R Z5447 u106 106),Z1736,Z1736⟩,⟨(R u49 Z2576 49),(R Z6576 u44 44),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3762⟩,⟨⟨Z931,(R Z5084 u120 120),Z931,Z931⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z5586 u126 126) u127 127),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨(R Z2783 u120 120),(R (R Z6976 u24 24) u88 88),(R Z2783 u120 120),(R Z2783 u120 120)⟩,(R (R Z4047 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4400,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1186,Z5222,Z1186,Z1186⟩,⟨Z2217,(R (R (R Z5852 u106 106) u126 126) u127 127),Z2217,Z2217⟩,⟨Z3183,(R (R Z7643 u24 24) u88 88),Z3183,Z3183⟩⟩,⟨⟨Z357,(R (R Z4716 u120 120) u126 126),Z357,Z357⟩,⟨(R u12 Z1421 12),(R Z5351 u127 127),(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6384,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3559⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4842 u72 72) u106 106),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨Z1799,(R (R Z5493 u106 106) u127 127),Z1799,Z1799⟩,⟨(R u113 Z2616 113),Z6668,(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3813⟩,⟨⟨Z979,(R Z5108 u106 106),Z979,Z979⟩,⟨Z1965,(R (R Z5637 u106 106) u127 127),Z1965,Z1965⟩,⟨(R (R Z2835 u120 120) u127 127),(R (R Z7215 u24 24) u88 88),(R (R Z2835 u120 120) u127 127),(R (R Z2835 u120 120) u127 127)⟩,(R Z4170 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4235 u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1015 u24 24),(R Z5152 u112 112),(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨(R u103 Z2016 103),(R Z5693 u112 112),(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2963,(R (R Z7337 u24 24) u88 88),Z2963,Z2963⟩⟩,⟨⟨(R u65 Z226 65),(R Z4497 u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R Z5257 u127 127),Z1307,Z1307⟩,⟨(R u45 Z2297 45),Z5996,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3341,(R (R Z7674 u24 24) u88 88),Z3341,Z3341⟩⟩,⟨⟨(R u12 Z471 12),(R Z4769 u72 72),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u29 Z1506 29),(R Z5404 u120 120),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2517 113),(R (R Z6484 u24 24) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3651⟩,⟨⟨(R Z776 u95 95),(R (R (R Z4885 u72 72) u106 106) u120 120),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1847,Z5526,Z1847,Z1847⟩,⟨(R u49 Z2682 49),(R (R Z6820 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4292,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u93 Z1082 93),(R Z5182 u127 127),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z2047,(R Z5775 u120 120),Z2047,Z2047⟩,⟨(R Z3021 u60 60),(R (R Z7506 u24 24) u88 88),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z283,(R Z4605 u120 120),Z283,Z283⟩,⟨(R (R Z1355 u92 92) u94 94),(R Z5302 u127 127),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u109 Z2322 109),Z6152,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3452,(R Z7748 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u12 Z519 12),(R Z4799 u72 72),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5429 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2548,(R Z6542 u44 44),Z2548,Z2548⟩,Z3716⟩,⟨⟨Z907,Z5064,Z907,Z907⟩,⟨Z1866,(R (R Z5568 u106 106) u120 120),Z1866,Z1866⟩,⟨Z2748,(R Z6856 u44 44),Z2748,Z2748⟩,(R Z3984 u72 72)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4336,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5207 u127 127),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2144,(R (R Z5810 u112 112) u127 127),Z2144,Z2144⟩,⟨(R u124 (R Z3102 u92 92) 124),(R Z7590 u44 44),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨(R Z322 u39 39),(R Z4692 u127 127),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1383,(R Z5333 u106 106),Z1383,Z1383⟩,⟨(R u109 Z2364 109),Z6256,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3503⟩,⟨⟨(R u12 Z567 12),(R (R Z4821 u72 72) u112 112),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R Z1759 u106 106),(R Z5452 u126 126),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u49 Z2586 49),Z6588,(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3767⟩,⟨⟨Z936,Z5089,Z936,Z936⟩,⟨Z1937,(R Z5597 u127 127),Z1937,Z1937⟩,⟨Z2787,(R (R Z7056 u24 24) u88 88),Z2787,Z2787⟩,Z4126⟩⟩,⟨⟨⟨(R u12 Z146 12),(R Z4416 u126 126),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R (R Z1196 u88 88) u95 95),Z5229,(R (R Z1196 u88 88) u95 95),(R (R Z1196 u88 88) u95 95)⟩,⟨Z2223,(R (R Z5858 u120 120) u126 126),Z2223,Z2223⟩,⟨(R Z3233 u64 64),(R (R Z7647 u24 24) u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z375 u16 16),(R (R Z4729 u126 126) u127 127),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1470 29),Z5373,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6412,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3572⟩,⟨⟨Z671,(R (R Z4847 u72 72) u126 126),Z671,Z671⟩,⟨Z1818,(R Z5498 u127 127),Z1818,Z1818⟩,⟨Z2641,Z6732,Z2641,Z2641⟩,Z3826⟩,⟨⟨Z984,(R Z5113 u126 126),Z984,Z984⟩,⟨Z1971,(R Z5642 u127 127),Z1971,Z1971⟩,⟨Z2852,(R (R (R Z7231 u24 24) u44 44) u88 88),Z2852,Z2852⟩,(R Z4175 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4247 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,Z5159,Z1031,Z1031⟩,⟨(R u103 Z2024 103),(R (R Z5698 u112 112) u120 120),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R Z2970 u60 60),(R Z7355 u44 44),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z244,(R Z4511 u127 127),Z244,Z244⟩,⟨Z1321,Z5279,Z1321,Z1321⟩,⟨(R u45 Z2303 45),Z6008,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3384,(R (R Z7683 u24 24) u88 88),Z3384,Z3384⟩⟩,⟨⟨Z491,(R (R Z4777 u72 72) u106 106),Z491,Z491⟩,⟨(R u29 Z1510 29),(R (R Z5410 u112 112) u126 126),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2521 113),(R (R Z6508 u44 44) u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3665⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4890 u72 72) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1851,(R Z5531 u127 127),Z1851,Z1851⟩,⟨(R u113 Z2713 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4300 u120 120),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1101,(R (R Z5188 u120 120) u126 126),Z1101,Z1101⟩,⟨(R Z2051 u39 39),(R (R Z5784 u120 120) u126 126),(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u124 Z3033 124),(R (R Z7510 u24 24) u88 88),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨Z293,(R Z4617 u127 127),Z293,Z293⟩,⟨Z1360,(R (R Z5308 u120 120) u126 126),Z1360,Z1360⟩,⟨(R u109 Z2326 109),(R (R Z6187 u24 24) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3458,Z7770,Z3458,Z3458⟩⟩,⟨⟨Z551,(R Z4804 u72 72),Z551,Z551⟩,⟨Z1723,Z5434,Z1723,Z1723⟩,⟨(R u113 Z2553 113),Z6552,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3733⟩,⟨⟨Z923,(R Z5071 u126 126),Z923,Z923⟩,⟨Z1870,(R Z5573 u120 120),Z1870,Z1870⟩,⟨Z2754,Z6901,Z2754,Z2754⟩,(R Z4012 u72 72)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4351 u112 112),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,Z5212,Z1148,Z1148⟩,⟨(R Z2159 u44 44),(R (R Z5838 u106 106) u112 112),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7633 u24 24) u88 88) u92 92),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4696 u112 112) u120 120),(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1401,(R Z5339 u127 127),Z1401,Z1401⟩,⟨(R u45 Z2385 45),Z6276,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3527⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4829 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R Z1763 u106 106),(R Z5476 u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2591 49),Z6608,(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3774⟩,⟨⟨Z960,Z5096,Z960,Z960⟩,⟨Z1946,(R Z5618 u106 106),Z1946,Z1946⟩,⟨Z2794,(R (R Z7110 u24 24) u88 88),Z2794,Z2794⟩,Z4136⟩⟩,⟨⟨⟨Z164,(R Z4451 u112 112),Z164,Z164⟩,⟨Z1254,(R Z5234 u127 127),Z1254,Z1254⟩,⟨Z2230,(R (R (R Z5865 u112 112) u120 120) u127 127),Z2230,Z2230⟩,⟨Z3317,(R (R Z7654 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨Z406,(R Z4754 u72 72),Z406,Z406⟩,⟨(R u29 Z1474 29),(R Z5378 u120 120),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u49 Z2505 49),Z6436,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3591⟩,⟨⟨(R Z695 u16 16),(R (R Z4863 u72 72) u112 112),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1824,(R (R Z5504 u120 120) u126 126),Z1824,Z1824⟩,⟨Z2651,Z6758,Z2651,Z2651⟩,Z3842⟩,⟨⟨Z989,(R Z5120 u106 106),Z989,Z989⟩,⟨Z1975,(R (R Z5648 u120 120) u126 126),Z1975,Z1975⟩,⟨(R (R Z2866 u24 24) u64 64),(R Z7240 u92 92),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩,(R Z4188 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4215,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z998,(R Z5126 u127 127),Z998,Z998⟩,⟨(R u103 Z2008 103),(R Z5676 u120 120),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u113 Z2933 113),(R (R Z7308 u24 24) u88 88),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4464 u126 126),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5243 u120 120),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2237,Z5964,Z2237,Z2237⟩,⟨Z3326,(R (R Z7663 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4761 u72 72) u106 106),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1494 93),(R Z5386 u120 120),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u113 Z2510 113),(R (R Z6460 u24 24) u88 88),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3633⟩,⟨⟨Z724,(R Z4870 u72 72),Z724,Z724⟩,⟨Z1834,(R Z5514 u106 106),Z1834,Z1834⟩,⟨(R u124 Z2663 124),(R (R Z6794 u24 24) u88 88),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4256,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5173 u106 106) u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u103 Z2029 103),(R (R Z5707 u126 126) u127 127),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨Z3011,(R (R Z7489 u24 24) u88 88),Z3011,Z3011⟩⟩,⟨⟨Z261,(R Z4576 u120 120),Z261,Z261⟩,⟨Z1330,(R (R Z5293 u106 106) u112 112),Z1330,Z1330⟩,⟨(R u109 Z2314 109),Z6036,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3395,(R Z7706 u92 92),Z3395,Z3395⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4783 u72 72) u127 127),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1568 29),Z5418,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2526 49),(R Z6528 u92 92),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3677⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4897 u72 72) u112 112) u127 127),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z5552 u106 106),Z1859,Z1859⟩,⟨Z2734,Z6839,Z2734,Z2734⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4313,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1119 u24 24),Z5195,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨(R u45 Z2089 45),(R (R Z5798 u106 106) u120 120),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R Z3051 u127 127),(R (R Z7568 u24 24) u88 88),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z299 u72 72),(R (R Z4667 u106 106) u126 126),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1369,(R Z5322 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2332 45),Z6204,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3465,(R Z7797 u44 44),Z3465,Z3465⟩⟩,⟨⟨Z558,(R (R Z4811 u72 72) u126 126),Z558,Z558⟩,⟨Z1729,(R Z5442 u127 127),Z1729,Z1729⟩,⟨(R u113 Z2558 113),Z6572,(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3759⟩,⟨⟨Z928,Z5078,Z928,Z928⟩,⟨(R u109 Z1905 109),(R (R Z5580 u112 112) u127 127),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2779,(R (R (R Z6971 u24 24) u88 88) u92 92),Z2779,Z2779⟩,(R (R Z4032 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4372,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1171 u24 24),(R Z5218 u120 120),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨(R Z2210 u44 44),(R (R (R Z5846 u106 106) u112 112) u127 127),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3180 u64 64),(R (R (R Z7638 u24 24) u88 88) u92 92),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u103 Z346 103),(R (R Z4707 u112 112) u127 127),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨(R (R Z1409 u92 92) u95 95),(R Z5347 u112 112),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6354 u24 24) u88 88),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3538⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4836 u72 72) u126 126),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R Z1791 u39 39),(R (R Z5489 u106 106) u112 112),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u113 Z2613 113),Z6656,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3800⟩,⟨⟨Z970,Z5102,Z970,Z970⟩,⟨Z1961,(R (R Z5633 u106 106) u112 112),Z1961,Z1961⟩,⟨(R Z2810 u39 39),(R (R Z7176 u24 24) u88 88),(R Z2810 u39 39),(R Z2810 u39 39)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4228 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,(R Z5134 u120 120),Z1005,Z1005⟩,⟨(R u103 Z2012 103),(R (R Z5689 u106 106) u120 120),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨Z2946,(R (R Z7334 u24 24) u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u1 Z195 1),Z4492,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1293 93),(R Z5253 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2241,Z5989,Z2241,Z2241⟩,⟨Z3333,(R (R (R Z7670 u24 24) u44 44) u88 88),Z3333,Z3333⟩⟩,⟨⟨Z459,(R (R Z4766 u72 72) u126 126),Z459,Z459⟩,⟨(R u93 Z1498 93),(R (R Z5399 u106 106) u120 120),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u113 Z2514 113),(R (R Z6473 u24 24) u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3644⟩,⟨⟨(R Z748 u16 16),(R (R Z4875 u72 72) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R Z1843 u44 44),(R Z5519 u126 126),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2670,(R Z6811 u44 44),Z2670,Z2670⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4277,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1070 93),(R Z5178 u112 112),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z2044,(R (R Z5770 u106 106) u120 120),Z2044,Z2044⟩,⟨Z3017,(R (R Z7503 u24 24) u88 88),Z3017,Z3017⟩⟩,⟨⟨Z270,Z4600,Z270,Z270⟩,⟨Z1343,(R Z5298 u112 112),Z1343,Z1343⟩,⟨(R u109 Z2319 109),(R (R Z6124 u24 24) u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3434,(R Z7741 u44 44),Z3434,Z3434⟩⟩,⟨⟨(R u12 Z515 12),(R (R Z4794 u72 72) u112 112),(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5425,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2530 49),Z6538,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3703⟩,⟨⟨Z903,Z5058,Z903,Z903⟩,⟨Z1863,(R Z5557 u126 126),Z1863,Z1863⟩,⟨Z2745,Z6848,Z2745,Z2745⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4329,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1131,(R Z5203 u112 112),Z1131,Z1131⟩,⟨(R u109 Z2122 109),(R Z5806 u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u128 (R u124 Z3089 124) 128),(R (R Z7573 u24 24) u88 88),(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨Z305,(R Z4676 u112 112),Z305,Z305⟩,⟨Z1376,Z5327,Z1376,Z1376⟩,⟨(R u45 Z2337 45),Z6220,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3493,Z7806,Z3493,Z3493⟩⟩,⟨⟨(R Z562 u76 76),(R Z4817 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1737,Z5448,Z1737,Z1737⟩,⟨(R u49 Z2577 49),Z6578,(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3763⟩,⟨⟨Z932,(R Z5086 u126 126),Z932,Z932⟩,⟨(R u109 Z1917 109),(R Z5593 u112 112),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R (R Z2784 u120 120) u126 126),(R (R Z6977 u24 24) u88 88),(R (R Z2784 u120 120) u126 126),(R (R Z2784 u120 120) u126 126)⟩,(R (R Z4048 u72 72) u127 127)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4402 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1187,Z5223,Z1187,Z1187⟩,⟨Z2219,(R (R Z5853 u112 112) u120 120),Z2219,Z2219⟩,⟨Z3228,(R (R Z7644 u24 24) u88 88),Z3228,Z3228⟩⟩,⟨⟨Z360,(R (R Z4717 u120 120) u127 127),Z360,Z360⟩,⟨(R u12 Z1427 12),Z5353,(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6392,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3564⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4843 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u103 Z1808 103),(R Z5494 u112 112),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u113 Z2617 113),Z6680,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3818⟩,⟨⟨Z980,Z5109,Z980,Z980⟩,⟨Z1966,(R Z5638 u112 112),Z1966,Z1966⟩,⟨Z2841,(R (R (R Z7227 u24 24) u88 88) u92 92),Z2841,Z2841⟩,(R Z4171 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4236 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R Z5153 u120 120),Z1018,Z1018⟩,⟨(R u103 Z2021 103),(R Z5694 u120 120),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2964,(R (R Z7338 u24 24) u88 88),Z2964,Z2964⟩⟩,⟨⟨(R u65 Z227 65),(R Z4498 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R Z5272 u112 112),Z1309,Z1309⟩,⟨(R u45 Z2298 45),Z6000,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3351,(R (R Z7678 u24 24) u88 88),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z472 12),(R Z4770 u72 72),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨(R u29 Z1507 29),(R Z5406 u126 126),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2518 113),(R (R Z6488 u24 24) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3654⟩,⟨⟨(R u96 (R u80 Z806 80) 96),(R (R (R Z4887 u72 72) u106 106) u126 126),(R u96 (R u80 Z806 80) 96),(R u96 (R u80 Z806 80) 96)⟩,⟨Z1848,(R Z5527 u112 112),Z1848,Z1848⟩,⟨(R u49 Z2693 49),(R (R Z6821 u24 24) u88 88),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4294 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1083 93),(R (R Z5183 u112 112) u120 120),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z2048,(R (R Z5779 u112 112) u120 120),Z2048,Z2048⟩,⟨(R Z3023 u60 60),(R (R Z7507 u24 24) u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z290,(R Z4608 u120 120),Z290,Z290⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z5303 u112 112) u120 120),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u109 Z2323 109),Z6160,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3454,(R Z7751 u44 44),Z3454,Z3454⟩⟩,⟨⟨(R u12 Z522 12),(R Z4800 u72 72),(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5430 u127 127),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2549 113),(R Z6544 u44 44),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3719⟩,⟨⟨Z920,(R Z5066 u106 106),Z920,Z920⟩,⟨Z1867,(R (R Z5570 u106 106) u126 126),Z1867,Z1867⟩,⟨Z2749,Z6857,Z2749,Z2749⟩,(R Z3986 u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4344 u106 106),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5208,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2156,(R (R Z5812 u120 120) u126 126),Z2156,Z2156⟩,⟨Z3105,Z7597,Z3105,Z3105⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4693 u112 112) u120 120),(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1384,Z5334,Z1384,Z1384⟩,⟨(R (R (R Z2381 u106 106) u112 112) u126 126),Z6260,(R (R (R Z2381 u106 106) u112 112) u126 126),(R (R (R Z2381 u106 106) u112 112) u126 126)⟩,Z3505⟩,⟨⟨(R u12 Z568 12),(R (R Z4824 u72 72) u126 126),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R Z1760 u106 106),(R Z5453 u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u49 Z2587 49),Z6596,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3769⟩,⟨⟨Z941,Z5090,Z941,Z941⟩,⟨Z1940,(R Z5612 u112 112),Z1940,Z1940⟩,⟨Z2789,(R (R Z7083 u24 24) u88 88),Z2789,Z2789⟩,Z4128⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4420 u127 127),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R (R Z1198 u88 88) u95 95),(R Z5230 u112 112),(R (R Z1198 u88 88) u95 95),(R (R Z1198 u88 88) u95 95)⟩,⟨Z2224,(R (R Z5859 u120 120) u127 127),Z2224,Z2224⟩,⟨(R Z3234 u64 64),(R (R Z7648 u24 24) u88 88),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z4731 u126 126) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u29 Z1471 29),(R Z5375 u106 106),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),Z6416,(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,Z3575⟩,⟨⟨(R Z692 u16 16),(R (R Z4848 u72 72) u127 127),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨Z1819,(R (R Z5499 u112 112) u120 120),Z1819,Z1819⟩,⟨Z2647,(R (R Z6736 u24 24) u88 88),Z2647,Z2647⟩,Z3827⟩,⟨⟨Z985,(R Z5114 u127 127),Z985,Z985⟩,⟨Z1972,(R (R Z5643 u112 112) u120 120),Z1972,Z1972⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7232 u24 24) u88 88),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩,(R Z4176 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4248 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z5160 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u103 Z2025 103),(R (R Z5700 u112 112) u126 126),(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u124 Z2976 124),(R Z7363 u44 44),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z247,Z4556,Z247,Z247⟩,⟨Z1322,(R Z5280 u112 112),Z1322,Z1322⟩,⟨(R u45 Z2304 45),Z6012,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3385,(R (R Z7690 u44 44) u92 92),Z3385,Z3385⟩⟩,⟨⟨Z502,(R Z4778 u72 72),Z502,Z502⟩,⟨(R u29 Z1564 29),(R (R Z5411 u112 112) u127 127),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2522,(R Z6512 u92 92),Z2522,Z2522⟩,Z3668⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4892 u72 72) u126 126),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1853,(R Z5544 u106 106),Z1853,Z1853⟩,⟨(R u113 Z2714 113),(R (R Z6825 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4306 u126 126),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1114,(R (R Z5189 u120 120) u127 127),Z1114,Z1114⟩,⟨(R u103 Z2057 103),(R (R Z5785 u120 120) u127 127),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨(R u124 Z3034 124),(R (R Z7515 u44 44) u92 92),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨(R Z294 u72 72),(R Z4620 u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1362,(R (R Z5309 u120 120) u127 127),Z1362,Z1362⟩,⟨(R u109 Z2328 109),(R (R Z6188 u24 24) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,Z7774,Z3460,Z3460⟩⟩,⟨⟨Z554,(R (R Z4806 u72 72) u106 106),Z554,Z554⟩,⟨Z1724,(R Z5436 u106 106),Z1724,Z1724⟩,⟨(R u113 Z2554 113),Z6556,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3735⟩,⟨⟨Z924,(R Z5072 u127 127),Z924,Z924⟩,⟨Z1871,(R Z5575 u126 126),Z1871,Z1871⟩,⟨Z2755,(R (R Z6920 u24 24) u88 88),Z2755,Z2755⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4352 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1160,Z5213,Z1160,Z1160⟩,⟨(R Z2160 u44 44),(R (R Z5839 u106 106) u120 120),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R (R Z7634 u24 24) u88 88) u92 92),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4701 u112 112) u126 126),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1402,Z5340,Z1402,Z1402⟩,⟨(R u45 Z2386 45),Z6280,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3528⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R (R Z4831 u72 72) u106 106),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1765,(R Z5477 u120 120),Z1765,Z1765⟩,⟨(R u113 Z2602 113),Z6620,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3782⟩,⟨⟨Z962,(R Z5097 u112 112),Z962,Z962⟩,⟨Z1947,(R Z5620 u112 112),Z1947,Z1947⟩,⟨Z2796,(R (R (R Z7111 u24 24) u44 44) u88 88),Z2796,Z2796⟩,Z4140⟩⟩,⟨⟨⟨Z177,(R Z4452 u112 112),Z177,Z177⟩,⟨(R u29 Z1255 29),Z5235,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2231,(R (R (R Z5868 u112 112) u126 126) u127 127),Z2231,Z2231⟩,⟨Z3318,(R (R Z7656 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z414 1),(R Z4755 u72 72),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1475 29),(R Z5380 u126 126),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u113 Z2506 113),Z6440,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3596⟩,⟨⟨(R u80 Z708 80),(R (R Z4864 u72 72) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1825,(R (R Z5505 u120 120) u127 127),Z1825,Z1825⟩,⟨(R Z2652 u60 60),(R (R Z6767 u24 24) u88 88),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3845⟩,⟨⟨Z991,Z5121,Z991,Z991⟩,⟨Z1976,(R (R Z5649 u120 120) u127 127),Z1976,Z1976⟩,⟨(R u49 Z2895 49),(R Z7250 u44 44),(R u49 Z2895 49),(R u49 Z2895 49)⟩,Z4190⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27377 ok27377)
