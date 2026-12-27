import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s41802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 1071964473856475204) (lf 57349)) (node (lf 127554691580068) (lf 1135014320159031342) (lf 1153051260267364422) (lf 127554691580068)) (node (lf 130306155323595) (lf 7527046286976412385308) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 1144014369366589494) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624254603) (lf 3375457) (lf 1108016360619688046) (lf 13624254603)) (node (lf 12282388627) (lf 954873085252239432) (lf 12282388627) (lf 12282388627)) (node (lf 1531287650685304900) (lf 7379517371482252951582) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16309182643) (lf 138005084799003) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801122323) (lf 107214061830190) (lf 140753863868424) (lf 46732801122323)) (node (lf 1400987) (lf 1116979578671136798) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1116998271979421736) (lf 14832804045) (lf 14832804045)) (node (lf 9372063017957968363734) (lf 738675560569667598) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 1351717) (lf 878301993499017246) (lf 8560226089090658467876) (lf 1351717)) (node (lf 8412634141899923931268) (lf 12886081614) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 9371909854331165917228) (lf 7315726437) (lf 7315726437)) (node (lf 141304358969537) (lf 936838887815544859) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 1204363) (lf 3211577) (lf 1130533262130511942) (lf 1204363)) (node (lf 8633859947400709554314) (lf 1135006073083625524) (lf 1153052362060709992) (lf 8633859947400709554314)) (node (lf 44535523106831) (lf 918839887569453084) (lf 44535523106831) (lf 44535523106831)) (node (lf 130307900154029) (lf 1117004870659801164) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 112710479093899) (lf 3391851) (lf 3758276616) (lf 112710479093899)) (node (lf 134153036538034) (lf 123158389325902) (lf 134153036538034) (lf 134153036538034)) (node (lf 14430134471) (lf 963857187447881758) (lf 14430134471) (lf 14430134471)) (node (lf 136905641320629) (lf 8254849032) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1269787) (lf 116561319952468) (lf 1153049057485979662) (lf 1269787)) (node (lf 12685058205) (lf 1144006673993547816) (lf 12685058205) (lf 12685058205)) (node (lf 6375989279) (lf 9298077839840896450600) (lf 6375989279) (lf 6375989279)) (node (lf 136905775554793) (lf 1130538755930636302) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 125906229436549) (lf 105564391890984) (lf 1153035864956862502) (lf 125906229436549)) (node (lf 8486466154191170060422) (lf 1117004867438575692) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16443547845) (lf 918839888777412654) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 137999849816102) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3162439) (lf 1098992668690514000) (lf 11074117765)) (node (lf 1062952877763674276) (lf 109964048269379) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 6346436652957855711262) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523735087) (lf 1135024766727454806) (lf 8523735087) (lf 8523735087))) (node (node (lf 7527046286980976582788) (lf 3449251) (lf 1062940778772611080) (lf 7527046286980976582788)) (node (lf 135801968418983) (lf 1117015865977405536) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711852233) (lf 6641611585233067819048) (lf 16711852233) (lf 16711852233)) (node (lf 9298276040563618382004) (lf 138005084798984) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 34636696838159) (lf 139647641436227) (lf 127550328602646) (lf 34636696838159)) (node (lf 12819292335) (lf 105564794388526) (lf 12819292335) (lf 12819292335)) (node (lf 17248821469) (lf 7527055302971760164908) (lf 17248821469) (lf 17248821469)) (node (lf 2089211) (lf 130852286480404) (lf 2089211) (lf 2089211))) (node (node (lf 127004935774343) (lf 819749701120606252) (lf 140753058463800) (lf 127004935774343)) (node (lf 114912455614661) (lf 1117015862554853472) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577847527) (lf 9372080992216517935150) (lf 16577847527) (lf 16577847527)) (node (lf 3178765) (lf 1130538757541249062) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13355835527) (lf 3277139) (lf 1108013059937321064) (lf 13355835527)) (node (lf 1071961176664260774) (lf 123158187999299) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1728595) (lf 7822194193255813709854) (lf 1728595) (lf 1728595)) (node (lf 909417) (lf 1117004865827618892) (lf 909417) (lf 909417))) (node (node (lf 6420178585566483398790) (lf 3539327) (lf 936857579513495560) (lf 6420178585566483398790)) (node (lf 1007677) (lf 1008892088102420508) (lf 1007677) (lf 1007677)) (node (lf 2056413) (lf 9371756729744811786280) (lf 2056413) (lf 2056413)) (node (lf 113038991888536552793096246) (lf 891797947766325260) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 1581213) (lf 107212853329948) (lf 882795691481956388) (lf 1581213)) (node (lf 1663171) (lf 1008905282241953844) (lf 1663171) (lf 1663171)) (node (lf 1925349) (lf 954868685662224428) (lf 1925349) (lf 1925349)) (node (lf 14093884496544902398014) (lf 138004279394326) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7046766631) (lf 1135014320024813612) (lf 9076843027138708570180) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 9371657643955939688476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608430249) (lf 9298167918430513791028) (lf 128108608430249) (lf 128108608430249)) (node (lf 3473693) (lf 138004682096696) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 548871) (lf 3326247) (lf 1107993270875504708) (lf 548871)) (node (lf 15570641060) (lf 105565197197364) (lf 8707908152260916215888) (lf 15570641060)) (node (lf 114912724033677) (lf 6715398554930970476572) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389501035) (lf 918844288031883336) (lf 8389501035) (lf 8389501035))) (node (node (lf 24740957888523) (lf 3490145) (lf 1108019659154571380) (lf 24740957888523)) (node (lf 1482805) (lf 1135017070347386952) (lf 1482805) (lf 1482805)) (node (lf 16443416787) (lf 900825489194156062) (lf 16443416787) (lf 16443416787)) (node (lf 66528306159669) (lf 85221546491912) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 46732801122309) (lf 107214598701110) (lf 1153029266142167052) (lf 46732801122309)) (node (lf 1548349) (lf 783718703803252776) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 900812289685913640) (lf 14832738461) (lf 14832738461)) (node (lf 9372063017957162926262) (lf 137998239203342) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 88253503491431971867082756) (lf 900827138461597726) (lf 9076734923155465437220) (lf 88253503491431971867082756)) (node (lf 47834058006599) (lf 136352327925880) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315693637) (lf 9372080991117006307372) (lf 7315693637) (lf 7315693637)) (node (lf 141303956119745) (lf 1062939682415673380) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 7158066364012550996100) (lf 3391803) (lf 1130537660177088582) (lf 7158066364012550996100)) (node (lf 24741897609229) (lf 105565330628662) (lf 9076897092324469669996) (lf 24741897609229)) (node (lf 61028197556239) (lf 1008911880117026844) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127393965) (lf 117660629778510) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 95118293082253) (lf 3482023) (lf 127550328324104) (lf 95118293082253)) (node (lf 1499191) (lf 139651063988302) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 9371909846634584522782) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104933028069) (lf 108862053597192) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1286299) (lf 123156242235488) (lf 891820483057057812) (lf 1286299)) (node (lf 16980091037) (lf 105564660170796) (lf 16980091037) (lf 16980091037)) (node (lf 14967038111) (lf 1116985074618318888) (lf 14967038111) (lf 14967038111)) (node (lf 16712130793) (lf 91269867290644) (lf 16712130793) (lf 16712130793))) (node (node (lf 8412526037914533249156) (lf 900812289283219496) (lf 891820483057057848) (lf 8412526037914533249156)) (node (lf 57729259987013) (lf 117657408553038) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986815079) (lf 1008911881324986414) (lf 7986815079) (lf 7986815079)) (node (lf 3416479) (lf 1130512369261789222) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1105927) (lf 3293511) (lf 140751447654427) (lf 1105927)) (node (lf 1062952877763625100) (lf 112163273834572) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 5436448841) (lf 7379454321087469649950) (lf 5436448841) (lf 5436448841)) (node (lf 140203773485231) (lf 1144037463540351072) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 43433863536651) (lf 3391869) (lf 114354578456584) (lf 43433863536651)) (node (lf 135252682399922) (lf 1144050653250650179) (lf 135252682399922) (lf 135252682399922)) (node (lf 1843401) (lf 7527055300772736909352) (lf 1843401) (lf 1843401)) (node (lf 2023543) (lf 17180876808) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572064459407374) (lf 774708756574732316) (lf 140750642249750) (lf 86441664369572064459407374)) (node (lf 17114325167) (lf 954858788178526254) (lf 17114325167) (lf 17114325167)) (node (lf 1843409) (lf 810742496161595436) (lf 1843409) (lf 1843409)) (node (lf 1711436586065756268) (lf 138005219033108) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 127005875298439) (lf 900814494413422636) (lf 140753998102584) (lf 127005875298439)) (node (lf 128107132035271) (lf 1144050654458658936) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 918839889180065844) (lf 16577781927) (lf 16577781927)) (node (lf 3211535) (lf 107762541953080) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1188989884648439812) (lf 3424597) (lf 1071986464089030764) (lf 1188989884648439812)) (node (lf 8781505959233624260750) (lf 136352529645688) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 9371720695450234617886) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 893009) (lf 9150593983432754987092) (lf 893009) (lf 893009))) (node (node (lf 783713206245908614) (lf 107212853870620) (lf 1044949469739221000) (lf 783713206245908614)) (node (lf 1564861) (lf 756691608480841758) (lf 1564861) (lf 1564861)) (node (lf 2056415) (lf 7822239234749645635624) (lf 2056415) (lf 2056415)) (node (lf 140204444672231) (lf 1130531059214909452) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 1843345) (lf 1134996726765027356) (lf 1062939679261130788) (lf 1843345)) (node (lf 55531042086981) (lf 105565331259446) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925351) (lf 1135012670757371948) (lf 1925351) (lf 1925351)) (node (lf 141304358953151) (lf 134150821412886) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 3825541157) (lf 878301994572759086) (lf 1153052359644790852) (lf 3825541157)) (node (lf 1679437) (lf 864783497901178908) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 105565330718774) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3408159) (lf 138005219033144) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3244337) (lf 140750642700356) (lf 1138821)) (node (lf 7181017131) (lf 900827139937992756) (lf 8781713142954398154832) (lf 7181017131)) (node (lf 130305886822541) (lf 864790094971043868) (lf 130305886822541) (lf 130305886822541)) (node (lf 7315693645) (lf 1008916280579457096) (lf 7315693645) (lf 7315693645))) (node (node (lf 42333143932933) (lf 3195235) (lf 140753998405750) (lf 42333143932933)) (node (lf 64325255864341) (lf 963882483530252364) (lf 64325255864341) (lf 64325255864341)) (node (lf 1761367) (lf 963875883977457694) (lf 1761367) (lf 1761367)) (node (lf 66528306044981) (lf 16844488712) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 47830836371475) (lf 13087801488) (lf 1153049057351761932) (lf 47830836371475)) (node (lf 4094009373) (lf 900812294115098664) (lf 4094009373) (lf 4094009373)) (node (lf 6510338135) (lf 9150485872852442087464) (lf 6510338135) (lf 6510338135)) (node (lf 66528440393785) (lf 936833944174329870) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 99517413531813) (lf 1135014319085289502) (lf 882796790993584166) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 109960827093064) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 6778560549) (lf 7379517380278345973806) (lf 6778560549) (lf 6778560549)) (node (lf 1157564758855778496) (lf 1130537657895387172) (lf 1157564758855778496) (lf 1157564758855778496)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 140750776918086) (lf 2483101701)) (node (lf 7315234829) (lf 954863182198366262) (lf 7315234829) (lf 7315234829)) (node (lf 100949364644900102929465414) (lf 7527172387765978988572) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135037413930401964) (lf 139650862661710) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 112710479093893) (lf 3277173) (lf 1062939679260966920) (lf 112710479093893)) (node (lf 31339772698647) (lf 1117009263874179139) (lf 31339772698647) (lf 31339772698647)) (node (lf 1761493) (lf 6715389554328785485864) (lf 1761493) (lf 1761493)) (node (lf 136905641205941) (lf 138002668584968) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1286173) (lf 136350381768824) (lf 1044943972181000212) (lf 1286173)) (node (lf 8523341879) (lf 954857688666898476) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818512) (lf 9371909852132142661672) (lf 193520556818512) (lf 193520556818512)) (node (lf 17249018089) (lf 138001863180308) (lf 17249018089) (lf 17249018089))) (node (node (lf 88859811084653856798556166) (lf 954870334661230632) (lf 140750642249784) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 139647641436238) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449927719) (lf 900815588220796974) (lf 7449927719) (lf 7449927719)) (node (lf 3383707) (lf 1130531060959739942) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 3162443) (lf 1062977065811017832) (lf 4764803079)) (node (lf 7449468943) (lf 116561118134307) (lf 7449468943) (lf 7449468943)) (node (lf 123709085556881) (lf 9371702681051725103134) (lf 123709085556881) (lf 123709085556881)) (node (lf 131407344877742) (lf 9150503904843137646664) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 43433863667727) (lf 3506557) (lf 891820483057057800) (lf 43433863667727)) (node (lf 31339772813353) (lf 783712106733486108) (lf 31339772813353) (lf 31339772813353)) (node (lf 778323) (lf 9297942731852075089960) (lf 778323) (lf 778323)) (node (lf 69827109511255) (lf 85221546557452) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302685) (lf 878300893853155356) (lf 140753058463766) (lf 1302685)) (node (lf 140750441922748) (lf 1135002773273673774) (lf 140750441922748) (lf 140750441922748)) (node (lf 827459) (lf 864791195556429868) (lf 827459) (lf 827459)) (node (lf 141304224719085) (lf 91269867290646) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 8486322021408760414342) (lf 918841537910636588) (lf 8781541999571487998020) (lf 8486322021408760414342)) (node (lf 15638012101) (lf 6420178592157042720796) (lf 15638012101) (lf 15638012101)) (node (lf 8121032805) (lf 1008911881727639604) (lf 8121032805) (lf 8121032805)) (node (lf 3277077) (lf 108859906113592) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1188989886728839172) (lf 3424599) (lf 1108015258624950299) (lf 1188989886728839172)) (node (lf 368681) (lf 138551552901244) (lf 368681) (lf 368681)) (node (lf 16309215443) (lf 7527055295275178770462) (lf 16309215443) (lf 16309215443)) (node (lf 7986913395) (lf 10402881544) (lf 7986913395) (lf 7986913395))) (node (node (lf 14026940559) (lf 107213659177000) (lf 1107999865461932040) (lf 14026940559)) (node (lf 2056381) (lf 819742003264143390) (lf 2056381) (lf 2056381)) (node (lf 1728667) (lf 9297978760649094119464) (lf 1728667) (lf 1728667)) (node (lf 136905775308983) (lf 1130534357749841932) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 303139) (lf 774706000279396382) (lf 8781532974780047196196) (lf 303139)) (node (lf 97926681115941660810297348) (lf 954863186225037366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990891) (lf 7822320301741961707564) (lf 1990891) (lf 1990891)) (node (lf 9445881521099734106302) (lf 17181925398) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 57728185999397) (lf 107215270035502) (lf 8707800060372300988486) (lf 57728185999397)) (node (lf 59928820162629) (lf 7895963154052764991516) (lf 59928820162629) (lf 59928820162629)) (node (lf 1117020816129196200) (lf 1116998272918945846) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3522847) (lf 891820488761327684) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1138823) (lf 3424565) (lf 1044943975603830854) (lf 1138823)) (node (lf 11611234443) (lf 963869282075697204) (lf 1153052360450097232) (lf 11611234443)) (node (lf 8707854109071898132620) (lf 7822239228152575868956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 112163071574092) (lf 7315497005) (lf 7315497005))) (node (node (lf 9887797121270128132100) (lf 3211625) (lf 108856348934152) (lf 9887797121270128132100)) (node (lf 134702322573477) (lf 1135019267223158860) (lf 134702322573477) (lf 134702322573477)) (node (lf 65426780905495) (lf 1144019869072605214) (lf 65426780905495) (lf 65426780905495)) (node (lf 112434528969722038816768052) (lf 137999715434504) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 47832447049751) (lf 112163273441356) (lf 1153012773601722382) (lf 47832447049751)) (node (lf 12953559213) (lf 963862688898400296) (lf 12953559213) (lf 12953559213)) (node (lf 6376054863) (lf 7822338313941447966760) (lf 6376054863) (lf 6376054863)) (node (lf 1693419988264583224) (lf 1071941932995690510) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 125906229469349) (lf 810740302842593320) (lf 140748628885542) (lf 125906229469349)) (node (lf 127008023044231) (lf 1144024266179592264) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638241445) (lf 9150404811357684154414) (lf 15638241445) (lf 15638241445)) (node (lf 3195139) (lf 140748495478820) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 1062963871671484496) (lf 4630618117)) (node (lf 130304812884133) (lf 1116999922186387510) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 9371864809538799108124) (lf 1712209) (lf 1712209)) (node (lf 7449960527) (lf 1135023667215827028) (lf 7449960527) (lf 7449960527))) (node (node (lf 7526974222789667537028) (lf 3309943) (lf 882796790993436680) (lf 7526974222789667537028)) (node (lf 65425170161703) (lf 1117010363385823299) (lf 65425170161703) (lf 65425170161703)) (node (lf 2040023) (lf 774711500119310376) (lf 2040023) (lf 2040023)) (node (lf 139104664330421) (lf 138004547862536) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1279055281468424204) (lf 138548129792067) (lf 140753863868436) (lf 1279055281468424204)) (node (lf 12953575607) (lf 1135001673762045996) (lf 12953575607) (lf 12953575607)) (node (lf 23623114832) (lf 9372062974519473537064) (lf 23623114832) (lf 23623114832)) (node (lf 1040507) (lf 127553751547924) (lf 1040507) (lf 1040507))) (node (node (lf 96218610196615) (lf 1144006675268616232) (lf 1044949469739221048) (lf 96218610196615)) (node (lf 57729796874249) (lf 1144030863249358932) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 1116988373153202222) (lf 16040927463) (lf 16040927463)) (node (lf 3260681) (lf 1130534359494672422) (lf 3260681) (lf 3260681)))) (node (node (node (lf 2617434119) (lf 3490125) (lf 1130534363923857512) (lf 2617434119)) (node (lf 96218744414351) (lf 117660629778499) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912656949392) (lf 864785697058684958) (lf 114912656949392) (lf 114912656949392)) (node (lf 7449976937) (lf 1144024264971239496) (lf 7449976937) (lf 7449976937))) (node (node (lf 96216999387271) (lf 3408255) (lf 1071964470836232200) (lf 96216999387271)) (node (lf 1405154423445291048) (lf 900805697045331996) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 12765696389844098957338) (lf 7379508369780556333096) (lf 12765696389844098957338) (lf 12765696389844098957338)) (node (lf 66528440148023) (lf 1130493675819008012) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1843359) (lf 105563585798172) (lf 7674593222366639472676) (lf 1843359)) (node (lf 614467) (lf 900818891184865332) (lf 614467) (lf 614467)) (node (lf 942187) (lf 9371765739143089799212) (lf 942187) (lf 942187)) (node (lf 9445872513899808129212) (lf 138001863180310) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 31338833174565) (lf 1008900885470511148) (lf 8707800059272789360708) (lf 31338833174565)) (node (lf 5302231115) (lf 7822131141761518780444) (lf 5302231115) (lf 5302231115)) (node (lf 66527500509225) (lf 7527172400960118521908) (lf 66527500509225) (lf 66527500509225)) (node (lf 3277079) (lf 127553751547960) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2885804043) (lf 3440987) (lf 140753327317100) (lf 2885804043)) (node (lf 7717969971) (lf 139651064529022) (lf 7717969971) (lf 7717969971)) (node (lf 1744981) (lf 9297942726354516951070) (lf 1744981) (lf 1744981)) (node (lf 16443662547) (lf 90170356359204) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161436819) (lf 107213927612460) (lf 140753058463752) (lf 14161436819)) (node (lf 2056383) (lf 86871082909726) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 105564391194664) (lf 15101305045) (lf 15101305045)) (node (lf 140204310323415) (lf 140747891376140) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 1351843) (lf 783715955963707422) (lf 7674737337554715590692) (lf 1351843)) (node (lf 117111478853765) (lf 1135007171320184886) (lf 117111478853765) (lf 117111478853765)) (node (lf 1990819) (lf 9298077842039919706156) (lf 1990819) (lf 1990819)) (node (lf 141304359002361) (lf 137999715598372) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 7046766601) (lf 918841538044854318) (lf 1153035867104346182) (lf 7046766601)) (node (lf 12249124497688531386436) (lf 9371702679952213475356) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315742795) (lf 7896107283534492270646) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 1044942876092203076) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 1130534361507938372) (lf 90117)) (node (lf 127554691580068) (lf 1144009973803499566) (lf 1153052359779008582) (lf 127554691580068)) (node (lf 130305886871749) (lf 774704903049543708) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 9371909859828724056118) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3408225) (lf 1130538762373087342) (lf 13624270987)) (node (lf 16308953267) (lf 963880284506996808) (lf 16308953267) (lf 16308953267)) (node (lf 1531270608053633044) (lf 7527091324072197799966) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 9224480056519836713138) (lf 138005219033115) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004465157) (lf 98966986424372) (lf 140753998102536) (lf 29139004465157)) (node (lf 2056363) (lf 1134993977180651550) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 1135012670488936488) (lf 16980353237) (lf 16980353237)) (node (lf 9372063017957968363702) (lf 747682759824424974) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 29140078370853) (lf 105563719753758) (lf 8707800041680603316260) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 116561118625876) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852597349) (lf 9150593961442522431532) (lf 7852597349) (lf 7852597349)) (node (lf 141304358772929) (lf 936838890701586468) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1335435) (lf 3277113) (lf 1071965573368102982) (lf 1335435)) (node (lf 1417261) (lf 1135014320561684532) (lf 1153055660595642472) (lf 1417261)) (node (lf 61028331806735) (lf 105563585888284) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 1135019269169315916) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 112711552835723) (lf 3285391) (lf 107756703105032) (lf 112711552835723)) (node (lf 134152566751396) (lf 136352529055822) (lf 134152566751396) (lf 134152566751396)) (node (lf 16577650899) (lf 1116979577060179998) (lf 16577650899) (lf 16577650899)) (node (lf 139104664576213) (lf 16844783624) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 237595) (lf 117657408552995) (lf 9076861011850404134926) (lf 237595)) (node (lf 16980091061) (lf 783720902826508332) (lf 16980091061) (lf 16980091061)) (node (lf 8523603999) (lf 9371864816135868874792) (lf 8523603999) (lf 8523603999)) (node (lf 16712130805) (lf 140754333843470) (lf 16712130805) (lf 16712130805))) (node (node (lf 6641602578041397330052) (lf 105564391104552) (lf 1153049059096592422) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 1135019265948090444) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16443547813) (lf 105564793847854) (lf 16443547813) (lf 16443547813)) (node (lf 3318163) (lf 882796796832153638) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3211591) (lf 1130537660848177232) (lf 13221601413)) (node (lf 1062944631225090188) (lf 109964250579016) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 5436465225) (lf 6420223629252828135454) (lf 5436465225) (lf 5436465225)) (node (lf 7449731119) (lf 1144031965982212182) (lf 7449731119) (lf 7449731119))) (node (node (lf 1171471) (lf 3187075) (lf 140748628738056) (lf 1171471)) (node (lf 135802505322663) (lf 1135030262339436640) (lf 135802505322663) (lf 135802505322663)) (node (lf 1745097) (lf 6715398561528040243240) (lf 1745097) (lf 1745097)) (node (lf 9150688575524852891828) (lf 135250333057032) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10551960965571011592206) (lf 139651064135806) (lf 17180327958) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 900815592649981998) (lf 12819292319) (lf 12819292319)) (node (lf 1843421) (lf 864790096044785708) (lf 1843421) (lf 1843421)) (node (lf 2056435) (lf 138004682096660) (lf 2056435) (lf 2056435))) (node (node (lf 100617059360903) (lf 105564659351587) (lf 1099008059235991608) (lf 100617059360903)) (node (lf 13490512069) (lf 1135030261064368224) (lf 13490512069) (lf 13490512069)) (node (lf 16040911047) (lf 864791196093300788) (lf 16040911047) (lf 16040911047)) (node (lf 3195149) (lf 140748628738075) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13356032135) (lf 3342675) (lf 1130538761970434152) (lf 13356032135)) (node (lf 1071952929991475342) (lf 123158390112352) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 5839167571) (lf 7895981169550786134046) (lf 5839167571) (lf 5839167571)) (node (lf 909393) (lf 1144031961552699470) (lf 909393) (lf 909393))) (node (node (lf 711647915559436422) (lf 13087801379) (lf 1044943972181000200) (lf 711647915559436422)) (node (lf 1007679) (lf 1116978479159509020) (lf 1007679) (lf 1007679)) (node (lf 1810587) (lf 864791195287994408) (lf 1810587) (lf 1810587)) (node (lf 113039213249465437307715638) (lf 1130512367516958732) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1843357) (lf 954870333855924252) (lf 891802890870915108) (lf 1843357)) (node (lf 1728707) (lf 1116991673299042356) (lf 1728707) (lf 1728707)) (node (lf 1990885) (lf 963875884916981804) (lf 1990885) (lf 1990885)) (node (lf 14093884496544365527102) (lf 129752774836246) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 31338833174537) (lf 1144008874291871788) (lf 1153049061109858372) (lf 31338833174537)) (node (lf 15772262603) (lf 6346436651858344083484) (lf 15772262603) (lf 15772262603)) (node (lf 136904835899561) (lf 9372080995515052818484) (lf 136904835899561) (lf 136904835899561)) (node (lf 3490077) (lf 134150821412920) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548883) (lf 3244331) (lf 1130538759554515012) (lf 548883)) (node (lf 1400875) (lf 105565196410932) (lf 8781695128555888640080) (lf 1400875)) (node (lf 130306960662733) (lf 864786796436111388) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315742797) (lf 109964048318536) (lf 7315742797) (lf 7315742797))) (node (node (lf 42333143932939) (lf 3514795) (lf 1130538762775740532) (lf 42333143932939)) (node (lf 64324987412501) (lf 1144024269602144328) (lf 64324987412501) (lf 64324987412501)) (node (lf 16443482325) (lf 918839887703670814) (lf 16443482325) (lf 16443482325)) (node (lf 68727329415253) (lf 85221680726024) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10182836931262867980292) (lf 12886081571) (lf 8707800028486463782924) (lf 10182836931262867980292)) (node (lf 4094074925) (lf 810740301567524904) (lf 4094074925) (lf 4094074925)) (node (lf 16980353181) (lf 7822320299542938452008) (lf 16980353181) (lf 16980353181)) (node (lf 9372058511608756486326) (lf 882790748645785614) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 88255274378863047984037892) (lf 89620801503262) (lf 1153035864822644772) (lf 88255274378863047984037892)) (node (lf 56630687899719) (lf 138551351181436) (lf 56630687899719) (lf 56630687899719)) (node (lf 7315693605) (lf 864790096179003438) (lf 7315693605) (lf 7315693605)) (node (lf 1157564759124410592) (lf 1130533259848810532) (lf 1157564759124410592) (lf 1157564759124410592)))) (node (node (node (lf 1089541) (lf 3440955) (lf 1107994370387132486) (lf 1089541)) (node (lf 3020201997) (lf 107215270101046) (lf 1153055660864077932) (lf 3020201997)) (node (lf 61029271330887) (lf 1116998271174115356) (lf 61029271330887) (lf 61029271330887)) (node (lf 1135037413930598604) (lf 123158187999310) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 112710479126669) (lf 3506547) (lf 90163711868936) (lf 112710479126669)) (node (lf 31339772796951) (lf 963886874261880899) (lf 31339772796951) (lf 31339772796951)) (node (lf 15101255893) (lf 9372080983420424912926) (lf 15101255893) (lf 15101255893)) (node (lf 139104933028053) (lf 138001997414408) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1302683) (lf 123154966773827) (lf 936856480001851412) (lf 1302683)) (node (lf 1564735) (lf 900814493138354220) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1144006672785195048) (lf 17114587295) (lf 17114587295)) (node (lf 141303956283625) (lf 10402332692) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 8412526040113556504708) (lf 918826688060915747) (lf 936856480001851448) (lf 8412526040113556504708)) (node (lf 40136939708425) (lf 123154966773838) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274567) (lf 1116998272382074926) (lf 7047274567) (lf 7047274567)) (node (lf 3449251) (lf 936839992360697894) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3342663) (lf 140751448268880) (lf 1006706695)) (node (lf 1433647) (lf 12885540899) (lf 1433647) (lf 1433647)) (node (lf 6510223437) (lf 8264898036627138740254) (lf 6510223437) (lf 6510223437)) (node (lf 140203773452463) (lf 1135043458425127032) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 25840603750407) (lf 3416479) (lf 127550328602632) (lf 25840603750407)) (node (lf 135252212596902) (lf 711654512695427100) (lf 135252212596902) (lf 135252212596902)) (node (lf 2040033) (lf 783718699374067752) (lf 2040033) (lf 2040033)) (node (lf 69827109511283) (lf 17181925384) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 12819095695) (lf 878296495806578716) (lf 1044949469739221014) (lf 12819095695)) (node (lf 17114325151) (lf 963865987433283630) (lf 17114325151) (lf 17114325151)) (node (lf 2105569) (lf 8264952087519248678956) (lf 2105569) (lf 2105569)) (node (lf 14020088513050675347516) (lf 17181138964) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 6715398561535624495238) (lf 900827139401121836) (lf 7674737355146901635140) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 1144052853481914492) (lf 15638012103) (lf 15638012103)) (node (lf 15503777959) (lf 105565196501044) (lf 15503777959) (lf 15503777959)) (node (lf 3244303) (lf 107760394469432) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3539285) (lf 1130534364192292972) (lf 9740205152082650513412)) (node (lf 3154485289) (lf 138551351017507) (lf 3154485289) (lf 3154485289)) (node (lf 14430150867) (lf 6715398556030482104350) (lf 14430150867) (lf 14430150867)) (node (lf 860241) (lf 9298167936022699835476) (lf 860241) (lf 860241))) (node (node (lf 783713206178758790) (lf 86871082819614) (lf 1062963868517138440) (lf 783713206178758790)) (node (lf 1548467) (lf 774706006990356510) (lf 1548467) (lf 1548467)) (node (lf 1826971) (lf 7896026211044618059816) (lf 1826971) (lf 1826971)) (node (lf 140204444672215) (lf 1062934733606715404) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1843393) (lf 1135014318951071772) (lf 1107975676205924388) (lf 1843393)) (node (lf 46734412128261) (lf 900819990696493110) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990887) (lf 1144019870012129324) (lf 1990887) (lf 1990887)) (node (lf 141304358887647) (lf 135250333057046) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 2751766537) (lf 105564793585699) (lf 1153055658179723332) (lf 2751766537)) (node (lf 59928551710789) (lf 7379454319987958022172) (lf 59928551710789) (lf 59928551710789)) (node (lf 1117020816129425576) (lf 954868686333313078) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3440927) (lf 17181139000) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3309873) (lf 140754334285892) (lf 1204357)) (node (lf 7181033515) (lf 918841538447507508) (lf 9076861048134287851600) (lf 7181033515)) (node (lf 8707854109071898132676) (lf 864791194482688028) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315693613) (lf 1117002671636545608) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217674757) (lf 3309923) (lf 140753998143606) (lf 42334217674757)) (node (lf 64324987297813) (lf 1008918477656555596) (lf 64324987297813) (lf 64324987297813)) (node (lf 65426781003847) (lf 1008911880251244574) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528305913909) (lf 10402054152) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 47832446984211) (lf 109960827043875) (lf 9076861010750892507148) (lf 47832446984211)) (node (lf 8389107757) (lf 918826692624613416) (lf 8389107757) (lf 8389107757)) (node (lf 6510338127) (lf 9298059825442386935848) (lf 6510338127) (lf 6510338127)) (node (lf 66528440295481) (lf 1130517865209397262) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 95119098552453) (lf 1144003926154002462) (lf 936839987327336486) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 954873081829687368) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906709733) (lf 819750794927980590) (lf 15906709733) (lf 15906709733)) (node (lf 1157563659344150720) (lf 1107975678689460260) (lf 1157563659344150720) (lf 1157563659344150720)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 140754334302278) (lf 4630585349)) (node (lf 59926403915789) (lf 954870335600754742) (lf 59926403915789) (lf 59926403915789)) (node (lf 100948774286038799349235726) (lf 8265042150715703230492) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298226494919463764140) (lf 963886881375436884) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 112711552835717) (lf 3309941) (lf 1098968476816801800) (lf 112711552835717)) (node (lf 65424767508519) (lf 1135023667417153620) (lf 65424767508519) (lf 65424767508519)) (node (lf 1843415) (lf 864785697729773608) (lf 1843415) (lf 1843415)) (node (lf 136905641074869) (lf 127553751547912) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 33537050976269) (lf 136352529252472) (lf 140750776483860) (lf 33537050976269)) (node (lf 4228243487) (lf 963864887921655852) (lf 4228243487) (lf 4228243487)) (node (lf 193520556818512) (lf 9150593959243499175976) (lf 193520556818512) (lf 193520556818512)) (node (lf 1153058410315284712) (lf 108862053597204) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 88859811120682653817520134) (lf 1008898686447255592) (lf 936857579513495608) (lf 88859811120682653817520134)) (node (lf 57729796874309) (lf 1008922874427998292) (lf 57729796874309) (lf 57729796874309)) (node (lf 7986798663) (lf 8265042160611307880494) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 1062940781927301158) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1543626759) (lf 3375437) (lf 1130533264412213352) (lf 1543626759)) (node (lf 25841409253391) (lf 116561118134339) (lf 25841409253391) (lf 25841409253391)) (node (lf 123709085524113) (lf 6420241643651337650206) (lf 123709085524113) (lf 123709085524113)) (node (lf 139654017663150) (lf 9371864833728054919240) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 9961448981879698046982) (lf 3539325) (lf 936856480001851400) (lf 9961448981879698046982)) (node (lf 66524279136309) (lf 810733704497758236) (lf 66524279136309) (lf 66524279136309)) (node (lf 778315) (lf 9371729708147047514152) (lf 778315) (lf 778315)) (node (lf 69827109511223) (lf 137998104690700) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 12953313437) (lf 878301993364799516) (lf 1108015258624950294) (lf 12953313437)) (node (lf 1597507) (lf 1144009972528431150) (lf 1597507) (lf 1597507)) (node (lf 827427) (lf 7527091331768779194412) (lf 827427) (lf 827427)) (node (lf 9445872513900345131228) (lf 137999849668630) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8486322024707295297670) (lf 94568939372588) (lf 9002902928456405270596) (lf 8486322024707295297670)) (node (lf 15638077641) (lf 6715326497336932417564) (lf 15638077641) (lf 15638077641)) (node (lf 8121032777) (lf 1116998272784728116) (lf 8121032777) (lf 8121032777)) (node (lf 3293461) (lf 138001997414456) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1138699) (lf 3539287) (lf 1108015261108060268) (lf 1138699)) (node (lf 167128854790184) (lf 139650862661667) (lf 167128854790184) (lf 167128854790184)) (node (lf 14430134419) (lf 783713201815928862) (lf 14430134419) (lf 14430134419)) (node (lf 7986896979) (lf 85221547401228) (lf 7986896979) (lf 7986896979))) (node (node (lf 14026940557) (lf 94567664025635) (lf 140751447654408) (lf 14026940557)) (node (lf 1564851) (lf 105563720646686) (lf 1564851) (lf 1564851)) (node (lf 2056395) (lf 9371765736944066543656) (lf 2056395) (lf 2056395)) (node (lf 140204310421719) (lf 1098963530625744908) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 319523) (lf 774708756708950046) (lf 9002893903664964468772) (lf 319523)) (node (lf 97926681115943859833552900) (lf 963870385479794742) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925315) (lf 7822338316140471222316) (lf 1925315) (lf 1925315)) (node (lf 9445881521099733975230) (lf 747687708499165220) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 57727112224777) (lf 900815587817930787) (lf 8781587036667273412678) (lf 57727112224777)) (node (lf 44535388872717) (lf 8264898035527627112476) (lf 44535388872717) (lf 44535388872717)) (node (lf 1117020815994978472) (lf 1135012671428460598) (lf 1117020815994978472) (lf 1117020815994978472)) (node (lf 3178789) (lf 1130512371275055172) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1044943973456347206) (lf 1204359)) (node (lf 15772000427) (lf 963877534721294388) (lf 1153055658985029712) (lf 15772000427)) (node (lf 8707854107422429315212) (lf 9297978754052024352796) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68726792233005) (lf 954875284074168396) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 95117487743115) (lf 3309929) (lf 114354578161672) (lf 95117487743115)) (node (lf 134702859460773) (lf 1135019269370642508) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248672326) (lf 900806792127774750) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 112434676543674628493180980) (lf 91269867290632) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10256632915856606773254) (lf 9664315427) (lf 8707745986390446866446) (lf 10256632915856606773254)) (node (lf 12953559197) (lf 1008898685172187176) (lf 12953559197) (lf 12953559197)) (node (lf 8523604055) (lf 7896125290236420390952) (lf 8523604055) (lf 8523604055)) (node (lf 1693419988264484920) (lf 1130534357884059662) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 99517413499013) (lf 878300894658461736) (lf 7674728331454972461094) (lf 99517413499013)) (node (lf 1035945575462789314) (lf 112159850348620) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16443613413) (lf 9297978763947629002798) (lf 16443613413) (lf 16443613413)) (node (lf 3219847) (lf 140748495216676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 2483200005) (lf 3260741) (lf 1130533262801600592) (lf 2483200005)) (node (lf 130303739076749) (lf 1135014320695902262) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 1144000075715428380) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449960495) (lf 1144030866470584404) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046280383705464964) (lf 3342711) (lf 891803990382395400) (lf 7527046280383705464964)) (node (lf 65424633159703) (lf 1135024766928781398) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101239497) (lf 7822194198753371848744) (lf 15101239497) (lf 15101239497)) (node (lf 134705544077493) (lf 130852286480392) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14832345229) (lf 138551552508028) (lf 90163711868950) (lf 14832345229)) (node (lf 12953575599) (lf 1144008873016803372) (lf 12953575599) (lf 12953575599)) (node (lf 1843423) (lf 9372080988917983051816) (lf 1843423) (lf 1843423)) (node (lf 1007731) (lf 138004279394324) (lf 1007731) (lf 1007731))) (node (node (lf 127005338443943) (lf 783720904101576748) (lf 1071971067906097208) (lf 127005338443943)) (node (lf 12101532530700077023300) (lf 1008923973939626070) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16577798375) (lf 9150539919346505515054) (lf 16577798375) (lf 16577798375)) (node (lf 3293449) (lf 1098969578946330662) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3359055) (lf 1099005862830047336) (lf 4764917767)) (node (lf 131403384971431) (lf 117660831973462) (lf 131403384971431) (lf 131403384971431)) (node (lf 123159329734800) (lf 7379472335485979164702) (lf 123159329734800) (lf 123159329734800)) (node (lf 7449976913) (lf 9298167929425630068808) (lf 7449976913) (lf 7449976913))) (node (node (lf 96217938927759) (lf 3441023) (lf 1098986069003108360) (lf 96217938927759)) (node (lf 11511308765289750364200) (lf 85771571281948) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1827037) (lf 7527082322370501181480) (lf 1827037) (lf 1827037)) (node (lf 69826975260727) (lf 747682759690207244) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 12953313425) (lf 107215269888028) (lf 8560036937906308562980) (lf 12953313425)) (node (lf 680003) (lf 918833289694380084) (lf 680003) (lf 680003)) (node (lf 942147) (lf 900825490133680172) (lf 942147) (lf 942147)) (node (lf 9335178535360133824700) (lf 108862053597206) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 22542605918217) (lf 1008913530458210348) (lf 9002947964452679057476) (lf 22542605918217)) (node (lf 7181279307) (lf 8264852999531353325596) (lf 7181279307) (lf 7181279307)) (node (lf 108807751456828358694338600) (lf 8265096207105371308084) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3375389) (lf 138004279394360) (lf 3375389) (lf 3375389)))) (node (node (node (lf 80396297311661228071944203) (lf 3473755) (lf 140754334613612) (lf 80396297311661228071944203)) (node (lf 12282405043) (lf 918844280247222307) (lf 12282405043) (lf 12282405043)) (node (lf 46734814781461) (lf 9371729702649489375262) (lf 46734814781461) (lf 46734814781461)) (node (lf 16443662515) (lf 91269867986982) (lf 16443662515) (lf 16443662515))) (node (node (lf 115460667555987) (lf 95667175669795) (lf 1108015258624950280) (lf 115460667555987)) (node (lf 1466539) (lf 954849992085504030) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 954868685393788968) (lf 15101305037) (lf 15101305037)) (node (lf 140204310323383) (lf 140754333827084) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 1368227) (lf 810737553727979550) (lf 8560181053094384680996) (lf 1368227)) (node (lf 117111747289221) (lf 1144014370574942262) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 1008900880974069804) (lf 1597603) (lf 1597603)) (node (lf 141304359002337) (lf 882795697320525860) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 57728185999369) (lf 107214061289518) (lf 9076843028238220197958) (lf 57728185999369)) (node (lf 12248998395249496195084) (lf 6715389547731715719196) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 109412288176133265261412394) (lf 9371846809433940754486) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3309861) (lf 1130531062973005892) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 1098986071620747332) (lf 548869)) (node (lf 127554691580068) (lf 878301994975412276) (lf 1153055658313941062) (lf 127554691580068)) (node (lf 130305886871693) (lf 9150359765465805717532) (lf 130305886871693) (lf 130305886871693)) (node (lf 9224444023324234301610) (lf 9371954895824997842998) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7453250302387237781643) (lf 3440993) (lf 140753461534830) (lf 7453250302387237781643)) (node (lf 16308920467) (lf 1008916280780783688) (lf 16308920467) (lf 16308920467)) (node (lf 1531287650685304852) (lf 9150404802561591132190) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007157) (lf 135250333098102) (lf 2007157) (lf 2007157))) (node (node (lf 46731190509573) (lf 100065222246435) (lf 6125057699778824273932) (lf 46731190509573)) (node (lf 2056347) (lf 1144001176435408926) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 1144019869743693864) (lf 14832803997) (lf 14832803997)) (node (lf 9372063017957968232630) (lf 1130494775464869902) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 29140078338053) (lf 105563720015902) (lf 8781587017975575740452) (lf 29140078338053)) (node (lf 8412670172895966150788) (lf 117660630253654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258181) (lf 9298167914032467279916) (lf 7047258181) (lf 7047258181)) (node (lf 141304224751809) (lf 1044925283906158628) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 1597579) (lf 3309881) (lf 1130534361642156102) (lf 1597579)) (node (lf 3020251173) (lf 1144013269854871604) (lf 1153056760107286632) (lf 3020251173)) (node (lf 61028197556295) (lf 954868684588482588) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 1144026468424073292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95117487743109) (lf 3408241) (lf 108856348950536) (lf 95117487743109)) (node (lf 1098981675319574692) (lf 138549404860494) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 14967038151) (lf 1144001175227056158) (lf 14967038151) (lf 14967038151)) (node (lf 139104664576181) (lf 107762541953032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 253979) (lf 117660831580246) (lf 1153052356020912142) (lf 253979)) (node (lf 12684992669) (lf 810742500590780460) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 954855485617061928) (lf 17114603743) (lf 17114603743)) (node (lf 141303956300009) (lf 90170355646484) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 8412526040113757855906) (lf 107215269986344) (lf 9076861025044543668262) (lf 8412526040113757855906)) (node (lf 1646665) (lf 1144026465202847820) (lf 1646665) (lf 1646665)) (node (lf 15369543845) (lf 954868685796442158) (lf 15369543845) (lf 15369543845)) (node (lf 3326211) (lf 1130511269750145062) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3227975) (lf 1107999867945271376) (lf 13221798021)) (node (lf 1062952877763674252) (lf 112163071557667) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 6510223439) (lf 6715371534432717832222) (lf 6510223439) (lf 6510223439)) (node (lf 61030076637231) (lf 1117015865776078944) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 25840603750411) (lf 3219847) (lf 107756703383560) (lf 25840603750411)) (node (lf 104465887019174) (lf 1144037463741677664) (lf 104465887019174) (lf 104465887019174)) (node (lf 2040021) (lf 864786797241417768) (lf 2040021) (lf 2040021)) (node (lf 9298262528114529304756) (lf 138005219033096) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10551960982613777399830) (lf 878288799225069596) (lf 936856480001851414) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 918829991159496750) (lf 17114325175) (lf 17114325175)) (node (lf 15101305041) (lf 7379508371979579588652) (lf 15101305041) (lf 15101305041)) (node (lf 2056427) (lf 134150821412884) (lf 2056427) (lf 2056427))) (node (node (lf 127005875364007) (lf 105564660326444) (lf 1108015258624950328) (lf 127005875364007)) (node (lf 128106595147973) (lf 1144037460319125600) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040911015) (lf 9150404814656219037748) (lf 16040911015) (lf 16040911015)) (node (lf 3244301) (lf 140748629696550) (lf 3244301) (lf 3244301)))) (node (node (node (lf 108862792384647) (lf 3375445) (lf 140753058881640) (lf 108862792384647)) (node (lf 1071961176664260750) (lf 136352327729187) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7718215763) (lf 9150359766565317345310) (lf 7718215763) (lf 7718215763)) (node (lf 7315726417) (lf 1135030259721961550) (lf 7315726417) (lf 7315726417))) (node (node (lf 783705509597364358) (lf 89620667826204) (lf 1107994367903711240) (lf 783705509597364358)) (node (lf 417835) (lf 1134992877669023772) (lf 417835) (lf 417835)) (node (lf 1827027) (lf 7379517376979811090472) (lf 1827027) (lf 1827027)) (node (lf 140204444672243) (lf 936833944040112140) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 12953297041) (lf 963877533110681628) (lf 936838887815708708) (lf 12953297041)) (node (lf 1613893) (lf 1135006071808557108) (lf 1613893) (lf 1613893)) (node (lf 1876163) (lf 1008911881190768684) (lf 1876163) (lf 1876163)) (node (lf 115457101795695841518534718) (lf 130852286480406) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 57728185999399) (lf 878300895061114926) (lf 9076861041537218084932) (lf 57728185999399)) (node (lf 13758980235) (lf 6420223628153316507676) (lf 13758980235) (lf 13758980235)) (node (lf 128108474212521) (lf 900825490804768822) (lf 128108474212521) (lf 128108474212521)) (node (lf 3522845) (lf 138005084799032) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359023) (lf 140750642249755) (lf 77978150488493595035746308)) (node (lf 3154485291) (lf 107215270084660) (lf 9076843033735778336848) (lf 3154485291)) (node (lf 130306155323533) (lf 783712102304301084) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315742765) (lf 954873085050912840) (lf 7315742765) (lf 7315742765))) (node (node (lf 42334217674763) (lf 3539297) (lf 140753864188020) (lf 42334217674763)) (node (lf 31339638464533) (lf 112163272900684) (lf 31339638464533) (lf 31339638464533)) (node (lf 16443416773) (lf 105563720106014) (lf 16443416773) (lf 16443416773)) (node (lf 68727597867093) (lf 137998238859272) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10182981059645083369476) (lf 12886237328) (lf 8781587004781436207116) (lf 10182981059645083369476)) (node (lf 4094074909) (lf 819747500822282280) (lf 4094074909) (lf 4094074909)) (node (lf 9298167940976408625308) (lf 7896107275837910876200) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 2039929) (lf 891797947900542990) (lf 2039929) (lf 2039929))) (node (node (lf 88255274414891845003001860) (lf 107212987547678) (lf 1153049058962374692) (lf 88255274414891845003001860)) (node (lf 56630687948871) (lf 139650862809214) (lf 56630687948871) (lf 56630687948871)) (node (lf 7852564549) (lf 7822230230848925761582) (lf 7852564549) (lf 7852564549)) (node (lf 9482770506747171569856) (lf 1071946881670430756) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 872488965) (lf 3506491) (lf 1130538759688732742) (lf 872488965)) (node (lf 7315234853) (lf 900827140072210486) (lf 1153056760375722092) (lf 7315234853)) (node (lf 52232104501263) (lf 1135012669683630108) (lf 52232104501263) (lf 52232104501263)) (node (lf 1135037413930598572) (lf 136352327729230) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 112711552868493) (lf 3178869) (lf 936838887815544840) (lf 112711552868493)) (node (lf 65424767508531) (lf 963886881576763476) (lf 65424767508531) (lf 65424767508531)) (node (lf 14430150857) (lf 6420241649148895789096) (lf 14430150857) (lf 14430150857)) (node (lf 139104933028021) (lf 114359611817992) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1269907) (lf 123158389719136) (lf 140750642249748) (lf 1269907)) (node (lf 4228309039) (lf 918828891647868972) (lf 4228309039) (lf 4228309039)) (node (lf 1144037465621446814) (lf 9298113868637915480104) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 17249018101) (lf 16844783636) (lf 17249018101) (lf 17249018101))) (node (node (lf 1368103) (lf 918841537642201128) (lf 1044942872669356088) (lf 1368103)) (node (lf 57729796874311) (lf 136349106503758) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047274535) (lf 1135012670891589678) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 1130517866820010022) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3424585) (lf 140751448006736) (lf 1543577607)) (node (lf 3154436111) (lf 12886237262) (lf 3154436111) (lf 3154436111)) (node (lf 6510223433) (lf 9150341752166807830558) (lf 6510223433) (lf 6510223433)) (node (lf 139654017663206) (lf 1144050657679884408) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 43432789794823) (lf 3441021) (lf 129749620293640) (lf 43432789794823)) (node (lf 135252682399910) (lf 756690508969213980) (lf 135252682399910) (lf 135252682399910)) (node (lf 2040009) (lf 7895990182247599030312) (lf 2040009) (lf 2040009)) (node (lf 66528440377431) (lf 698136016963354636) (lf 66528440377431) (lf 66528440377431))) (node (node (lf 14966579343) (lf 783712100156727324) (lf 1098992666072973334) (lf 14966579343)) (node (lf 17248559295) (lf 1008901983707070510) (lf 17248559295) (lf 17248559295)) (node (lf 17248821457) (lf 9150395803058917769260) (lf 17248821457) (lf 17248821457)) (node (lf 1711436586065756220) (lf 17181925396) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 8486322024707362447522) (lf 918828887084204067) (lf 8560181070686570725444) (lf 8486322024707362447522)) (node (lf 14027399365) (lf 6198817663272125448220) (lf 14027399365) (lf 14027399365)) (node (lf 9076870068535266164902) (lf 954868686199095348) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178773) (lf 138001863180344) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9740205152082650513412) (lf 3359063) (lf 1099008061853302892) (lf 9740205152082650513412)) (node (lf 385069) (lf 138551351337084) (lf 385069) (lf 385069)) (node (lf 16309199059) (lf 864786796570329118) (lf 16309199059) (lf 16309199059)) (node (lf 1657385143260479568) (lf 9372081013107238862932) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 9731956877) (lf 107212988088350) (lf 1071971067906097160) (lf 9731956877)) (node (lf 1548459) (lf 783713206245113886) (lf 1548459) (lf 1548459)) (node (lf 1728715) (lf 8264961092519480180776) (lf 1728715) (lf 1728715)) (node (lf 140204444672183) (lf 1130533258238197772) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 15101075601) (lf 756694358199435294) (lf 140748494667812) (lf 15101075601)) (node (lf 97926090784102505085681668) (lf 918834389206007862) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892547) (lf 7527172396562072010796) (lf 1892547) (lf 1892547)) (node (lf 140204310388959) (lf 138005219033110) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7046766629) (lf 105564794544174) (lf 1153056757691367492) (lf 7046766629)) (node (lf 42336231399437) (lf 7527028272577902870556) (lf 42336231399437) (lf 42336231399437)) (node (lf 1049465172316979368) (lf 963875885588070454) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3473695) (lf 17180876856) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1335429) (lf 3375413) (lf 936857584546742342) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 107214463942708) (lf 1153051260938453072) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 7527091322972686172188) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8389501005) (lf 1135017070146060360) (lf 8389501005) (lf 8389501005))) (node (node (lf 42334217805837) (lf 3342691) (lf 140754334695542) (lf 42334217805837)) (node (lf 93091568025198314593337380) (lf 1008918479804039244) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 47834326425623) (lf 1116998271308333086) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329169461) (lf 16844505096) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 30238650327047) (lf 109964250185800) (lf 1153051256375050252) (lf 30238650327047)) (node (lf 8389107741) (lf 92368641048616) (lf 8389107741) (lf 8389107741)) (node (lf 8523620447) (lf 9371846801737359360040) (lf 8523620447) (lf 8523620447)) (node (lf 66528306077753) (lf 1044920335231418382) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 125905692598437) (lf 774711505823563816) (lf 1044926379994841126) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 1008916277358231624) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16443580645) (lf 7822239238048180518958) (lf 16443580645) (lf 16443580645)) (node (lf 3162371) (lf 1130538757407031332) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1409392645) (lf 3178821) (lf 1044949473161969744) (lf 1409392645)) (node (lf 95119232770189) (lf 963877534855512118) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929465358) (lf 9150485866255372320796) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 1008922877649223764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 112711552966797) (lf 3211639) (lf 140748494503944) (lf 112711552966797)) (node (lf 65424767508503) (lf 1144030862041055299) (lf 65424767508503) (lf 65424767508503)) (node (lf 16711868617) (lf 7379472340983537303592) (lf 16711868617) (lf 16711868617)) (node (lf 139104664461525) (lf 138004279394312) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1279038238836817932) (lf 138548129792035) (lf 140751447654420) (lf 1279038238836817932)) (node (lf 8523341871) (lf 1008900884195442732) (lf 8523341871) (lf 8523341871)) (node (lf 23623114846) (lf 9298167911833444024360) (lf 23623114846) (lf 23623114846)) (node (lf 2056315) (lf 114359611818004) (lf 2056315) (lf 2056315))) (node (node (lf 88859811120685952352403462) (lf 1008913530189774888) (lf 1044943972181000248) (lf 88859811120685952352403462)) (node (lf 44535120437257) (lf 1117009265485086804) (lf 44535120437257) (lf 44535120437257)) (node (lf 7986798631) (lf 9371846805035894243374) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 1130533259983028262) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2617368583) (lf 3391821) (lf 1071984265065775208) (lf 2617368583)) (node (lf 61026049777679) (lf 116561320345684) (lf 61026049777679) (lf 61026049777679)) (node (lf 123159329734856) (lf 6641602572536254922782) (lf 123159329734856) (lf 123159329734856)) (node (lf 139654017630382) (lf 963880277192065096) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 9961593105863866925062) (lf 3359103) (lf 1044942872669356040) (lf 9961593105863866925062)) (node (lf 66524279136297) (lf 819740903752515612) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 6715425583125804515368) (lf 680011) (lf 680011)) (node (lf 66528440279127) (lf 85221546573836) (lf 66528440279127) (lf 66528440279127))) (node (node (lf 1302673) (lf 105563585536028) (lf 140753863868438) (lf 1302673)) (node (lf 565315) (lf 819754097892048948) (lf 565315) (lf 565315)) (node (lf 843843) (lf 819749695416352812) (lf 843843) (lf 843843)) (node (lf 9445872513900345131196) (lf 16844783638) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1384489) (lf 107213927071788) (lf 1153030369411907652) (lf 1384489)) (node (lf 1044949476249747652) (lf 864778000342958108) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 8121032745) (lf 1135012671294242868) (lf 8121032745) (lf 8121032745)) (node (lf 3162391) (lf 114359611818040) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1006739467) (lf 3359067) (lf 1108015258960576620) (lf 1006739467)) (node (lf 1466419) (lf 139650862964862) (lf 1466419) (lf 1466419)) (node (lf 16309182611) (lf 7895990176750040891422) (lf 16309182611) (lf 16309182611)) (node (lf 111830139851395719213236274) (lf 85221681618958) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 114358941237388) (lf 94568939913260) (lf 1099005860212703240) (lf 114358941237388)) (node (lf 1564843) (lf 900806796556959774) (lf 1564843) (lf 1564843)) (node (lf 1663131) (lf 900825489865244712) (lf 1663131) (lf 1663131)) (node (lf 140204310421687) (lf 1130537656284774412) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 352291) (lf 878296495940796446) (lf 9076680879959936892964) (lf 352291)) (node (lf 117111747322053) (lf 1008906381753581622) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925283) (lf 8265060173910305767468) (lf 1925283) (lf 1925283)) (node (lf 9445881521099197104318) (lf 1130494776941264932) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 3825541129) (lf 900815593925050414) (lf 9002947965552190685254) (lf 3825541129)) (node (lf 59928820162573) (lf 9150341751067296202780) (lf 59928820162573) (lf 59928820162573)) (node (lf 1925227) (lf 1144019870683217974) (lf 1925227) (lf 1925227)) (node (lf 3195173) (lf 936856485035114564) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335431) (lf 3424567) (lf 1130531063107223622) (lf 1335431)) (node (lf 11745452171) (lf 1008913530995081268) (lf 1153056758496673872) (lf 11745452171)) (node (lf 8707854109071898083468) (lf 9371765730346996776988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 963882483328925772) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112709673787531) (lf 3342697) (lf 127550328307720) (lf 112709673787531)) (node (lf 103366241173668) (lf 116561319460942) (lf 103366241173668) (lf 103366241173668)) (node (lf 12617996332616565440534) (lf 8265042151815214858270) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 139104933028083) (lf 137999849668616) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10256777031044682629126) (lf 13087408206) (lf 8781587005880947834894) (lf 10256777031044682629126)) (node (lf 16980123837) (lf 1116985076229275688) (lf 16980123837) (lf 16980123837)) (node (lf 6376054815) (lf 8265060171711282511912) (lf 6376054815) (lf 6376054815)) (node (lf 1693419988130267192) (lf 1098963530759962638) (lf 1693419988130267192) (lf 1693419988130267192))) (node (node (lf 125906229502117) (lf 819747494782369827) (lf 8560181054193896308774) (lf 125906229502117)) (node (lf 963880284776317062) (lf 954875280852942924) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15906676933) (lf 9371765740242601426990) (lf 15906676933) (lf 15906676933)) (node (lf 3227907) (lf 140754334023716) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4630683653) (lf 3293509) (lf 1071971070926241872) (lf 4630683653)) (node (lf 130304812884109) (lf 1144014369366499382) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412365) (lf 9372062967922403770396) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449927759) (lf 1008923977160851542) (lf 7449927759) (lf 7449927759))) (node (node (lf 7527046286980976582794) (lf 3408249) (lf 936839987327189000) (lf 7527046286980976582794)) (node (lf 93696104730989123407855654) (lf 1144031961552699459) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16711950549) (lf 9297933724652820332584) (lf 16711950549) (lf 16711950549)) (node (lf 9298276040563618513108) (lf 138004682096648) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 990895282651873420) (lf 139647641436195) (lf 936838887815544854) (lf 990895282651873420)) (node (lf 12953575583) (lf 810743600102408238) (lf 12953575583) (lf 12953575583)) (node (lf 15101321425) (lf 6715398563727063498796) (lf 15101321425) (lf 15101321425)) (node (lf 1007723) (lf 129752774836244) (lf 1007723) (lf 1007723))) (node (node (lf 100616656707719) (lf 878297596391964716) (lf 1107999865461932088) (lf 100616656707719)) (node (lf 12101532530700077023240) (lf 1135024763506229334) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 15638257863) (lf 9371954891426951331886) (lf 15638257863) (lf 15638257863)) (node (lf 3326217) (lf 1130537658029604902) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3408207) (lf 1130537662458789992) (lf 4765048839)) (node (lf 131403384938639) (lf 123158187999267) (lf 131403384938639) (lf 131403384938639)) (node (lf 123159329702032) (lf 7527046288075924013086) (lf 123159329702032) (lf 123159329702032)) (node (lf 909421) (lf 9371954905720602493000) (lf 909421) (lf 909421))) (node (node (lf 96217938911371) (lf 3473791) (lf 1107993268392067080) (lf 96217938911371)) (node (lf 1405189058262908968) (lf 954848892573876252) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810643) (lf 7822230227550390878248) (lf 1810643) (lf 1810643)) (node (lf 69826975031351) (lf 85221546852364) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 15100797073) (lf 900827138327379996) (lf 8707610890496253411364) (lf 15100797073)) (node (lf 1614019) (lf 98965710815284) (lf 1614019) (lf 1614019)) (node (lf 106994141370981130044981282) (lf 918839888643194924) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2089087) (lf 114359611818006) (lf 2089087) (lf 2089087))) (node (node (lf 3825541159) (lf 1116987276527599660) (lf 9076734940747651481668) (lf 3825541159)) (node (lf 7181295691) (lf 9150296715071022415900) (lf 7181295691) (lf 7181295691)) (node (lf 136904835915977) (lf 9150548929844295155764) (lf 136904835915977) (lf 136904835915977)) (node (lf 3391773) (lf 129752774836280) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9597722763) (lf 3490139) (lf 1099009161364930670) (lf 9597722763)) (node (lf 12148170899) (lf 918844288233209928) (lf 12148170899) (lf 12148170899)) (node (lf 64327135158293) (lf 864790095105261598) (lf 64327135158293) (lf 64327135158293)) (node (lf 16577880275) (lf 129752774959212) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 95668451541038) (lf 140753326931976) (lf 29139004465171)) (node (lf 1466523) (lf 963857191340261406) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 963875884648546344) (lf 16980386013) (lf 16980386013)) (node (lf 140204310192311) (lf 85221680775182) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1400995) (lf 878300893987373086) (lf 9002902910864219226148) (lf 1400995)) (node (lf 8412670172896167502018) (lf 109964048859208) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8929278100447367282850) (lf 1116987273641574444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 141304359002305) (lf 891802896575283236) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 128104447402149) (lf 1008901980485435427) (lf 1153049061244076102) (lf 128104447402149)) (node (lf 12249124497688531386380) (lf 864785696924467228) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16040960235) (lf 9371864823832450269238) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 1062957274601717828) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 90119) (lf 3309863) (lf 1130537660042870852) (lf 90119)) (node (lf 15570641062) (lf 105565196288035) (lf 1153056757825585222) (lf 15570641062)) (node (lf 130306155323589) (lf 9371720694350722990108) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 9372080996614564446262) (lf 1941613) (lf 1941613))) (node (node (lf 1155085) (lf 3473761) (lf 140754334629998) (lf 1155085)) (node (lf 8929043885775664726162) (lf 1117002671837872200) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14295916741) (lf 9297978755151535980574) (lf 14295916741) (lf 14295916741)) (node (lf 66528306159701) (lf 17181139067) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 46732801187861) (lf 100066498052150) (lf 7674584201973245181964) (lf 46732801187861)) (node (lf 9224227824150015983770) (lf 774711504548495400) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 7527172394363048755240) (lf 16980353229) (lf 16980353229)) (node (lf 9150697582724241866934) (lf 85221681070094) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 55528894341157) (lf 107215269904414) (lf 9002947946860493013028) (lf 55528894341157)) (node (lf 1630279) (lf 123158188392544) (lf 1630279) (lf 1630279)) (node (lf 7047258149) (lf 9372062976718496792620) (lf 7047258149) (lf 7047258149)) (node (lf 141304224555201) (lf 1130531060825522212) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1597587) (lf 3359035) (lf 1098987171132375110) (lf 1597587)) (node (lf 3020251149) (lf 105565330522147) (lf 9076870070726705397868) (lf 3020251149)) (node (lf 43435743043599) (lf 963875883843239964) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307497500845) (lf 116561118134350) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 112709673787525) (lf 3457393) (lf 114354578178056) (lf 112709673787525)) (node (lf 134153036538020) (lf 138551552344142) (lf 134153036538020) (lf 134153036538020)) (node (lf 16577650887) (lf 9298122870339612098590) (lf 16577650887) (lf 16577650887)) (node (lf 134706483601589) (lf 138001863180296) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 221195) (lf 123154966773795) (lf 936838887815544852) (lf 221195)) (node (lf 16980091053) (lf 819749699845537836) (lf 16980091053) (lf 16980091053)) (node (lf 17114587351) (lf 963862685006020648) (lf 17114587351) (lf 17114587351)) (node (lf 17249018103) (lf 137999715434516) (lf 17249018103) (lf 17249018103))) (node (node (lf 8412490009117514285188) (lf 900812289282998307) (lf 1153052357631524902) (lf 8412490009117514285188)) (node (lf 44535120453701) (lf 116557896908878) (lf 44535120453701) (lf 44535120453701)) (node (lf 1892455) (lf 963875885051199534) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 891803996086911014) (lf 3350935) (lf 3350935)))) (node (node (node (lf 107763146522757) (lf 3260743) (lf 1130538760359821392) (lf 107763146522757)) (node (lf 8707709974640019669132) (lf 112163072270412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750395977) (lf 864783498035396638) (lf 53331750395977) (lf 53331750395977)) (node (lf 69826438094895) (lf 1135030264285593696) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 43432789794827) (lf 3375485) (lf 108856349229064) (lf 43432789794827)) (node (lf 1107989974220161190) (lf 1135043458626453624) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950537) (lf 7379481348182792060968) (lf 16711950537) (lf 16711950537)) (node (lf 9298276040562678857908) (lf 17181138952) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10551960982613777399822) (lf 878294296783290396) (lf 1044942872669356054) (lf 10551960982613777399822)) (node (lf 12819226783) (lf 95667175931950) (lf 12819226783) (lf 12819226783)) (node (lf 17248821457) (lf 7527082324569524437036) (lf 17248821457) (lf 17248821457)) (node (lf 2072701) (lf 138005084798996) (lf 2072701) (lf 2072701))) (node (node (lf 127005338427527) (lf 107215270019116) (lf 140753863868472) (lf 127005338427527)) (node (lf 14027399367) (lf 1135043455203901560) (lf 14027399367) (lf 14027399367)) (node (lf 16577781959) (lf 900825490670551092) (lf 16577781959) (lf 16577781959)) (node (lf 3162383) (lf 140754334040102) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1188972292462395396) (lf 3391829) (lf 140754334580840) (lf 1188972292462395396)) (node (lf 1071961176664227982) (lf 136352327729219) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 5704933395) (lf 9297933719155262193694) (lf 5704933395) (lf 5704933395)) (node (lf 893033) (lf 1144037459110920270) (lf 893033) (lf 893033))) (node (node (lf 783713206245908618) (lf 85771571191836) (lf 140750776483848) (lf 783713206245908618)) (node (lf 94905178124558540946620442) (lf 1144000076923781148) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1827019) (lf 7527091329569755938856) (lf 1827019) (lf 1827019)) (node (lf 136905775538359) (lf 1044920335097200652) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 1581201) (lf 1116999920441557020) (lf 1044925280483213348) (lf 1581201)) (node (lf 46734412161093) (lf 1144013271063314484) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876131) (lf 1116998272247857196) (lf 1876131) (lf 1876131)) (node (lf 141304358953199) (lf 138004682096662) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 57727112241161) (lf 819750793317302307) (lf 1153051260133146692) (lf 57727112241161)) (node (lf 1053954476615417994) (lf 6715371533333206204444) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 136904835670185) (lf 918839889314283574) (lf 136904835670185) (lf 136904835670185)) (node (lf 3359007) (lf 135250333057080) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 140750642962500) (lf 1106053)) (node (lf 3020251147) (lf 900818886352863267) (lf 1153049061915164752) (lf 3020251147)) (node (lf 130306960629957) (lf 9371729701549977747484) (lf 130306960629957) (lf 130306960629957)) (node (lf 8389501029) (lf 963880284305670216) (lf 8389501029) (lf 8389501029))) (node (node (lf 24740957888517) (lf 3162467) (lf 140754334679156) (lf 24740957888517)) (node (lf 64325255864357) (lf 954875284275494988) (lf 64325255864357) (lf 64325255864357)) (node (lf 1098999269653364932) (lf 954868684722700318) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867061) (lf 10402037768) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 30238650327059) (lf 12886081603) (lf 1153035863212032012) (lf 30238650327059)) (node (lf 8389107765) (lf 105564391735336) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 8265042157312772997160) (lf 1826911) (lf 1826911)) (node (lf 66528440393833) (lf 1130512367651176462) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 88255274414894044026257412) (lf 954870333990141982) (lf 9076861023945032040484) (lf 88255274414894044026257412)) (node (lf 47834057990151) (lf 918844284810657864) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 864791195690647598) (lf 7852564517) (lf 7852564517)) (node (lf 1157564759124213952) (lf 1098968479434702884) (lf 1157564759124213952) (lf 1157564759124213952)))) (node (node (node (lf 1409359877) (lf 3522875) (lf 140750777180230) (lf 1409359877)) (node (lf 4094009357) (lf 107214598160438) (lf 1153056760912593012) (lf 4094009357)) (node (lf 61028197523471) (lf 1144019868938387484) (lf 61028197523471) (lf 61028197523471)) (node (lf 1067481769849749676) (lf 138551351017550) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 95118293049477) (lf 3195253) (lf 1044925280483049480) (lf 95118293049477)) (node (lf 65425170178103) (lf 1008922877850550356) (lf 65425170178103) (lf 65425170178103)) (node (lf 16711868629) (lf 6641602578033813061672) (lf 16711868629) (lf 16711868629)) (node (lf 136905641205973) (lf 114357464334344) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1269899) (lf 136349106503715) (lf 936857579513495572) (lf 1269899)) (node (lf 4228309023) (lf 94567664304172) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 8265105207707556298792) (lf 1843297) (lf 1843297)) (node (lf 16712114409) (lf 107762541953044) (lf 16712114409) (lf 16712114409))) (node (node (lf 88858040197222780681601030) (lf 107213658636328) (lf 1071964470836232248) (lf 88858040197222780681601030)) (node (lf 44535120453641) (lf 138548129792078) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449927751) (lf 1144019870146347054) (lf 7449927751) (lf 7449927751)) (node (lf 3514795) (lf 1044926383417786406) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3457353) (lf 140754334384208) (lf 2617319431)) (node (lf 7449468967) (lf 13087801422) (lf 7449468967) (lf 7449468967)) (node (lf 114912724066449) (lf 9297915704756752678942) (lf 114912724066449) (lf 114912724066449)) (node (lf 1144045712696983726) (lf 1144052856703139964) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 43433863536647) (lf 3473789) (lf 17180327944) (lf 43433863536647)) (node (lf 1107989974220161190) (lf 774704907478728732) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1117015867253227720) (lf 8264925063722461151272) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 66528440377399) (lf 1130481581190922252) (lf 66528440377399) (lf 66528440377399))) (node (node (lf 999903581552459918) (lf 878297595318222876) (lf 140751447654422) (lf 999903581552459918)) (node (lf 17248559293) (lf 1116988374764159022) (lf 17248559293) (lf 17248559293)) (node (lf 843877) (lf 9297969755648862617644) (lf 843877) (lf 843877)) (node (lf 1711436586065690684) (lf 90170355646486) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 8486285992611741450374) (lf 918828892922937388) (lf 8707755023276515573828) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 6346391615862070296604) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 963875885453852724) (lf 1908841) (lf 1908841)) (node (lf 3195157) (lf 108862053597240) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1188989886728839174) (lf 3408215) (lf 1130537662727225452) (lf 1188989886728839174)) (node (lf 385065) (lf 138551351017539) (lf 385065) (lf 385065)) (node (lf 14295916691) (lf 7379481342685233922078) (lf 14295916691) (lf 14295916691)) (node (lf 1990771) (lf 9298276029010826690656) (lf 1990771) (lf 1990771))) (node (node (lf 114908697059469) (lf 92369916657704) (lf 1098992666072973320) (lf 114908697059469)) (node (lf 1548443) (lf 810734804009386014) (lf 1548443) (lf 1548443)) (node (lf 2056403) (lf 9150404808059149271080) (lf 2056403) (lf 2056403)) (node (lf 136905775440055) (lf 1071941932861472780) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1008911880251736208) (lf 878294296917508126) (lf 7674728330355460833316) (lf 1008911880251736208)) (node (lf 97926681079912863791333380) (lf 100065222443062) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892515) (lf 900814488709169196) (lf 1892515) (lf 1892515)) (node (lf 9445881521099734106334) (lf 17181138966) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 31338833158153) (lf 105564793757742) (lf 8560226107782356140102) (lf 31338833158153)) (node (lf 59928551710733) (lf 756690504540028956) (lf 59928551710733) (lf 59928551710733)) (node (lf 9150634525732254580904) (lf 1008911881861857334) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3490079) (lf 17181925432) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1597573) (lf 3391797) (lf 1130517868967493702) (lf 1597573)) (node (lf 11745468587) (lf 954870335466537012) (lf 9003083079038570184784) (lf 11745468587)) (node (lf 8707800064226900869260) (lf 819740899323330588) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8389500973) (lf 1144024269400817736) (lf 8389500973) (lf 8389500973))) (node (node (lf 9887652997285959254020) (lf 3178857) (lf 107756703088648) (lf 9887652997285959254020)) (node (lf 93091568025198314593337364) (lf 1117004870861127756) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 65426781003799) (lf 1135012669817847838) (lf 65426781003799) (lf 65426781003799)) (node (lf 112434676557187077582389300) (lf 90170355646472) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 47830836371463) (lf 112159850332195) (lf 7674584203072756809742) (lf 47830836371463)) (node (lf 12953559221) (lf 954855489643642920) (lf 12953559221) (lf 12953559221)) (node (lf 6510338079) (lf 918826688195428392) (lf 6510338079) (lf 6510338079)) (node (lf 1693419988264583272) (lf 1062934733740933134) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 99517145063557) (lf 878296496611885096) (lf 1062940778772758566) (lf 99517145063557)) (node (lf 98531217821735768159698950) (lf 1135017066924834888) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241477) (lf 7896026214343152943150) (lf 15638241477) (lf 15638241477)) (node (lf 3187075) (lf 140748494503963) (lf 3187075) (lf 3187075)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 1130531063778312272) (lf 2483134469)) (node (lf 130303739125925) (lf 1008913531129298998) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644900102929432590) (lf 9150503880653881835548) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 1117009268706312276) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 3252619) (lf 91263223513096) (lf 6346382602072256233604)) (node (lf 65424633258007) (lf 1008923977362178134) (lf 65424633258007) (lf 65424633258007)) (node (lf 1761481) (lf 7527046293573482151976) (lf 1761481) (lf 1761481)) (node (lf 139104664461493) (lf 129752774836232) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1279055281468424212) (lf 138549405024380) (lf 1108015258624950292) (lf 1279055281468424212)) (node (lf 8523341855) (lf 1116987275252531244) (lf 8523341855) (lf 8523341855)) (node (lf 193520556818512) (lf 9371954888128416448552) (lf 193520556818512) (lf 193520556818512)) (node (lf 1024123) (lf 138002668584980) (lf 1024123) (lf 1024123))) (node (node (lf 100617059377319) (lf 1134999476013858856) (lf 140750776483896) (lf 100617059377319)) (node (lf 57729259970569) (lf 1135023663994601556) (lf 57729259970569) (lf 57729259970569)) (node (lf 6912794663) (lf 1008901980485697582) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 1071947981182058534) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764852231) (lf 3457357) (lf 1071984262918291560) (lf 4764852231)) (node (lf 91277957943849737030778894) (lf 117660629778467) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1008921229187940496) (lf 6715389548831227346974) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1144045712696983726) (lf 1117002666804363336) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96216999387275) (lf 3383707) (lf 1062957271447273480) (lf 96216999387275)) (node (lf 66524279119913) (lf 105563586428956) (lf 66524279119913) (lf 66524279119913)) (node (lf 1007691) (lf 864790095776350248) (lf 1007691) (lf 1007691)) (node (lf 66528440279095) (lf 738675560435449868) (lf 66528440279095) (lf 66528440279095))) (node (node (lf 1581215) (lf 105564056289308) (lf 747687701855387684) (lf 1581215)) (node (lf 581699) (lf 105565197041716) (lf 581699) (lf 581699)) (node (lf 843811) (lf 7896026213243641315372) (lf 843811) (lf 843811)) (node (lf 9445872513900345000124) (lf 107762541953046) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 2751782949) (lf 963864889196724268) (lf 8560226106682844512324) (lf 2751782949)) (node (lf 1663051) (lf 7526983236581629083676) (lf 1663051) (lf 1663051)) (node (lf 7047028777) (lf 1144019870549000244) (lf 7047028777) (lf 7047028777)) (node (lf 3211543) (lf 138002668585016) (lf 3211543) (lf 3211543)))) (node (node (node (lf 5033271307) (lf 3391835) (lf 1130538762238869612) (lf 5033271307)) (node (lf 3691421747) (lf 139650862661699) (lf 3691421747) (lf 3691421747)) (node (lf 8929188018558074372242) (lf 9150368773764572102686) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16577896691) (lf 16844546070) (lf 16577896691) (lf 16577896691))) (node (node (lf 1543675923) (lf 94567664214060) (lf 1108013059601661960) (lf 1543675923)) (node (lf 1564827) (lf 918821195066474526) (lf 1564827) (lf 1564827)) (node (lf 9224371956932425629850) (lf 918839888374759464) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 135805995245751) (lf 1107970729880502284) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 417827) (lf 783713199668355102) (lf 1153029267752779812) (lf 417827)) (node (lf 112713432342661) (lf 1116992772810670134) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 9150503889449974857772) (lf 1990851) (lf 1990851)) (node (lf 9408965512754617893054) (lf 90170355810340) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046897705) (lf 900815587818102830) (lf 9076734941847163109446) (lf 7046897705)) (node (lf 59928551661581) (lf 9297915703657241051164) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449976939) (lf 900819986267308086) (lf 7449976939) (lf 7449976939)) (node (lf 3227941) (lf 1130517868833275972) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597575) (lf 3178809) (lf 1062958374113345606) (lf 1597575)) (node (lf 15772016811) (lf 1116999922052169780) (lf 9076861061328427384936) (lf 15772016811)) (node (lf 61028331806791) (lf 900825489059938332) (lf 61028331806791) (lf 61028331806791)) (node (lf 139104127639725) (lf 1008918479602712652) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 95118293049483) (lf 3359083) (lf 91262015422472) (lf 95118293049483)) (node (lf 1098981675319574692) (lf 117660831105102) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 12618104422856248672278) (lf 9371846796239801221150) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 136905641320661) (lf 10402332680) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 10256777044238822162438) (lf 116559172468820) (lf 1153035863346249742) (lf 10256777044238822162438)) (node (lf 12685058221) (lf 1134999474738790440) (lf 12685058221) (lf 12685058221)) (node (lf 8523604047) (lf 9150503887250951602216) (lf 8523604047) (lf 8523604047)) (node (lf 141303956300021) (lf 1107970730014720014) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 125905692565637) (lf 105564390883363) (lf 8707800042780114944038) (lf 125905692565637)) (node (lf 1035937878814244998) (lf 1008918476381487180) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15906676901) (lf 900825490267897902) (lf 15906676901) (lf 15906676901)) (node (lf 3260675) (lf 91269867438118) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630814725) (lf 3342661) (lf 1130534362313244752) (lf 4630814725)) (node (lf 846771849111306380) (lf 1144021519950659638) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 5436465229) (lf 9372080982320913285148) (lf 5436465229) (lf 5436465229)) (node (lf 8523735119) (lf 1117010368217940054) (lf 8523735119) (lf 8523735119))) (node (node (lf 7527046286980775231620) (lf 3424633) (lf 1044926379994693640) (lf 7527046286980775231620)) (node (lf 93696104730989123407855638) (lf 1144031966183538774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843413) (lf 9371720700947792756776) (lf 1843413) (lf 1843413)) (node (lf 9298276040563618513076) (lf 134150821412872) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1302559) (lf 139648916652158) (lf 891803990382395414) (lf 1302559)) (node (lf 17114341567) (lf 819750799357165614) (lf 17114341567) (lf 17114341567)) (node (lf 15101305041) (lf 864786797509853228) (lf 15101305041) (lf 15101305041)) (node (lf 2072827) (lf 138004547862548) (lf 2072827) (lf 2072827))) (node (node (lf 127005875314855) (lf 810742501865848876) (lf 140751447654456) (lf 127005875314855)) (node (lf 12101532530700077006856) (lf 1144031962760986710) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 15638257831) (lf 9372062977818008420398) (lf 15638257831) (lf 15638257831)) (node (lf 3522827) (lf 1107976778201088038) (lf 3522827) (lf 3522827)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 1108013062084804712) (lf 11208351879)) (node (lf 855780147877691534) (lf 123158188548192) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1008921229187940496) (lf 774706002561171486) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7449944145) (lf 9298276015816687157320) (lf 7449944145) (lf 7449944145))) (node (node (lf 96217938911367) (lf 3506559) (lf 140750642249736) (lf 96217938911367)) (node (lf 516157) (lf 963856091828633628) (lf 516157) (lf 516157)) (node (lf 1810635) (lf 8264952085320225423400) (lf 1810635) (lf 1810635)) (node (lf 113039213253971786519593014) (lf 882790748511567884) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 1286289) (lf 918841536836894748) (lf 1153012775078117412) (lf 1286289)) (node (lf 1630403) (lf 954862086713409588) (lf 1630403) (lf 1630403)) (node (lf 1892581) (lf 105564659630124) (lf 1892581) (lf 1892581)) (node (lf 14093884496544902529118) (lf 127553751547926) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782921) (lf 1135001675037114412) (lf 1153035866970128452) (lf 2751782921)) (node (lf 5302214667) (lf 9297870667660967264284) (lf 5302214667) (lf 5302214667)) (node (lf 136904835915945) (lf 9150593965840568942644) (lf 136904835915945) (lf 136904835915945)) (node (lf 3440925) (lf 130852286480440) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11476770955) (lf 3318163) (lf 1130537662861443182) (lf 11476770955)) (node (lf 16308936883) (lf 109964249645128) (lf 16308936883) (lf 16308936883)) (node (lf 64327135043605) (lf 864791194616905758) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880243) (lf 130852286586990) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 95667175841838) (lf 140753461166088) (lf 46731190509587)) (node (lf 2056371) (lf 1008893187614048286) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 1008911880922333224) (lf 15101304989) (lf 15101304989)) (node (lf 135805189939383) (lf 85221680791566) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 1466531) (lf 819744752982736926) (lf 1153030367264423972) (lf 1466531)) (node (lf 7822338331541218279556) (lf 112163072114764) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876069) (lf 9150548925446248644652) (lf 1876069) (lf 1876069)) (node (lf 141304358969569) (lf 1130512369127571492) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 11342758052) (lf 1008913530592428078) (lf 9076861042636729712710) (lf 11342758052)) (node (lf 12249124497688531337228) (lf 7379472334386467536924) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 15906726091) (lf 1135007169977630774) (lf 15906726091) (lf 15906726091)) (node (lf 3162407) (lf 1130533261996294212) (lf 3162407) (lf 3162407)))))))
set_option maxRecDepth 524288 in
private def p41802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x193c1ca824b10924e8c0d853ad8ae219bc328855d0bee46129d5c65d23094ea615887150522207c9ba53a7801e007c2d0848d07054e963d9806ca74721fc40353a180660dba9cfc5810bb54e7612781b0a73718b49ccc5710d794e5e8c487050ece462a9cac7030c9215f29c9cbad0c7e2f229c8c0630d894e3e33b85a10af94e361aa805b07521264423d387108e047a447c35d111d4e2e15d9374a7130e941e185db0b0a45ba883c031005a441a423d36f108d4e1e2d9849907294e169b1805111364e0e03682cd90fe1eea165c2cb05e60b329c0c5950e5e17ba985c17126154dfe35e827f0c694dd60b99374a6fb092c074537b90061f2e45b87caa6f305cc0f181b126ef4d0403653758b5a01640d9439b86be0e6a9b9c17301ee0ac40d99371823e20149b7c8a30fb14db6030839e854f065c151c2a705d60a8a944c06325114dae253839aa6d30f3c2cb85e8a6cf138426d83450ee51b1e37687d28d8305e402081a28c6b1b1c2b186c08c6318d42b08630a6cb1a3c3498e38a6c716ac2ed53618b4a06aa9afc6770d7d4d761a082c48467190c88e418b82e200dc119818a8e1319dc9ac47058e0a15ac384535b86764a92470c8e1105f0b9c419882e903b230440e53598b821d9c381535780fa02e29aac12f025202e29a9c46d0d0522be46288aea6a301f4071421982fa0864014534f8b6601449a6c393266e01ba99dc05126754d2e15981b2a69300742be48b18b6e0e4e1ab83928d37163c0c7869b0ff2228c458534784f60c1a9a2c2ef060208fa9a1c17b0b8a15f28cec04f00a246729a0c6530f654cd61d79334a67f01ac3fac7f5267b23143da4811916e204299ad329266a01aa99dc35707264ce6035933790824cd646187b2a5af006c96b533387720eb47555331842e097a997c44516294cb67f2828d1e8d21a64608868a65715f43a1867d09ed4ca61ab81730ffe21040d986d907294c9e38a870f1fcd4c961e885e8919316e42f547a991921ea445fc8830a691eae3d588bea6470d541b753218fe64c7e4618840a63b138c27a8414a6370acc672531982e2062a3a5c7370e954c5e12f8650a62b16e42f4530d8e864c32989c3550b0a0ecc1b753118f8a1fda987c651042e0c1a986c67909ed4c2e14685870076063240fc2db0ffe230c40f53098d721d5a983c3d907f54c16294814e818314ac1a58774817b02f400880c0a60714041ba8414a6031d0429386fd0ee54bfe092833301a2051a97ec6b50d4615f297dc7390da21d7a97cc3130c361d3a97bc33f0ee94bd624f927f0fd51d662838758a5e71cfc3ab87590cee166c2be52f18f6a1e6e006879b0f314bbe30183e6a5db1d04372877309ca1a0a975c5370ec64ba646a8880a5cf0d243bb52e58b2e0df2971c59903fa17b2970c58703151f4e1a287708f471e8c3e952df894e0e8296ec52f02dd4b6e2df81d0a5b316542f552d78042038a96ac283060d4b4e13d82c68a8b151422d850902dd4b4695f8820a59f0c8c19381aa8eef1d043bb48239146208a966c35d02f2011401452cb8b3a103c1be52c9918a1f3a963c31702dd22ce3d188b2a58b3c6c78c84f6a58716940228380a58321fc41e52bf918a1fd2940c3c90ffb16f495d47a78f4e1ff2042c12f01091f9e94087e6a57b0d7c1ce52bb86be0e7a95cc5c3255b172c13046c586be4ab233dc2990b4619ec36252b7832600a2954d2a90fcd4ad631b8264a5671eb43f647b18f621f9a46ec59f0c5d1d2639b874890bf237442f52b18bfa1932957c74103a617142e48776a55b172c1cf52ab82f6074a954c8d711014a9e2b886bea54b085c132485b8a2610cc3d8885aa5470d7c1d152a1a50614da94fc35f0b960e8a94ec17b0b96074a94dc77f0f021de4723446b88d6123a94cc8390f8b22dc3e247d18fa2043294bc8d710b54a56086929390764a4645187d0a51f19dc35e528d8e7e1d62945c8c5106d4a262e581d090db235c43652878fba220a3d6c7ad10bd1ec63d89285910214da941d23b11054a0646b88c6a4ff1eac4385275a4ea32640b08be0a4eb055c93a527d907a21fc3fd527b8a0e106a93cc31924ad49de40c88c10fbd49d60a88c2e8ee31d043b85273906e231444c5271825604bc071474d8d1e0c3c3a6526f8bfa18b2936c81911822332935c21704c149a62dd85e8a4cf085c3138195048117ce2af87028be317c42af85f2a4cb15ac2b8864ca4c7157c2b0864ca4c31ebc468525f810e181c92b4c81866e3202453c7ad114d491e1889246a4bb2354463525b8e72147c31f875ea4a30c34928525982fa05fc1835257842e091292ac73f064e18a43ad52538e6e1d32928c7370d1e1d323eec8cb0fb9493e18f8217032249342068240a49b064418f823e902f232c40b524b86c20d8c27b524988c61212923c6170e9d491613d9243842e0c7c1834137824604da920cb9101a22bd291fc277057d223e2d083828cab1fcc329c8c30ffd03a632985690ca9039e073801901d11e5e3cb888f0ab9237645488dc901f22a4407480d91ae203291ec197040948ee46588c8a46f1ce491b523991ae1f9a91bc521024a18fc19b8763028e48d646f87ef91161fba46ac8d711a9328e043824497430c7c12047e38a26145c65147af8f5e1f8a59bcb37012a2e82919c4450a2614da918c3e308253986222844b1cc1) (ReplayFast.packedGroup 6 0xe948c083ab03fe45bc2cb85ef0b7646249dd913ca64b42b48c085bf264a0562413c8d7104e0b9a9ddc2b509324eec0fa912701ee047c03387d98fb2228c3dc5325875645bc0e9c597264905660e9815900c6018488b90ad009245648b281e3227a0ac49e842dd8b7a0b729e8c173049a00049a081ae82b3074c0ac9180a77305cc0ef93b8a79f19dc38052898b2601ba423c29108fe043241dc5af085e0e4a3e8c0d1267505668569179227a05648b2804927760f4426684b7098645bc94493bb22ca0d5c02485bf224e03dc3e8918909320ad442347d1a24e45949e893cf1076461c451829108fe1f429e8d127279e461c2c6847f06e14f3e2ca86770d861af4383827b06460a729e5c8c30f661f3e9dd806c82b342b48b2917902b21f3a944d15903c61f5603693410f311f3e024913d0f9e45642df835727764e0403491870f6a1ef44628831106e212c9c391890e5217bc2bf859722de4f3c1b847cf83c616dc9d8479985624f220acc049227a0d5c0ea90ad277601b43de883110964e1c8c487290f66230c3ea87bb10fe201c3da88c50f9e1e648b2912701ee4a24086847902b20e541c8811d0aae16dc0069159018e017c88b415983aa012424884cf02b205a457a811916d64f240de9158a5131ca42dd8291230e16542f441d383a642b243ec17b25111b8603886710dc221f440453c38de20b2a96dc17b25b54ef618c823e87070d741c1484581aa1f2c42253b78ac219429dac8c30fa93e061ae80431f0101c60b98070a75f03dc08f53ad8ada15bc01453a386ae0aec9c393c9274621229a5c05100d94b7e3da806c9f070d7c2c98043078a3e0620883809177013403642dd8b2e0b72249c24b01c90b0e1af85bb07964b7a0e9d18103a6124c16148b98b7e17aa3ffc7ff11861ecc00042c3a78e0b0a459c64d11231b942be42c3941e2242160c2c105860c1a448c5530a9e45e402888910b7e16e48ac9185277601ac3dd887f100e4e72448d179116646240288551112122ce8bc80510afe15442a793bb267601ac3da87bd0f761ecc462883110fe230c3cc884b100e1f541ca8491116645649da8677117122ce2bf85eb277615fc45988b9a30e1634992916e9167154c2a886770e0e0aa40db913d278603dc8934891a77601ac3de883110964ef20e9c49303a521f641888ba8dc716cc1ab938709322124371887f1171214e2c981d50bd507460bd81d0907b22cc41e482d8f6a01a2322c5bd078a165c2f7449383ea45920e9d181141e074a1b7c173009e01c62da934a80df17f4317400180de000403842dd878a17a2156c35500660dc20e9c1d3055a4562157c5fd0ca10ab68b291790b6e01449d8913c83a746049e39165230216fc0bd82dd22f201441ab85930c0e3e0c7c093bb00d61ed43de87bb118a20c443f88371096204c32282a903a6092c992916f06de0fa444891890b660ab4157933b072a0f6428c849309b221f443a888b11ae20b442983fd04e608bc11382e69123092c1548891276e462a994c2230c5d22462b8862f044609ca322d17900a24eec03587bb10fe20943de883110961ed446288370c8a0d5c9df93bb0b260b6c14488912796461a448c677275919168bc91650e1a01441ab93bb00d61ed43de87bb0f662314418887f11862244425880727a245640b985b711624f240d89329055246242dd93b50cde15743229185275e462a9e8c051277601ac3da88c5106e16fc9dd870d06ae164c992916f06e20dbc23c83e927a24624388918723161d449ccd3990c554f462df93bb06ae164c386932522de0dc423c918b279a461c9e7c47f224d4f3633b87510d790b768c08a0f05b94f063ee87e8a757087c183533da67a20da96cc1730b6a0aec0d94a0f8b7a0d7c1e5839e85bb460c8bc9165230201449dd806b0f7621fc40393c105524f248ac85bf05ba1c343de883110960d5c89e93872312283c2d7918523161d9c07481b724c617aa507c05123024eec03587bd1062212c1ab913d270e1eec43f880727820aa49e4915905ba1ecc46187d5104a1ed446287cf0f324cec1ca8491230216fc154870d141e4b648c393cb05b1283e8c491810b7e0aa43868357036e462c50791870cee4eac3804a0f8d0a4f2c89382a301ee4f0c0868a0f08fe0f448b753cb8522449a9d6c6c308f212349d653c982e616dc0d953c185ba1c3402893bb00d61eec43f88070f7a20c442587b5118a1e641ab913d270e46249e0915902e616dc0d983950362044c125824d001a445c03980e502aa03aa9e3c73123154eb61b8916e85bb0b748c48051277601ac3de883110960d5c9de42dda75a456402893bb00d61eec43f88250f7a20c4425872927820aa416e9164a78b220c29953c38236003409f8073018e03ac88b53c18b7e462c9db93c10b5e46143b39264a7830d5c1ca84910e0a4eae3b393aaa75b01449dd806b0f7a20c44258357275a4efe8c493bda70e44f29ddc02f224d4eb62db817300a21ca403787bb275a21fc154880703654eb62dd93aca76305cc15881b327621ffa9dcc24d03614ede1ab870726b212448c285af07294ed61ab81730b6e06cc1ca82a909221c1a9d9c24b01d54eb62db817306ae1ed43de87bb118a20c443f88911096201c1ca81b10922092c9d68706a763230c3d9806ea75f1d9c2db817306ae4d6438285710922)) (q (ReplayFast.packedGroup 6 0x1c542ed52478072491a9d8c58d06e14ea612681b0a7374e6c06a53a3849a4aba9d0c5bb0e424f3a8add15b22ce07848ab539d8a9e4c8a9cdc7cb0f394e5e2768414a24f449c1c9539580ea1e6a9c7cb1508822c6a9c6c5b90bd94e26383870106864e1e295814ea70b0f940424f7f9efa3dfc27b537b87e64c8a9bcc72f091d4dce2d58392a66b015412685ad03614c262e183a0a48f0fcc98948b1a48e22c2983c5e30e521cbc341857ca5f74d842db824d248d4be69328836a5c348ec41952af81aa4dec0d85247909620240d8515b83ee07748ad516f8b8a073a46bc73103a5232e948800c918b172c1d048c3818a1e6a460c5b5266922de2e093949157013c9bc48a987624e12451c1e327611a6e0b8869a903f013c40f46e380b61b8a450c17b255d227e1ae916e912b012c9cb46e185661b82449c04f2771222e1ae938e911301749d1487f86ae4e1a3ccc05d0f3121ee0b892e090ef1cdc97c48758e7e4c22431c51b25f5218621e9306828f04940a3418f82e2063a0c4c171031106360b8818c8273048c09c4135824604d21b6c35506d90dce1aa8372829304940a44145824a05120a1c125028506d60b981b4835f05cc0d7439586ae0e520d8c17303611d9639c87648ec31ce43b0475f8e721d7a419c737248d1d3639b874c87230d5c1c8439786ae0e5a3a7c7370e9d1d8e39c87628f9f1c7c3e7407b906601ea3f8c8330fe11f9641987e490b3222c4444831911621623d2c8310f491ef641887bc8f4321fc3d0484990fe212242bc8a910ad213e454884e909b2304426481991822062428c8cb10a1202e465880a8f3f232c3cf4855919621522fdc8d70bf520a646b88289037235c40d47bf91461efa10ac8b704291f0e46287c287c3230c1f0479591861e5233ac8ab0ce917ee44f85fa90a322842fd455d912a1572415c8930ab9136643d84d8905321d426c480b90ee1362234c86308d11efe430846887c321441f042e790560b9a3cfc82905cd0856405821480f71efc03d400d8f3e00323cec79d00191e563ca800c8f431e8400647a58f4a00329b6c7510b364e6a9b5c5710c594d862db805d26a710841c9483b80ae20ea985c05d27914c161af936ca60305e49b052ff8e864d4a0c5c58b031522c602e88b0a5ef04ac98252ef86c24bba3acc73f0eb14b9629092fea5c707c498552cf8e824bda965c179259d4b0e1ae92caa53b0d7497252558b7e4b8a07dc12d01f51a0e3a18682844305f4110476f8e821dba3b9c7410ee51dd63a08774839f05ec0e741cd82f607321f3c36107cd04f6094813c835705e40d541a982f206a20d2c1790349069e0bc81a6839705ec0e5437f86ba0dfa1c2c35d070918163a286048eaf1cfc3ab47558e7e1d523a9c73f0ea50e861af83a0850f05fc143447786c611da0d1c1790345053e095814e8eb71cfc3ad5245862a494a1c0c35d07010df61ae837ca3170d1498040c18e8203028c4c0632539461e1ae92c2a30b141c92a516f88120e02124c2fb05ea0b1a121c24305da09221cec35f09220e728b2c5c325753e062ce8f80a2b30d0492248099062202241bc5c1106d44f62e085fd0af921c626c8871093d449e3cd8842a22f0ad49c650ad8b8e4daa44ec4811106219e465886690f300cc036437186aa0dc20d9c173036521061918306906f1d9c38047cf8b364f323ddc02f00d90e8e0b9939c82b30e8c25c83a30f9e42b489384cd005e45941af815903f244f402687bb076e45bc41b83a10b864f423ddc35f02b207e403687bb10fe201c3308841230a170c1d0484182b2018c0309159272e445a1d1d0ad02b20e8c1d287cf26e607e48b28841094e462489e8713056a33bc9c882ca908342b40ac83a3076e45bc1d287cf26e607e4893916506be056489e88370742171c2e5918905961c4c15a8cee906f056403193a722b24ea48c343a3a15a4dcc3e7912722ca05640fc918b227a00bc0ac81f9009a01b43da87bd118a20c441b889d0746462438993891a210e8e017815903f20134036835f0b8e21048ac8063074521c643888c110f14e260ac81f907864e248b783e906aa16149d0484182b216b43dd887f100e45e442053978b5a4ee28c5c4b7094e34443899188a2f301849514841a772445a3e7d0ad22f21f3c89e805102b20ec41ab8841270e4624393918a8f9f1f3c8bc51838b061c3c9b147cfa15a01440ac83b10b560d5c0fc8841072a12443e787bb10fe201c8c1915927920aa48b281730362093c8c28071272d460e1ab93bf0b92460a3e7c05102b20ec40fc87cea307056433386612306462c8c293d58bfa4f4e3b3864ca7a319848c2529f80c64a7a939d27326c54e260ac85a927121c3c33386612316461c8c191850b364f2e2fe93c78ea218aa9b9c1590b9e0822420c159076207e49e58840a64b4d04033439f8b7a0d7c1cf518180b24dca0acd181278e05621cfc3a5073d05669e9915922ca42b4027918127aa16548c3815923124f44893415982b2460499285bd06be0e949b553d5a64a4f4c8c085bd02b20e940ff85ee8dc3078c02785b50e221b829e9d181264a16f41af8159074a018c1cf52eb8a2a4baa9e8c2910e22207a992d325278e46029ddc58d08fe1a6240fc1e30566207c03847c791861f1a9b8c05101ee0aec24c937127914c968bc9325215a45648b2805d02b2) (q (ReplayFast.packedGroup 6 0x4592a1ac11b0b7250d2402c11b21f62014a3783a522ca47fc1d8921f0b7216642f6546f900a046ca3791ff0b864594a3ac4b725454ec623f93b0a8e719ac07892128f5b013c0b980330f360f7c21a84d98f5a1362402c57f00c247fc87d8805243e0ec4a3754718b4a0f34215546f823615fc8b791a50b6e454c87d804f11464712402c11b0afe45bc8d2806123fe454c00794270b3206a414491c50f320ac4402882305b61c34464516f80be45baa36c075035e51ae069945f821e1e6aa2dc7b30ca62252a2cc7bd0001513e02081a691871ecc9da86530f6a05cc0d982b101ee15540d788c327f1448e14681888aff44dc87d91c50afe46940f1802f2246012c12680670f66194c0d782b122a54d4e2d2945ea0eb07ac2c7829300ce1fd40c6457f8afe487c891811b0b8a41d48f291c526a6463c1e89254a6a751649a950758afe487c87d9123009641d491491c521f600cc08d81f5289e1ed495f9443231e166492a81fd099a232283ac57f243e448c08d85c5238a41d40fe918f26a615fc90f907503fa516c8c750758236165483a546183fa06a2a1bc72f0bd14d4e87d81f50062012c03387b5257e510c91487b3263e06340c4854f0b2208ac8f2911320ee484c9a9922da8a648b29a9d0fb00960e941e2935323fd41d6a1b88c8a0e3151c22d486f878e4aea2bfc11b0b8a15fc8ff8063254612dc95d457fa1f607e489183b10b5621bc8f2857f006200b48c7911328d6102426f457f8b5643ec1d881f922464cec2109213079a41c42bf85870b06463ca309228a0e343ec1d885ab2246012c0fc806b0f664c7c1ca84912676108490983cd059a226c9b1870d245a151c267946d238921be2d590fb07620d5c0fc9123009641c483a80330b0a01ac99d87b50f660b342108427085a4a2c98f889b24260dc4991839526c6118c1f4943b1052202c03a922d10ca220443785470a62127c22d91c50e2a059c24280f714ba1e6aa36d0fb091a48a489b85830e2a00bc454546ba1f6461c1e69213226e1084017933aa8d3161ca0f54678b4a01141c252ef81024bbaa1ad0fb074a0eaca1a85eca8cb15c42b086c2a8c700b4025806aa8c31234a2fc0450705517603687b5257e507a252c4a5094213da3fcc7f9031951361f49322a8170f04215411b8236502aa1dc58528ad489e2a48456a0ef165c1e7842a823750eca13922721f641dc839944d23fe014408d940f0756444c8f2802d226e50fc3da87b3257e194c1d191a500be517c8c7822b03120a348e2543fa1f6444c01680668237489ca2691ff0b5e43ec0289427023647942cb943f234a093c45881b12426201c1e782cd085601ac0169112a87f046c8f29227289a47fc2d790fb00a250eca13907720e6017ca2f918f28ba00c4a1f9212a8bf0114a04545d8b2e0f3c215911321f6463c018806b0f6a4afc115818928b74714a2cc28d226d10ae021889e8237489ca2691ff0b5e43ec028943b284e41c483a8033267601ac212842b083e1ed43d9921325164afc329931f276a0e8c1ca91a50236463c2c8941f28af0dc4991846307fa215c26c411b80be16fc87d805120ee41cca0481fd0022074489b82a922a603dc08d813f01e2038aa04c1fd28110e8e2d883a2a89b489ca1d9431289950ee891943b238951563d98066a87743eca1d9451805e44daa1dd43b222643ec913804b284e513c3da87b3257e194c98f9455234a16fca2b91ff28a24954916918f28a6510c9145457a81e20eaa2ac5b11125510e1479442a8a7165439585e8a8a3489c1e4944d8cc6484aa1dd0fb244e09440259427005a01d4a2787b30f8e0354211842f289a50ec909544f80ce43eaa26d0fb0096509c913842f23fe1ff40318067234a1ecc2d886531125512e1668066a8930fa4a23c5912645511632981b322a550c62de9430a887163c0c6537b8b224deaa20c5af005a50fe20f933a8c0b0f8c302543d84f60b22968d2d105b550ee1e491fe8ff31fe4086540fa1f6503c1d5804323c950e62a4845ca86f1cac91654358b2e4792a19c06b268206c2a18c3c9260950be1e28380a85b172c0e7542b805a5092a14d3370725503e87d83a5075e0eaca07542580965092a13d1c503ea43eaa12c83b266f4cdc03454238f2a50863e08098a83f00dc1159318a83b00f4146818c8367016415881b2a837168c0d454198e6248b2a0bc27b06820b22a0ac55f2575504e18f9256a82316640d3540fa42647942cb889ea817502c90f540d8b224c6493e8370a817198491354098b7e1664a03c1d1039e06a48ac81a6a80b16940d454038f8a1e72a00c5a5034d1fe694887f8a7ff153422e44df8cd6484a20ec5ad03ce06c220bc41709be107297cc76725f122c62db805d049e107c45844938b6e01743298493036149ce2c29273248d4ff612e85c5255545be12e916ea7f70d0c164447588ea19fc07d53f981ee046a9fbc69d0af94fd64408534a7e70ce41a853f18a6a202c441484580ae20ec1288844a7df19ac0ac53ed84f60a729f5c5c9039d4fa614192fea7cf087c2be53e584a22d1a9f1c1dd0f314a662c48075007208c404c929926454f8693188c8a7bf16e42c985eaa6270fc498953dd8e564db29edc345060d4f6627e8752a7af170c95153d1826205ba97dc05525f54f3633b871f106d4f2627d8412a77f17f444553b98b06) (ReplayFast.packedGroup 6 0x5492a93c2ef060209149c18fb31dd604bc095835d06be3ff480f80390b6e0174a948f89045616440eb93192a4e1fcaa94cfb306be407c02e85b706ba3ff401c8565025e04ac0d381d51d6e0eac03587b32a4f194ca92d3a92a4706c49d98f16a70704b4097817b0b8a00a41ae835f0aca15cc9c18eeb1ffa407c01c95211f12069c0ea81fd1fba3adc82883b700a216ac2c2806b059a226c2ed87130c9a41e43b39072aa4354640f58eb6aa330d747fe859100720d7c80f8eb70756547a9c1c4e309ea0d7420d951b045a2744a90951909c613d41ae841b045a2744a908edf007e0d7c770858b0aca171417786151df227843ad947728a607541d293191d121fec0289382aa4308b42c5856506be0d742e282ef09c600dc1fb8ff10cce3fe430a900f13c21d6ca3b945303aa0e94752951f80a25172a8dc56506ba546c11889d107ee3dec0d381fd2a3b199c7fc551b9dae069c0fe95198cce3b9a4ddc12d025e26f44dd8028aa2f08b476b48758a060c8c43a5515812a04e2a89c1b7040d544621e8095027244fc1fe550f82fa05ec12f550d843a0992a85c35d06c2104aa84c6a50d6e15f2a83c5152a0b463ca81d2e90a6954062b5855f0d85463e198918ea9ff4a1c29b54fd8b420e0ca7dc0b1027953e60a394f7a55214d2a7ac5150a2e3262a79c33d06961e42a78c45d082d53be8eb90e9075647baa76c3b5076643e2a75d1df21be0ee48f154e986521d5aa73d2ef09ed52be87d94aea95b142ca5654e5837207faa71c34904cf1bac293877284c7099c17a8262a9c34a8443b54df88c620a2a6ec1b70595536e37e82c8a9b31b243b954d7836e53561248260a9a716640d554d18b9e1c5aa67c3490ee9530627e94c0a99b17240e654cb863a4a32a64c641298f0cdc2918762a98b206414a54c38b3e069aa60c787251952fe39c86d304ee23843b054bd81a2523295ac0c3256952ee2cf81a4a9731bb43b954b7836e0982a5ac27705a60a52a59c1a52963168c2cf875aa31f14548c754af8c361d2aa56c32925190b961728225052949b634a926c87fb0f641fe54ab8d5a1d5aa54c1c326b9521628d9484a90f147ca4354a791a647faa52c30f0d2a494a04dc0a50135528e10b834904c952862908337290d527e0c8829ca93b16fc2f4549b8c821d8a04dc09b005152660c881fea92f09ec15051a58a464692a4ac61507b21d3c418c83107f1524e1ec83f8a923175438d548f835a0af2936c30f24da494aa46c32f0a3a046436c8149057e1fae40e87eaa91717140e6548991aa1d8a237c46f01f521ae3f2886aa90f18fc3b154858da21d82a41c23f0b3e06a2a40c3150c0e1d3aa3fc19128fa1d44120547d83220a7aa3dc685054151ce1ec8434a8a3017c014544590b214c2a1fc0ad0489509e19b8761283348d40a3540f8b8e0e6a9fcc0870c0e0912968c6470ec549b69368296a45b236491d874c90bf1d8c42f8434a4530bec120521f8d1a494a909c51f234947fe34692448913122427b51e58a3e0e2436e84630935471636e8760a34b0cc48c7c6d30ec1454e13b8826a27f215c3f048319062234289bc5a30349444e1f384f6a1f7233c42b83fca1771b2416450a5836e097a84fc5990349016687d805900ba016c84f4059a1f642ec02c90a4a1f701340278051227d21062c8941e900b07a4a0f47eda8860a3c968457f8b2a51da26fc04b00cd046ea1a941c80e747142bf87ed1082046c24984df00e616e4a1390fb00da1ed495f9443245a48a22bfc7ed1082046c2bf849328de47fc26f80730b72509c87d940f07560ebc8f2921326d21cbc8e2922928861fec166943e8fdb046c2bf849328de47fc03985b921f61fb41d583af23ca484ca0c93688fdb01cc402918f238a046c2bf849328de47fc0fe91a51082137ca1387ed28f52106a2890fa892701cc1e88492901f16dc0d847998d861af413d8840892743ec8f280330afe1e648ff849300be46948a991370f66194c9f191c4892747943cc91ff21f600cc1d284df284e15fc407918f0b225174889807d226e1ecc07694270afe124c08d5137874a137ca3d44938926039412e91a4901f47943cc91ff21f600cc0398805074a137ca1381fd28f646948e287ed8f6616dca224799879601ca26fc4df21f501ce87d807309bf01348a94073a43e01cc8ff84df023615fc1e3946e80e743eca2890fb243e0ec42bf811b28f61ecc32993b522a601cc20e91a504ba1fb4154857f226e4fe409f947301cd01ce87d921f076251ec3d991530ca6509c2bf811b00e60aa43f691a50f3247123f6c05f27f901ce87d921f076251ec3d9931f0b56454c329839507264ed43da8357284e15fc08d86372616469402f807327f244da039c24b018604fc9728111066603ac3f68073101e1e6c0ba8256a8f7509c03690faa8f300c499f9468a86b1fec9d2c2cd00012016a1a90fb023615fc8b791a5009e509c402918f006201ac3da92bf274a51bca3c9113283e51a42c8921f078a4792a3cd4790afe4e94030807d01da0392a3cd43521f6046c2bf916f234a013ca138805231e00c403587b30ca64e94a37824b083a0f2c90f53a5a86a43ec402918f0062046c2bf916f234a013ca1393a523fe046c2bf916f234a16dca139445238951de2dc872b0bd550d62bf811b21f60e94a3791ff076250d490f546f80c2)))) (q (q (ReplayFast.packedGroup 6 0xc0412290271aa635de398902e9aa713d427181d308363fc41fb83731aee1a346bc4d4183d6162ca0f87fb059a1fdc3e282310056350404c800700cd35060f5858b00560fd46a08d53074a0f3c1e2945d00a240526a9c3e9091a4a726a7cf1128de40526a0c3f70b1616e44e98d4128a6403a6a0c1eb074a0f24a2e80511fe132f646b85b90462184401582ef0602091427a812d09c604bc6a08cbd03aa07fc9668599032e106c6a78d5307ee274c7e48fa3009e019c3d9865300e24024390953387a617a26a9c1d50b720bbc2718d471aa64a34a2983a52a723ca4797804f2a6554e60948c01020e130c6b94d53825230046a38d53020e35cc261872f2629354e6a382f705fa3cac3978d770d7e0b4c33b82c71aa5353e27184f508360bbc09484f10eb6123c6a78d47180235e46b98695020e3d126a7c3f71f92401479782910c2a353aa99c5892a5b4c8ca3bd33d00d532f66a0823111ae0bbc18082452a5a54a45838cbd0b2a51dc7cc4cbd8b7213d417784e30eb632f4334861502b232dc20d844f0b2e17b2a96c8d705de0c0412284f5025a138c09792cd0b32427c20d953304623e7c7e481df2a5954ce11882ef05fa07d4a9f4d418462235c30882ef0602091427a812d09c60bf4097953903ea3504a9992cd0b32427c20d953f854232dca3b83f7201d54ce2dc81cf049607d411895330f6e54f640882729a83235c0fe8d412a7704bc095825d01d53506a9c82310c2200ac7808d4100ea54f43da87c301320fdc7bd83cf2a7554f60fa802b09bd54ee1f484550a9a3e62a9cd53903fa3ddaa9cc8d7025a04bc8b78f77259a49541d28f071f924a661fb92989a830bbc180824509ea138c20c80f502b20fd459648d791ae35040fa865d1fbd54d6071826491af235c6a0c65d1d75272675280451d2d235e18082f7139209841328611005654d46a0858b0cce197433490551dde421481e85bf2862408c028945d0756235c800553586020bdc4e4826105de091427a812d09c604bc966841b025e04b4966865d2a6954de1e99380aa6b3bbc800823107ee32dc0fe866720a9350632e8f8c939318441778301048a272432e8d40a9f3145ca7c55338056019c0268f4eaa633dec1d58f7caa5f03c40705521809a4eba6a0d5171f1a3aeca908eef005607ac583818b0fee1fec3e28d40aa5b0fdc65b4d41859a350407884df1e31350677784f509c63502a90ceef005607540c587fb059a546c75d4d41883240f41fa8d40aa37075427a84eb09c613c4097812b09be54626a0c4f509d6138c278812f0256350462e8099018a546607592c493930bbc180824509ea04b4271812f259a106c32e90011dde0fdc1188b2d02ce35724ddc5bf039d25d625382c88c230bbc1808245025a04bc30889c902f24b344a4802912ea26ec118952e9377138c27a841b060204a417b8eeb20d226ec1308fb3049e27e404a894e937707f4330905092eb0bbc1808245139204bc09681790052138c27a92cd0836184417b89cf12ea3bac8348ffd07e623e481c9519137603c4132551984a203c478b497585de0c0412284e309ea04bc09689c9259a106c0bc80290302184417b951b04c225d24e4c61105de0c04122812d05ee04bc4e49517139e5464132826102f600a41ae95212a5a274aa97c65d1ddd54b607888f8aa433baca908f88aa33545c096812f137654b44ba90691f12093c7d9817b005215b40e781d52a3125d64dd812f025603ac096812f2a4e05ec014835d12e954b64dd812f02563bbc12880eb1d99545ea9695171dd5272630882ef0602091427a812d05ee138c097841b06ba00a40bd82612706549c4dd952d13923baaa96c22b04623e22a93d52704a209347db552789ea13ac27184f11e06093c9625383825e04ac07549c99db63b3476b824d045a26ea4a4c12d025e2522308c9c905de0c041229383025a04bc308822d04623b5c0bc80290aca069c0ea9526aa5719a4772552784620d7c770812f025a08b476b92cd1dbe3b6ca93805d0b6e3a2401983ab2a3d549e2b9856d2a4b0c0417b9316aa3f04bc09580eb049650ca4a4c1a702f21594014461185de0c0412293831392184427184f50836252493889cf01e2274a4e7c12d025e273c4e8802893a7274c1fa83f11dbd274e77283f71fe92526180812d05ee04bc095825f137625d401489d312e625244e74975825627544e889751293034478583f71d9918464e482ef060209149c184f5025a138c097835d259a00a42b789d32a4a549c20c89cf2a522654a9583a502522524308843f1dca3ab40ac90150122547aa94d52903ae07ac74d55299ee6077c74b5527879e080c4ca952703da07847b955279f0a075c7d7552585de0c04122812f025a0d740148567270613d42718381083204bc096835d005215d42b7830105ee194412f89d781e249c24e4c2ef060209149c1812d09d60bdc0978eeb1f66549c01481790ace15bc2ba8f890456075c4ca95291ffa54ac80f89d32a5a27241c4952513ae200495f9469283e41442c785e920da1934375872b0ee554b60bc82ef0602091427a84e32a5a273c20c83cf040554b60bc8203079e10fc81c552ba5760f14101552985de0c041228fb302f23e240eb8eeb0456265427a84e306ca210420d87f3139e194c1f990392a4a407c9408202aa4b04bc09585b700ba) (q (ReplayFast.packedGroup 6 0x1c3c7dd44d9824210d473a84d890bb18dc090812f0256030c075951f086a097442e8e7b10153c7e097812d259a07e400386071dbe00cc3308eef10de3c7c77085ab00a24ce47f54f1f806610e44378f1f1dc1269e6a08439230607e4003860706020bbc11f8661134e3b5c777803110de3b842d5805100d61ecc98f8feb1e3e3e4e76f8f8f8b3a3e4a78fc0510b5639cc0fc8121267601ac28c87b5286a4a2c76684272875269e33082ef060208fc6a0918303f2173c003802d2aa655542d5805128f201ac7c68f990f6a1ecc166928b263e226c7f58491134e0f347bd858506e2176c23c870d26da4be47c7870f1e3d554e0fc84f509d6138c278886f2aa63e34a3c804b01e24b12aabc6c50405491e246837c9a8335043358ee49a8313d4271812f025a35049668415000e167c8c1802d03f2555c2fe862b00021ed494592470cd63fd482593b10ea24102aacc24b2705555e33593ef8cc240f26a0d1831a824fbaaaac1f909ea13ac27184f11efe51e44d4c04d1eb5269e016812900023c947a782090f66013407b89a9134e32d45f580890f29491e096812f259a3cd49238f2eaaa749c41e3830105ee0bf41328b432a4e172c95589751189460e8c195518cc23aeaaa5c075085e21128c1d183278f07dc74f5183800e3b1caa58ea51d1255242fe812f025621bc754954f1d86460caa880eb1d16015c9e35551a78e017402b8e9b04ba3a2a9e3c87f1d25460e01c85851086212494592bf11364c8caa6918307d23a5c75f859f278d553e2e093d4aa9b07b4a34554b800e0c0409682ef025e4b3411f86611d7617f42ce862f080e55263358eacaa8f0ddc01455459d8e1d443164f93880e01ba78fc1f91dee3e4ca3c8661009e012c8408fbf2a763c7aaa1d5430b8a17047df5543a10217247db4feb80a20e527f3cfdf1fce4f547f553cb9d864f547635091a12241f484493d5211942462cd954121024f2c84855418b3619dc3e790851f8a54fe2fe9342aa6f40ac81787cf204d50de2ce9436aa574cdc43f5523833608faa8ec59d079a50de2038380a75b07bc0365369856628b21cfc1d3073d35d6096812f2759354e2fa87969a8f0c0417b812f025616e42df826101d527262c995328c2317f42f493070bd9124e1e882ef09c6101c9b481d30c620e7e3988756800f001c75b800705de0c04122861113923ff4775802b073e41440fc83b70926351c33090689a8f4e0c12e8d531f65124e00382ef0602091430889c91ffa00ac77584e309ea106c1cf9051076e07e42c28f170096518c3da87b3059a4a2c329931f1136491c99a90391f6619848348d470bb61c3483c854710de407c1ca849108aa4be4249887f1ec5351e2d485ab20e6407c25383c711890e7e7fe89d3073e0e941d587fd203d274e0fa8fdc873f3ff41cf8f890b323cf44e987b50f661ee4945865310464ec48368d471aea407ca1b8fb303fa16fc0d281d105123f74a2cc2a905b61c342f55437825e04ac2db88932a4535d62cc85bd0e5e0f2c16185ef00e607f47d980711fb9351e0268f62873f07ac42087fb059a351c828839f203e01441d5806a9a8f07ac42087fb059a0edca31806b0cc23c5c0279069270609747d9439f83d621043fd92c1059a0e7ca31937b1e2e50c481c49c980560114a8b8f891d6e3cf40f589c913a73d8c4e6c04d00cd27260f587b5257e448c7ee48d785de04a417e8c011ae6041c14e8d4687c301d404c4007800e0f842fcc6691d590f8600382ef0602091430888d71ce23a24118802b09ea0484271812b087227241b283550b120fdc20d89cd18ba15244eb8d751d16145c29980752532220404c83a50f821f148b288391d520dcca2c879508ce20a42fc842707c1272630888d7000e3a2401589c91d4a05c4a1b83cd22ca3aa41ab945913ae3a2c03a89d2a8b3016c749544b83d23a7aa1bc58b2627201474f49d39d1e1fcc3ca80f71d25074e2ca9436800f235c308802b000e074c77085c313a63b9c2c081f92626512c3fd92bb059a0e94000531383f200ac096812f259a4c4c437c5c310dd4c4e76f83b71dca4c4ca2c883e93a7001c0e98ee1250254aa0e9c00711ae1844a8e8ecd0cce3b9c2dc953913a60eac76f81d30e623be24e9c02b0cce3b9c028806b0f6a1ecc94592bf0ca654dc4e981fd1db616dc9d455379dae162ca2549d3805604b409792cd1dbe3b442c493232762274ca9b8ef2aa7307d476e551d8056275c77283af2869512ea8b93191dad50d6028812f025603ac12e8edb1af3077c65ec5b72a3d001e46b86110056001c65e8d7900a250d43338f152706092c12e8faf03be16dc0d8951f10020eac95f8ff9031601147c2543580a200ac333929d1ff201147c281eb0316507ea2587faa53b0eac94c4d799af2199c80c4d798b864aec1d283c11af2275c3338f149af34a64a8e4d53809e16b4a8f4d4f874a0ee4a3790189a8307aca1a9468997b001c33486672069001e46b8611005632f42c581eb283e1fec1668d411af207ac2c5941f0ff60b343fb87c5046200ac6a983a500ce001c025809907ea353a6a9c1eb0b16507c3fd82cd0fee1f14118945d28c6001c04c83f513a63c4480a83c528dd350665e88d70c224a046a081eb0b16507c3fd82cd0b7200ac6a98d7980a2019a6a9c4e305de1d6c0f5858b283e1fec96082310056) (ReplayFast.packedGroup 6 0x3f49785311825609b46af8c590c86034478c52a7968209b4594507da54e18b278ed02720fa20ec78e530987a6001c2c9862f0c6215a488352ad8b5e4cea77ccef90f6a4afc7f1900ea33b427c76e8fcf1f923ddc028859128b9427e0f5880583ea3dda249c593080e18bc2b484928d37252475d8e8906020bdc34d8e9b04c216c49c18e8b00ea015440293a31e3f077474f4805885e4a04754469b9292001c2c98e890d3618c431685691d4a0c0417b880504ca36342f6812f025a001c2c9862d0aea15cc01481fd008d20161f48039039e4e0c0fe8e8b1d2e3a7c03a822b0b22201498880989b1b113c938469b9d4a3aec2c9830105ee1a6c77982610b263bcc74d824f05ee0bf474f8ec70ea23afc78f8d8d0bbe16ec76182c705661c446cc4d8d9d3e05e475282ef09c613c475f87571e3e427c0cb8e8f091e11fc1488d8ca13f164c096812f005215cc31789f112021e1422785e89e3f0bbc17e82a1213d3bce17782fd0b7e07f42f5909f0d5a0a8234dcebb1d2e512c2c98e971e3e3bcc1f4862f0bea164411581710e8e00e41aa82ef05fa21043f98e9f1d8e1d448ce8ebf053e1e5c14785af0d363aa41b383c91a8946763a88ebf0ce23b0c8c1c72513913c7e74b85a70b7e16f474d95291d52093c02e88410caa06c2779c5912626164401c87fb2582460c99149499de6252400385fd0b2618b42dc8f1f23070e94883c5e9073f0bbc271839ea10b00c40168ed69e3f0f4c00385fd0b2601bc3168f1f02f616e417784e30bd242143ab87790c99421631682ef05ee1d4434e8351148615f278fc5b905de13ac17b84e30c9a3c7c2f487790eae1c843b94fe383d621024a4c0071de63e3c1f68ee71d663fe4016908912923e1442085910ff60b34637945d28c6013c78a953b1f5d31be1d283ab22ca40624a4ceb32112167c63789490b4e170c2e2919d1f5e01ac3d9951f1ed125262fe859f0c5a01bc8448949210a3f8c025953b1e293f8e2cf806f07d217f431690891f1e3fe427582f700d61ed43d9928b263e4c8c2a7858d20b61d4443790191fd6124432686510ee606dc33b8fe30e0d42167d78f1f009e459403590190f66275c2db8f698ca6224c78a494982f20bbc27182fd09e225240d280172a1215f43ab93d30d053bce00383ed06020bbc111823f0b3e31bc7798f691dce21bc80c90850b82171482f8faf1e72077c9b88f5ea10b21bc80c9085211307d47ec508580a200b403582af0f6e41c6125953c9fc70bbc27187270e46416c3ab8fd90b1a18ac0fa83e92a593da600385b91ed21ca44e44f698b72001c2fe84eb05ee3d143b9873113913d162dc864c9e3f0c0417b812f0256113c32880e304bd3bce1f6800705de0c0411f859f18de3acc2dc859f02f217f417b82fd09e227241e987290bda49547618e9f058e4c1c9b48e9a98df04bc09692cd074a45946378eb30b7239ee2f48d778e623b1a637c3a518de0eac80c85b91aee17a2637c3a51ff216e42f48731201d0fb60038301025a0bbc09783ed18de39ec26c92cd047e3e3a26cc3a522ca3a1c1db83b109b13a1e75483a91d4939ee0038c6f0bfa0fb41d28301025a0bbc17e84f1025e39d41ae859d259a08fc73d8e891d2e3ab4115803703da51a41d687f71d521f142e1946f26123a2c07a84a707c223d41f4857d06fa18cc35186829cf704bc09683ed1cea4b3463783a503f20ee41d88ee5220e056480a946928de1fec78882cd09bd39d673a83b707723fd273acead07663a92637cc6f07da55441dc93ee9b6b27347ae4c6f87da0e94003830105de31bc11f9551076e0ec46da8ed71dbe3b84018859d080e0df444a8ed1091a3b34779804b20e936d60fc830105de0bdc17e802d0b52225413286611f1a400411594690b3a101c1be87fb1e821234166907d054a546c6d9c293195d3506aab8be498df0fb4aa8812f025a4b341db89a78cc2400244ac30105ee04bc09580eb255a4c1242ec7b500cd0fb6003812d025e460c0fc8d41134e4b3478f802d07da21742d485ab00a201ac3da82cd2516226c3309001112a16141b885db0a921c3484281671e821e4c23f875120f92256800858526460fa4838908490bb0fb46a0835f08720c0427582f7025e04ac1e390ad25761ddc2e5826101d6549c2a48db11b6a36cc63787390c7e0cdc97545a98cc2408a1f6cd41025e04b44d392cd07da13648c18f1f005a001c2cf81f910ba21bc2d485a70b8a3e9c027951f00d6516c78645a98b0a17f4016865127aa40ac2d488950f6a0b34945889b2646176c1f4870f0c561d448134895805a518c0358f0d009e09747d3485d90de40ba26cc86f1fe10fb600385fd230635044d38f1f005a04bc09692cd0b3e07e42d5805100d61ed43d987b7059a1f0c98f881111363fac24883ed09b2160c802900f025e04ac3a8862d0c56088c1f483e104e64ecc78544d98b56176c386900f25f240243898fc887db460c6a089a71e3e07e401685ab2676014403587b3263e3fac28c8491059a226c32987b52516001c31b859f087216141b893230bb611e423183e907da217426c88950bfa18ac73a85c50c9a18bc386863708720c0409082ef09d60bdc2718e7b0eae3a1c3b9867710521524aa086c31102493429889b49cf71c3497c8751264e3d147f18f69211203dc88b4e758e1a3f1497c87511f7e))) (q (ReplayFast.packedGroup 6 0x16dca8f8ecc83130fb4249869b11ee001c27a830105de138c01684c7030207ac362823f031210547f89289288240020c4c4931352131c0f582ef0602060411f87b70d3604a40c48c01165a273c6b680f506f235cc46b88051e6506261ae8181025a04bc0c48029132f05ec0ff418985de0c040c0823f03d600b4249869b02520ddc1bd8b2b17fe35c407a88051e66041c00087f5031120160f5802d025e04ac028944128ba01ac2a787b5257e0624075951f020e3ca47a081b727f91ede096812f132a32dc4cb8cb52a8e4c72263c49307da1a6c47b800709ea0c0417784eb09c613c4263823f1efe2014028802d0b2651040358f8d0f6617f4944931f0c5a4c744a48a7a898f26a40168493000e0fb434d88f709ea04b4271812f259a10542638bed03aa07f47d3804f00d61ed43d987b70f86194c40883e10746345a5f6c12f025a05e4094882d196e341c5f689ad0052066c7998cdb020e130c68c482d83ea3f3a263c02d00a24cdc02884f50926138c097812d259a10544d4802d07da1a6c47b8007105a07d403594410f6a1edc3e1881107c2131c68bc1fd1bb217f42dc86511863092c13944c789ea124c2718415000e0fb434d88f70b26341c58980f51a8e345c22285eb098e3472416c02d186220b26ecc4f5060213ac17b84e309e204bc09582612a3120b6028812f025a4b340168fc91bb2077c7cf882d25161f0c99183e10a9e3c1c1c9916f083e3f7a6ecc12f025a4b347e48179025201ac65b8bed135a1ed4014928b03360db4795810719b530c602881d503fa3e7c9b085b72a3e3c1a4d4c493000e0fb434d88f709ea04b4271812f044608ac4d48f77259a105494486631fbd29ee0289529274526a653d87b3263e194c3da822b044600b4249800707da1a6c47b859303ea26a46ec944118623e342fe92890c5a4c744a493a39ee64d842db951f1e0125261ae85b9025a0bbc27182fd09e204bc0bd934300520ddc4a485e8986351041ab928b044600b427a812d025213ac27184f1025e4b3420a928920024c8c2a78553267610849628f412a3e3edc0fe8c309bb34a2c115822309ea04b409484e3025e3df496684151fe24a241aa93232046154c1d18fa703fa3ccc618cbed01124e8a4d4c69b135129ee34d8a7b135301444d44a7b805a01a247bc4f5025a04a4271812f1dce3acc81a9019005a0ebc1ab805111ee37641158f85259a10541ea8ff9186229ec0448f39105a4e8e945879b01fe0db26eccee71d6640d480c88f700a20ebc01684f5025a04a4271812f27463e140bc92cd082a0f547fc8c311ada29f4014819b1e7237640838069267a0db29d1c8f700a20ebc016812f025607aca20806b28ba41543da854f0f860f8478a951f01d609747d748f780a20ebc016812d025e0fcc7fc92cd1f0a07aca2e854f087e4cea34dc49307da283c81a869b0cc6415234dc49307da283c75990351dce04bc096835f0d3605ec014802b000e13d427188f7082a3fe41f986c51f0a4e8c8b780f521122c4a9d1c5fd0b3e064c31746c5876a1b147f148f7800e17f41f68a0f1dce04bc096835f0d3605ec014849306020bbc2ce92cd047e3e140b8822b0c5e3ce47598ee7005604a41f4837706f651bc07a8f1516622b3c47b804b00ea0f8407f9402a7071a74341537b83fa17aa9b8c4150c5d4ce675693138cc63aea988c1df03ea3e7a984c06b26820e8a93ecfab076a3e8a923c04f264a0e8a4ebd03d076a400234dca0f0d35252634e86830e4a1d5a362d27d26f51a6e1c3849307da0c0409682ef025e3b9c75990351f5e00b40ef804f0cc6415434d8ff9259a08fc7c2820304562c1c07a8d4f28ba153ca8f469b809e077c01683f3076a01ac3da87b32516194c991854f112606c4aac8f1489271a6c1f684931d663b9c4a49055060204b417782f7025e0f1c44a82651e2a09444eb86c5259a08fc7c2822b2aae32b2362c3ed09263acc34d830112920bdc1e3889504ca275c7738f1520aa3ce47fc92470d8a3eba923c35500ea012c0168173074620043cd80f71ebd275e0ea81df285a3eba34dc3ed0926252418082f720321a6c1f684931d66252482a8ee7025e04ac4eb8ff90756552ca978f1493af3b9c003812d025e1674966840713ae0f3492349d79e723e14028802d20ea416a249c949000e0c0417782f70b26124c11f89d71d123aec98493131d524c440fe82611d8e4ce41d293698e6217a299cd54b27063a2a988c3d30bd94c266ba819307a635dc2f849d785de0c04249823f000e164c4a482f713ae099498883d3261249542f695270b7a331c0ef93279db63edc7d3954b1e054c4e0bc812d025e0d7c1e48029032617b2988c94913ae0bbc1808493047e001c1d292552a4e0bdc132812f025a4b342c993090bda17c42de873106a24c440fa8cc4a6233f3c1d58fc8a613001c1778301092608fc4a489d724aa549c17b826502f2164c096812f032635d401485e90e620d444f852f184c24e0a940c59305de138c2f685f10ad21cbc39887570c5527be01680331dbd124e4a4830105ee124c34dc9d704c9124e1e9849302ce50e2249d3092706252400384930d360f4c21c812d025204bc09592a708a24a0498889ef1a7e27c46d489eb18da302c4f680290a2e14cc13883110056011c4418cc524aa065c3ee80591b1604e409b80670112) (q (ReplayFast.packedGroup 6 0xbdc17e84f11d860b3c25484990576365a371c05f1d36078402480611d5216dc0d888031022199c75b800f1a2e09ca337c12b026703c40734037831200dc754806305ee030c180825f1d3609340998e931d360bdc17e8e9f058a07741588cc28beb232c0864133831200dc75480631d36093417b80c30602097c74482ef026616f42fa82451d6e08c459180f50792197475d8ec70ca215849b445f5806e3aa409985bd0312018c17b80c30602097c2fa83c9055e4ce22fac1330b2600dc75485bd1cf5071e2e182ae8267062401b8ea900c6081a04bd5491d6500de0618189025635e47498133037a00dc75680f5038e10840fe8af916de3acc08c83ad175212dc5c84037826635e404b82511d76171412583571d1201d40c4800f06020bbc17e803703fa3acc2fa85a52a3a0f349d38245054206aa2fac3871d4a3a1c65b403783123a4c74480491d2e3a3c01b822b02e2075407b87950fe6448c74f4133812e3a2418082ef025604cc11f8e970456512c2a9cc4101a232e20e3ce891d2e08ac1778301047e030c75680f508422cba099cd79012e094475d824b2916062474983571d1201d4061804902663acc2d58e8f01ee00d40e38ead01ea10841d6891b224d071e6bc809704a23aec125948b02663acc15485c503123a4c1c38e89003e154c7528e8725323adc2fe859f0c9e4d0c3ae866f0dea1b8c76141338312003c00f830105de50446a38244812f04cc04b81891af206e474485531d4a00e40e345539d120624007830105de0bf4a8e83cd274e091475b8e8f1d7e08c4a008e97054a512c6d941c783123a246bc8e93012e06e418080c305ee099409980490bea071c00e800f003e25342278552929b3a942a48455074a0f4c94c8eb31d6e17f44a687f3106a553474b859f0c5606a4747950927623afa4a6d31f10fe4f2a2a9cea503123a241c38d791d26025c0dc804912ee0d5c03a800f09ea138c1f4841b13fa345c1f087c10f2a154c0b89323129a3a5a68bc2231a2d27f641a88390f2a1f140b880991d2e088ca61497781ee3a3a4a6d2551d0e3aca2fac54905de04a417b812b02de0d4474f8e8f01ee11741e983cd096e13347598ea525f2445c7614133831235e404b81c31d260d5c7448075018601240958ead01ea108457c891b16de035408787c90f3600d474740978186025c75680f51ae1025e21c81891af23a4c1ab8e8900ea39c402481210a923a7c74780f7006a25343ca800d0f361e743e0936f0f920354069842d084e10bc0a08ebb12ee025c29985f51101025e01a822f0266025a4bbcb4d02ce36a22fac5c51052125408f82ab104e089c10a85f50ca125360908129025605d40bb894d13fa25dc09985170a66050441388809af30e1c0618d7380ca06226b8c421168d351e2fe82f705fa164c9ef93430dce0b2268bc22b29863a5a65ed5090d064f543ab4cb7855e4a6475b4c018ae61594227862e97ff0eb41d98ff097db19847774a7b8aca15cc31749fb9dce08ac7c2449389263b7a4d4c6f10591252627a84eb09c613c4770822b1efd23de7b9824d1e01235e3bc8756900b0e9c7fc469b86020bdc978449384563dea1f6c421049a27ea0c4c30105ee04bc09584930d36062480a88d7207a0fb41308fab01d6093c07a8f11085e2d1a1f6c49303123ab434d901500a22014772894907da05641158fd51e6a507c89143ed89260fb434d88f70b7e001c2c981fd03a226a44e7c7290bd526a617b82fd0591235e24981891d5a235c4a4c1f51fa9235e46b80070bfa0fb4249869b11ee16e432881891d5a4054028880506020bdc4a4825f197a3eaa4a4c00707da124c34d88f706020bbc4a489a9047d25262fe8593251218b44a4931c935307f492a84cd27bd235e249869b0312405475683ed11ee001c180812d05de04bc1d283ab06f23fd4966823e8f6f077c2db933a8d8b3fc4028841f0842400478585fd0b72194412e8d791f4506260c486c5100a10fc3db4805825a04bc84292cd13dd1ede362869b0f6e3b841d7849303120fa400383ed11ee164c17784e3100a169c2d785b70b663bbc76d8ef70bfa50d40bd93d50c5603d448e92f2900b0144a1447b787da124c34d88f703120fcc3db83e9000e164c180812d05de04bc331844b2002403c2fe85b925121934315823f0ef21dec0bc93df15424ada3dbc6c5005a124c0c483e907da1a6c47b8007060204b4177812f259a08fc944866308923e3481181eb00a24cec2a7945c8d8b06241f483ed09261a6c47b8007060204b4177812f1d120fcc75292cd047e4a249894189800e0fb4249869b11ee13d409684e3025e06243628e97259a105498985b902f2164c3db85fd0c9a18ac17e84f1088a3b1c3a893d50ef61a0c54a857c8f6f4a24097812d02f22a340148ec703261cc49ef46c583124c4c1778301030208fc00383ed09261a6c47b85930bfa16e4944862d263a25241e884c783fe17b21bcc59306f1062600383ed09261a6c47b8593060204b4177812f03120e941d783b51fe24b3411f866320460de62fe85b9220e18b20c4c49307da1a6c47b81891dc254e4028812d025e0de476b92cd13de3b7c03587b525164c8c331854f1dde4cec21094351d990de602880070b260c041778181006208fc03587b50f664a2c98f94471dbe198c77785fd251218b44a48edb26c2) (ReplayFast.packedGroup 6 0xcc035933b0f6a1ecc216842725164c7ca2b8fea8aaf0fb481c83cd08130fb481c88c3001e3dac7fe84090aae3ecc3e88f1700c2407c75b8f630762414483b8597274e3bac1c18f3d20da1f54016847901ee3e240ed858f05261fe23e8c7d11ec51f5683b830105de0bf412282a126011f467b58ffd1186003c1f690390fa23adc018802d1f123bac2d2889e8fa31f440ea85571f663dac7fe88c30092003c1f690391d6e32d47758075049a1f5265ad077113e169410147d18fa23ada3eace8728a91f4606185571f663dac7fe88c3001e0fb481c830105de0bdc12f81df049a2c2407982452802545c656455788123dac7fe88c300920fb481c8063203e3adc1d8905120ee165c2df93a71dd63cf4836802d0bda07f483a8f8888133dac7fe88c3001e0fb481c830105de04ac7bb8eb70faa017c0318f17203e3d8c20480f3048a3bac016946300ea1ed43d9931f0fa2155c489c16719111f4665a94012a2d155e1ab8049037a06e4489879b0aae1f444f94913821e04446c880d10721102646187d500c6407c1ab8f6300be3c5c75b8f771ed63ff402483ed207204ac2048eeb005a518c03a8af512262c443da81bd0f36043c5b547d59d6e3dac7fe88c307da40e47cf8f1701e201842048f631dd600b43ea4f9f9f3e3d8a7eec65303613e7e7d98eb71eee230c02483ed20723e7c0798eeb049a00b4a3180751d0e1eca7cfceb71eee3dac7fe88c300920fb481c812b08123bac016946300ea1ecc9208e869eef3adc0fc90511ed63ff4461800f07da40e483b81d506020bbc12281eb28223e227b5c36507da40e427a84e30a92117422a80f308351f567d98eb7203e077c02487d51fb906be0ef824d0562137c9a081ae8813010c20493549def0c041778129025e02e405e80410481230e00383ed207203cca1c45f987560e4a1f6c8c31e2e3adc02583ed1f1200c40f58f6b00d61ed43d98fdd257e4c7ca21906d0bf2407c210933b10760e442d99069092241cc9e690788bf30fb47c48eb7006207ac4618f1700963dac03587b30ca617e477583011dee010c1ae82f71e563ecc12f81ff266a093466383c520a13dae4618f1700960fb47c480310bf23bac77b8043074a0ee4828859707063cf4246907520d93cae096812f02f6018c0144ef787da3e247fe85911d6e0ed477b8f3d02363f7277bc3ed1f1207bc7ee49d38b2200fc4e7d33f2631230e1f685f91dd610e418082ef048203b427a812909c604bc05e80b70086104a1f6c5f91dd604b409781790082273c7d988c313a64b340148ffd06be407c02e85b707da3adc01981df2a3d0fb62fc8eeb025e010409689d302f200a41af901f139e3ecc18082f71e2e097c1f649d393a6273c7958ef71e2d3cae75b89cf1f66274c80f85b70092230c2fc8eeb0256077c00087b30ca606c41258f2981da039a77bc0c300c9274e02488c3139e3ecc0308eb71e2e3d8c4e98ffd006609340ef806b0f66194c0d782b11fb9274e03088c3139e274c335905093a73d8c78b8fb306020bdc17e83c504be3f74162824d05623642461c9cf1f6617e47758041074a274c0248eb7075e0ee41da901f20a23ff47b18061274e3c5c79e802f1dee07544e688c31fb93bde2cc82ef05fa0a840d449d38bf23bac0208179025a04bc96689d30051273e4e78eb693a70d7c7fe83a7203d273e4e7812d025e0ebc1da901f1ffa018c96649cf93a6012402f80631e2e3adc80f84211dee3ca42df85991e2e3adc80f84211fba07d49a789cf20e53ca675b905103f2407c82885ab1d6e108499d802f1e793c7e0fd80009def07540fe90510b564d324e9c5f91dd601040bc8439025a04bc966802906be407c77b8f17084229fc4e981fd07a9274e097812d02f217e4775804100520d7c80f8f17084226bc4e98eb69def17e4775812f008210e427184f5025a4b3420989fd81da4d522fcc08713fa3c5c77b8eb713fa3c5c21c8087000e013c0d680610bf13bde7d9805f031127f675b80c3087213d4271808708320c0417781291dee062412280f500c627f480f4ef79f66077c0438ef7087213d42718419075e0ee41da901f20a23ff42cb942f001e001a77bc07500963ecc7b1802d28c61ecc1268e869d1309542d88423255d3a1e0b987c70ca606c40d780d30aaa043c3ca4e71899212cc1cd4dd9849a2d124fec42113f936ce29181469a9f0ebc6a74d79a07a0e8c7d54d71a48e3e9a6a3c3150e9d345e08c86dd1ed532f646584230842408a65bc063285927f656d8b2f012a2e6a4bbcb3715c5232e27a84eb09c613c478892c5083e3c32371c129025605ba337c3af288117e67d98f63203e3f7481c85b7075e228a01bc189006e3a2c02f8e9b1d263a7c1588e890cde3adc11882ef0602091417e82f7058a2c9c07885f91d6d19be3378189006e3a2c030805f1d360c0417b86e31d760984127866311963ab476385bb23051b8e0c480371d16017c74d8f1f0cde062401b86e31d1525369ea92f28dc717f42dc85931d26017c74d82f705fa3a7c16282b10ca2036458681ff0dc6088c74980611d52017c74d8e9f27c641c440146e3803e00742fe857d001e0bbc27182fd09e218b465e81aa8c23164c00e801f05fa13c42dc86108cdf3accaa48189006e3a2c74486e3049619ba371ce8b00be3acc10386e291973a4c74d8ea909d6))))) (q (q (q (ReplayFast.packedGroup 6 0x34e44f80d3085a1f0c80c494989d60bdc17e84f10d061d443b947c39e1a20b4770808d08a6518c3d98653266a3e9c3da87c3005a01d42cf8189003a003c00f82fd09e216a42fe85c52686194432681b90352069c111809907d218ac4a4902e9117490458881b91685114e1dc9015074a0edc6c68ff0885b034c44f81890092003c4168453076216ac6b9842d005a01ac99d87b50f660b3494587c3263e226c4ce888b0cc23c62445ceff0c6e19ac445499d831202342cf801d001e007c17e84f100ea1084217888b1eca17f42e293430ca219340dc81a9034e088c04c83e90c563dbc4a4d5090ece1a0a445c049003a21fc4a4899d035a550c2d5882d011a3fd481e90450bfa222c82093b91fa926760d69543001e0234a8e900120124f548074949835a550c2d5808d003e1614991837107d211e47f39543105a02349dc9090885b16ac1d8808d024239cc76689490f6a1ecc945931f07260e54213842d08423b94a8e89ef28763b7a4a4cf1f1db921062c2932288a73d7c78a8ee70312034c44f8065011a003c4fd954b20aa17142fe80490b3e007400f84530446069c3e8c1b90ca1114e04685fd00ea00b441682ef09c601ac3da87b30f864c7c04c887f07d2417c4a6862a81a7227c0c48049105a023418082f702564d14842855300d61ed43d992bf263e21041ab84530496097c0e182650372034c7c28ee71e2a3d7c0b8945d045601d43cd854f188204441ca40d386ae0624024882d210a01ac3d987c7263e4d142d583950fa23c0476b8f4f00ea034c0888119133a1e523e8c1890092161c41685ab011a0484a3c866b1ce63b343e88f931dc9210680c894910f63df2229c18908a6080c0e08049105a4214046889f0aa601ac3d9931f1082310c65c947917d921060c48203038201244169085011a227c2a9806b0f664c7c3da92bf003a3e147738f151ebe2104a2e954b10fe3fe42c7905520be2f969df905a8aa74d140c4800f0aa60ec44fdc493075e40d22a9d01907720edc80a8ff11f1e16a2229d345113e0624007882d011a04ac4fd84530926252478685531959124e1d883ab2a3a3fe2229c82d113e421424984f509d627ec9a28189009204a427184f100d61ecc98f8cb508a6332c65c8f7e88a72c245f28cad198e114c2278311199e54446644ccb83120124842806b0f6a4afc321826d10f6415265ccf0110763e3265accb904da332a583c42f2675124e44f89fb011a4d147c7882d02522c1c5848be5195a0c444a4849307563314663816d089e333c664951119952c1e9a28b0704da059c65949fb905a04ac07a8b1515d22c240688f150cd63c4244fc189105a0c0417b806300c2097c44f9345040627ec07a8b09160f09b458349fb8312018c44f820305ee0184180825f0092003c416808d038e0f044fd8faf1ee63b6c65a8fa287830f04a1b49fb831201244fd90551f1a3bbc8008cb5876e51e24fdd085268a062402483a3100e0b340358cb504aa32b424983b713f5227e0c48063040e227a668cfaf0cc23eda666c3c11b1932d678a83b71e15310e157808c913f0624007808d0b3e069c0d482f700c20c04031825f105a04a427582fd0256227c65a95271612310c5f280f50a4239f47758cd10c3e3a1c1cc85c7199a0b3c3bb8cc31a2e334a775c439025220b45f283151d6e15246674eb7a5421d3a743c01d003e023417784e30afa18ac35287570a9a0f1c22a4e7d8c5211446688ccf062a48cc941874e9b1b101c8c34cb585ee0624030830100c6097c0e3808c913f02340c482f700c20c04031825f105a227c0e39526913f0bdc0c480610602018c12f8cca905b02344168853105a075401b8eb3100a07b474b485383f24222416c1d50b26227c0bc88050312007c42985bb105a17f445993de905b075444f8805006e20b40fa8fde905b075444f8805006e06249888063105a39f402f8d8d085e32d273ec3a524a936360fa8f06996b16bc0ea889f100a00dca9c802d03120124a14485383aa227c402803710a616fc98848c386020bdc02f82650399214e0ea8593113e20140c4800f0352007c01b817906020bdc17e84f10592214c988805f039a09942fe857d0d421a0a402c0411009227e84f944b1d2d20f641e93ba90cb54c474b45578aae40d2402c59f0476069a3eac40d26a9155e4029018881304b409785730aea00a21f6c5c10ca1023675b85571ffa1f547c48591007e05c41aa8409074a0fb481c8e7d0242227c80f805111861ed43d982cd25164afc98f889b06e24c8c1e990510b5607cc9b1933b072a274c0c6851907b2118c349882928ae2194046848502021e6a461c89f203e01442ab8ffd0faa3e2401f8409074a07ac035489f87da40e41e384088fab1f540078041000d1f5620483ed20721f541e990508fab3adc20483ed20721f541e3901e8fab07e402885ab0aae3ff4019858508120e943ea889f28c64cec3d982cd085e4c7c44d90691fd6176c248870d20f23d8c97c887f00e5227e04384090aae01442d58ffd00660d541d283ed1cfa048478b806b267606243da87b300be194c98f8f631f663fac3309375092a146408987ac8fab01442ab8ffd006610241d283ed207204a4097812b1dd61f5478b80ef017236341f4805f2646039c7d988350ff3092c7ee47d58aae3ff420483a507da39f409087d180a2) (q (ReplayFast.packedGroup 6 0xac02084d91e5e3dec800889504ca161c785804b04a2350403392470f6a1ecc7d192bf276a23148c4818d09220aa407e811f1ead0f061af882d011a04a40978f2b0faa02fc7d180ef044608ec2d68f0b1ef6224c018865510f501be00080d3011a0e947c0882d1ff20ed481a806f024303cc3ea406f8756406401983a506020bdc0078c6f1e72415444a8f1504ca012c03392470f663ebc9da88c52312124415493af1ebd0006069882d000201bc7fc803307823ebc20e9019024216dc027806b08a63da43d9412180020f047d7804f01a602340908f85040e201220ec00107823ebc02780d300de3fe4019882d011a04a4097841d001e01840908f1500d63e143da87b304764a2c32980bf27521fd61f4939c883b0d7c00080d3025a04bc20e8f850f5b05e40208028883b034c000841c87830004069806f1ff21eb41af8f2b00820f047c247ad80de3fe4019882d011a04a4097901900a210747c2823b008202fc05b83e9081a01ac81a87b525164c8c076854f1e2a10b6210933a883b01bc7fc83c19e721644416811b1fb104860378ff90b2200cc4168129025e01ac4e987b504464a2ca2680be80df20b4046812d025204bc1ae859d008610441c280bf044608ec7c2803100de3ebc0bd8f2b00524064024805f00d63c547af87b50f664afc98f9319107621fc2c7905520be550c5f2406f8062013c03587b5257e4c642c7848d20b50006069808d025204bc090866b000200ac0198031005e227c79780bf085a2672000c66b0242034c0468001078210743d683c1011a227c1af882d1e5654ec02180411e163cbc7bd804b00d61ed483a92bf00de401220ec0d3024200041af841d1e56010c4d3441d81a604843358001078220b4046841d085a4fba20ecfa30ffe013c20e806a885b1674a05441daa4e10721e0c08d105a003c024806300c210b41e0806b1f46516c78540018cd60484069882d011a0c0409482f7025e00043fa800f0092018412f842d081a071c05f8223047601ac4e988f7083910b62168faa8feb0004335812101a602343fa87ad8f5a3eac027886e8f5b0c0417b81c70f5a097a437c5ad10dd10b62168f1090df20b4046830105ee071ca8f825e8feb000433580d3105a1ffca9387f5009601ac20ec7b30ca6107466840018242018c33580011e6a19844378f40800320b4090835f1e56034c02080630cd6023400087b525164afc5f693b1195a17f44378159208221ec2cd932880df21ec2cd822300dd32b6031835f1e56010418082f70ffe09941048cb68fff030c3fac66109ea13ac27184f1258a1eb481e45a981da04ac9a8412181a616a4090802b006600c4017866b011a04a4097889f017e08ec79241218cd61ffc416808d0fea014403587b5251604845f6c3e91082227a090c82d00a201ac3da92bf251602340438129025e02fc111823b10f604840ac951d1ef51fd6416808d025204bc80a840d0faa03bc05f8f0d044608ec0258f7d00d61fd443d49fb809627ec0768f0c8fff02342fe882d001e32b43ff83e9014e2fb494588410cd6227a656c0410086003c043882d09ea13ac27184f1044602945f6928b257e21ec7bf81211ef52fb696f89fb825e04ac028804f00963e9c786825d01c11ffe0208043010e20b43ff87b500011ffe416808d257e1ffc7978f7b0b0e063431782930b3640123ffd28b011a048479993b1204e166c31741218b0a0d54416812100a216ac035933b0f664c7c1ca89fb0e761cf473c81710f2d1fe643d9321072516a606987ff0b52021c416808d024204a409780510b564cec03587b50f664a2c95f931f072a198473f8bed13f640043fc841110f6310e11180be93f714642c2866b13f64c8a5f6ce7f0a32021c0908043008240047c68585288e19ac4fdc3d928ad267611d8158913f10342088ff48fff02340158033006219843fc455389ea04a427584e309e204bc7bf85531fe11fe6094812f2002154c7c647c3825204bc78585531e011eb607792708aa71044249c23b017d114e027800f0056547a216d45b00d5034e0c480d300be10b4668882d0312034c02f842d011a227c22984930aa600b45f6455383120124416806b0f66194c20e824f031201242d68f6511463f7a249c18900923b9c7d79055005a4c22229c189001e154c22989fb2031114e1d88452885b227c0c4800f011a10b43d685530926114c80c47ad81a602342fe818900be227c024882d0f861eb47708fa71eb600b403587b30ca610749c5824b07da40aa3d6c82d0312012444f80d300be02342fe842d0f86003c2d587ad1daa3b6c4518edc8f5b16ac061882d025600b4035933b0f6a1ecc329931f0f5a3d4420e824b02651eb62d583950a320d5c21c808d0bfa18dc416812110fe12543fc841d2616092c08983ed1d0a1eb4a8e90088ff318dc04695431f7e4f547e247c3a0323b9c7d78f5f005a16dc444806b20be1ecc3fc83ec885b02342fe818901a6017c44f882d085a1f0c3ff90191f5e3d7c44483ed20bd1ffe44f80d3085a20b43ff882d113e034c21687c3011a17f40c4805f07da26747d38f5b271640aa4cec18901a6017c416866b1f563d7444490448f87062402f804904961f0c80c8fa70ffe10723e1c18900921f0c7738faf005a16dca1947c3831201243358ee51f5600b49bb841c885b353c81a83b12029) (ReplayFast.packedGroup 6 0x11e42a793dd03623f122d8cf571f4640047e485b11145124e01993230a9e16340d88fba885b16f415742dd85ba198c7fa8d7900664dda16ec129025e3e34800803113a601ac11187b5017e4a2ca2441af835e20b403781330312124c16e8049003a007c04680010b263b84016806b0f66194c3e1805f1f4e0e8c81185fd0b7210b23e1c30105ee3c3407a81cd204632f413293e4835f20b403781330312124c16e8049003e0234000859306020bdc7958061285e097c07a89ef00d61ed43e18edb1daa3b340d78edc8f870bf417b82c502561f0c7d18f511e060d541f98075122e2bdca2f8b6c8f8720ec3e18f570ffe3bfa41dcfc91e0e1ffe1f98dd88f870bdc17e82b1035e0b1478583f316d9124e024801f202a3b947958061005a3eac1e2cf5d1e2206bc7ea42dda63a062400e801f00de0234000859306020bdc1e284930b7a3cac030825f01ea2d0ca9385fd0c9e15f443d82dc892706240998001011a18441c943c5a63a0624024813300de0004416808d078a3b84016806b0f66194c1c985b9039a017c7d38f5b205e4f5496c902a8727198c8114133826600b40178ed1011a00040378133072200c401980030b2620b41c981591ef60d74208935501da1f0c97d8421108a3dcc7c6817b0b7e17f4216c64d0c56222c2be4393811a00040378133006620b4094812f04761b1405f80b70822227c7d192fb01da3c2a1c8c031006604a409783cf13de3dec2068492826701440378001105a0234094812f02660e441c983cf081a1f5407780bf044608ec03587b3263e32e44e98f0b107640021c9c391026601441c3806f000220b4046842d0d8a1ffc03587b3263e32e41c988cb197a20ec81e439380a220b403587b525160234094812f26760e4c2d78223017e0fa4208944720011ffe095805f11ed1b160fe8804885b0c0417b812b04c23ca43ff83872676232c65e886f1f550e46099808d0002164c41685fd0b720e44315862d07d210342088223047602b4216808d082210342dc85fd00a220b4328824b0d8a09744ce89d303723fd4785842116291b160468411105a014403589d30f663e8c329880e885b01440ac8f7b00d61ed43d9928b0ca64c8c2a7933b08421944780824b04ba203c7b94391800216e404685fd026601440378593105a0c0409482f7025e224c44a806b0f6a4a2c328894904be4d0c45980bf1de60fa42068391288e4c8c78081590a9e10b21c8c35d00a220b403587b3263e02342c985fd0b7222541c38ff50d8a4cec1c88a7f135e16cc24885e7201220dc80748b3811a01bc09988b3044608ec31480f306ba00044ce8f0102b210845468f990896152c550499d80a220b403587b5257e0e1c046931913a6153c7fa86c526752526046806f01da22ce094812f017218a405b4895803e4d22449c5b90bfa15dc2bc8894911717f417784e3112504ce0c4808d000201bc09981cd00be16e42fe8051105a01ac3d9931f0ca61944326824b101e3d4443f8fbf0ece3f120e6c5b90bfa0c0417b9317031200742c985b9003e17f42be82fd09e207349ef888b0d061a8434e9461268a18b2445c01d0b2616e400f85fd11651f4603a946a839b16e42fe87d1031104ce0998051105a01ac3dc88230f664c7c329806f011a00042c9830105ee222c132899d0b7e25242a785af1dde517465c81fd28c2073414494591fbd252627a84eb09c613c499d8949258a10841e9903c9293107c21783d31e21222e028806b0f66194c0c4805f1292222c20f83a307a63eaa445c05100d61ecc0c4805f134d1ffe2d785b71f6d04ce028882d00d61ecc32981890002023430881331116017c6bc87ff134f194c7db8f650b6e06cc7ef488b870e062409580f5133a222c4658b908267023400081890c220144416806b0f66194c03783cf026626742df805100d61ecc98f925519721ed495f8387233a510c0e98f1c933b0e1c9939527101d04ce0c4830105ee04ac02f813292931edc99d85af1f6d21ee27582f705fa13c4372877328a61a0a099c26102651a6e2a48454879f0f3ca1b441d847607fa1cfc3e9188501be00781890082010c0158001105a0234037869b083a0e7c43d894900a2269c4ce89c900da25343d9931f1971272680094251e1526760158f41133a3bf24d3cfdf1e0e26762d78b06929b4cfc1e049499fe23ccc7be811b1f9d23de076935087271ed43d992bf263e0e4c2a785af26323e3243dc00f0b5206223ffc41f25590e7e2df800f0312010c1d284d9139210341cf8631014a489a20ec0010d3616fc0078189002e02342c985fd083a4d0a34dc7ff00de003c0c48015002e02340008593105a23dc007818900863e8c7d383ab00563edc34d85af160e3c0a3ffc1ad00de003c0c48015002e02340008593105a1ffc32a887b11ef17f42dc857d083b10742fe8015002e225617784e30c9a224e4a6894890f706b4015800f0d3621bc7868f1111623c62437c04f035a01ac3d98653263e0e8c6bc9361204519560078189008210341e986548fff003c0c4804100860e9426c840d0cab07fc94044d989b20eac1da901489b33fc41d78ff488a70e8c0d885b52101107631580b30c59046e2c8811a87831644a0e40d3801e1ff2037c001001e283a000c82d011a0c0409482f701a600041d28f8100de0ec41dc83b71cea227c7f883c1001e))) (q (ReplayFast.packedGroup 6 0x101c31540018006000401b83c70796025a01bc001006e0234094812f00963acc0338e97008208ec05f8379081a4ce2033c00100ce00dc0768001011a000c033804b1d6606bc7568e93006e0d7c18082f705fa3a2c06983791d76099421182510ffa42b40318ec3059e04cc74d40d39d26014c0468f811d4a00fc2c8835f105a088c05293191e561fcc74d865327520e8c2da8ebb1d86184416140678242000401b808d1f02000c0338eb3039a39d2033c03706be164c2de80d31e56019c2634121800200dc001808d00963acc09080d31d1600dc0e68ead06be0c0409682f7025e3cac74d825f049a27d401486111d76108c6d8404b8002023401b81cd2a91000e000808d009600dc0e680012a92000a037cbff202a0ea47fa4003800600047594067825204bc11d80b680970e940018001105a023401b8ea91d66019c1ea8ead0096010c2088e9b26aa4bec03740678b56000401b83a5079a3a940338001035f03cc01b40678b0a0234206882d02521f5405e802b0082088c7478e9700ce50343fd92bf08fe4b0444c8ebf0bb6166c3868ec70ea206ba037c0ed1d15012e7598ea90b5605ec1d2882d011a04b4094812f07aa3ab41ae8043082200a405f804900be088c11d8e8b1d1e3a5c210803b0ff1000e000804b07a20f4c046882d00de000c2fe85b92a4a16e404685fd00020f447528037074a20b4094812f038e06c411d804101da02da0e3c0370b261cbc2f581ff04765512037c00100960f4475283d31d5a3aa401b83a5011a20b43628d7700de06c498986771d8e20dc25687ce83633a7c74b803f1d7e510c3fd92c127623a3a037c35700023b0c2d9800107a23a9404680370d8a3a5c01f85910b7e05ec1d28593105a3a7c6bb806f1d8e1d440d7883f0f4e0f0474741af807e1644a23837107d211e49cc406f9d3e3b0c74b817105de0bf4278829f1d7e1a0c3888671051e510c50f87f31aa615f2025c08d0b26000402585bf1cf5012e04685930362012c0078049000220b40468129025e00dc75d8e9b1f020e8c75280031002103495f80bf044608ec74b8067807e164498c404b905a000404681891f02012c32a8002809702340c48f810b26000441684091aea441c315840d00073aa47568ebb1d4a3a6c1d388b080030234037804b000600040d785bf074a164c41682ef05ee49542f685e9220e1cc41a881c70092017c0dc82db210a4d1495380f5079e219477c806685b70e947c084d9039b103434d41c7874a0624204862b1f02103426c41af811a000402583a50b2606bc0d8c5b90c220de42f6841d031106be046806f0096000c0d783a5105a06c426c8f81031201240e68807059a071c016802f1da107361d18d79075e3e9a0e3cdb5075e27347ad41b18096000c046800100de0f3c0d7882d072206c41d58d708363491c7d141afa0460eac1d790012a3a40f2001c04b074a01bc000808d06020bdc1af85bd1e56000c0c4804900c2097c21681af01ea0e6ca9384eb168e06c447d88ff105a0bdc17e84a70eee0b3c5a98b3f08a6200440187cb038e13d427584e309e23bbc9628f65005a1f420e3c63f168d06c67d58f0308463eda0d7c35f00de3cac04680010b7a012c1d285930bd206bc3988fc4835f20b4000804b06be01bc79580030312018404682f70602097c21683910b2616f41d285e92a4e06240248729264a114a001c04b074a000400180490ff9000e001812180c216a2001c08d06be01bc795800106020bdc12f842d06be01bc795804b074a02347c08001024220b4046800300660e447d18ff51e163a24800412186be01bc795952705ee0c0412f804b074a02347c082fd024249f44eb90ad059e0f141da8f0b1eae402421181338576364a090c08d00de0482025c06f011a00044168301025a0bdc09781af0722012c1af8f2b079250c412f81c72a4e27d4014804902420bdc180825f2a4e27cc4fb82fd00d61ed43d986530f8e04cc1d18edb1e063d443e882c51b2104ce27a84eb09c613c47778fb7258a51b47b2404b811a000403781af07220f3c0998593105a3fc40258189003e0074024806b0f6a1ecc9458653039a017c7d383a3204617f42dc864d0afa1944445824b0c561fd40d841cd89d604cc27184f509e20234000806f035e0f3c7f8804b1dc20e444168189009201ac3da92bf1fc63dfc3dc88230f66194c2c981cd20460e8c7d385bf03fa518446185eb05120aa438682db1f9d012e416808d025204bc20687d501de02fc786823b00960e7c7be41af82660b7480a839305ba04cc0468001035e0db43628f7d0b7e05ec0378593105a17f42498ff106ba10442be88930c55124e1cf804913f50db609982dd035e01bc046882d025204bc7d3804f0926060411d8553017e00cc7e783e900d61ed43d9928b0ca60db4991807108f21634a9b449385ba04cc7d3804f035e01bc0468001105a3df4018806b0f66194c1d190230bfa16e41cf8ff1082227f4a92439f806201ac3da928b025204bc4e9839f288d0b760d784930b520d7c0378f2b05ba013c0258f0285bb0bdc1af806f1e560c0412f812f025a124c0148179081206bc000808d1f0616f4416865105b9124e0d78001011a3e0c1af806f1e5620b4180812905ee04bc024806104be10b4a9382dd047602fc1f485b1006601ac3da87b32516194c1b693230926) (q (ReplayFast.packedGroup 6 0x140420d900989da123a800c1e521853bbe7778ffd8b3216541514ff98c6e030c1314ff58b3618b27f8c5c90e0d3eee3b38fba9fcf05f40bd82609fc748d43b04fdf8a4e1dda7eec3211f1214127ecd4c7066e148ca0c4fd584ca098402f93509f9f0a747bf81a69f93167c3164fc58c6e1d7a7dfc74527553eee12d82c69f6f1c3c15e4f198ad218b215bc8d51e321ce41978125247223546d982b70186209c10582649f670bec1324faf84f616a215bc3310a4617d415b814493ef1d0c4fb4fab80820a8a7d3c26504be17140e848d786461ab446b4fa38a1604a4a568f510bfa03027cfc6ad0ef21f2a7ccc509064253ea2f9c6770be61af274dc3211d353e4e36487169f1f0a847bf930d0d793e361a189a895272a4c54a80289f133dfca27829c9f0b48ec90f4e8591aa3a127c1c34529713dfe14e85a30541231613d88c49efb18543a543e387c60c1a7bdc59f24dd3dde37682c89ee714042094f6f8dfa50f27b5c6d908c6046424f4f698b921c0a7b2c27b10c93c1e3f28f069ec706441514f5f8a56492a77ec5b91df93d7636c8f5b88c6131e28e84c690bf147c42f4f5785f60a641204f518e7e0f3c060852b0b823a7a7a7c31f047604f27a0ce8f04813cf60c88e8f03220c7c1e0829c9e730e14a338043047d3cd62b685730c993cce2e2864e9e5f1df41a84f2b863e1adc31287549e5312e471e4f2583ea07e40ef91949e3b077485c4f198c6e531a3cec315026d085610a879c9e2f18fc7154f15863e2c1a743c3370a463a1ca634f11a46e38aa759d0f903da42d2429c853278e3aca786c3a921c13b6e19b8eda9ce70c547394f0b84f60b1273ac3151ce93c1e469874a9e0723542a94f019d4607dc75a4eff919217ac77ec5bb0eed3be60ab80e69de73fbc83381fb1d953bbe2f588c90b761dc2775c5bb0e053b9e18a81370fca529a772c47709ed3b8628e83370aa604647434edf866a5212733c6431ccd3b768cc90c303de457a6dac3151b693b6e10b825f24d6030c31b8db3246a531a761c3491d853b5e37683ce8a0b141409e43f587ea1d3a768c27b1b1a45643a18ed0999314ac1a58cc89dab1bf43bb4ed184f645641a0874511253b363e882a2848f0c7c123829c9d8f06441214ec38c9619245f24ebf8ef21bb49b387569d771ac4756c19905453aa61a0812b07920c1c12c836c9d4b0c8ca3f4e9fa4964bca74dc19705393a5e1a4864b04c23a4e2e489ae9d1f1d441514e8b836e0f22744c51f25a10ffe1b383fe9d0f48d40a24e85a17617d273fc4dd09da106a73ec27d08dd39ee0bf8bfe9cf3531c95a8db29ceb1d3c93088229ce748ec3ee88230e9e37660438607282536d691d87dd063e16cc411874f05f64fe26c8c74504360c1a6c6c31f033a1ac414f4d798d0a0a8a583c0b5160d35de096827d248535c618a8d71026d32de06f8cb69aeb066c1514d73a342453c15891be9ae349849224d5383364d5a09dc13b016a539a6a7c6bd0541350617d826099a31a1438c4ccb8bfa0902664c8a100be0db265ec55f276d32e617d82ed060227f265bc0dd005132d617d82ed054132b606f81b904d1276e13f8682907b20f43fe49d993b2276c2be4c8184fe1a849764c6f88360f3420c4c4384760a8a5ffc27d00512fb6358873297cb0c7c921925904fe15f2583c5090279267637d899c943f09844fd826487c70f8c1f28220941f0d243a086fb0dea27f692c93e7060d27ee02f81d093ef09fc18349f58ac6157c38349f3848e0a924f7c043070919f633e857c93af103422d49c9879e0fb406049af8a560d2c3bb49a78c9615f24cec6f50af92526272877691ff086c30248fb8a3a051a465c6490c0923161a1830691870464459c51d0289228e30a874e913f066410448938afa1bbc0e282c6848f0bec12346ef8dce1bbc2be489184f64fea445c191041121fe10b824090f707aca2e486f8e724baa04bc72d012d0b9618582e48b1f0eb493944f58b4213d22abc3352935012e2c7804a80df01bc2ab45f980a217e2432c34529b5214621e83fc908b00bc4e6483b8a46509a3dfc31f28f91cf601d912280ab01549d445fb8e7a17ea39dc35b0f7d11a61ad84688ceb1cec33a41278e7a214203dc12700f508560ba8214906f0c44a8a45f58a4617d22a9c3310aa50f1619183c490470c5409c480f807e511a3ffc05d101d1ff601e93b08ff31664a3047f586be42b23eac05b10fd1f4602294008f9f0c74a6047cb8a1653a23e3c06311891f0e02293008f730cfc967913d0ee51eb6a5092e924651b161a4864b037649aa34dc44b0a6d19568c38f81047d184612894c68beb0cdc3b045b3a47651ec92245b186461ae415045a9836e4d722a9c51b2389153e29283450ee513d61be850929f913662888534898f4bd40a2449385ea0ba4120445380ea00d42fa442d8a2e1ce429b92eb110218dc91c935b0186051a20ec3311901103e29a8409a5d21d82203c34121490f3e295834b0ee50f261a182c4878b1ab43aa43c185f60bac0c88240873f0984132807d28a10e4e18f9229053d0e46314875886f31ba4448436d86964e1a16ec403081e13da16dc59b2a7d073639d873d0f2d071e0188587115106c62e481d0835f16ec39485ee826704b409787ac824317f4069c5c30c99025e3a880678a8e1e2a025c293031900de35587568007) (ReplayFast.packedGroup 6 0x177c983405d80ba2302142c12d050953f644184d8a9f71454a34d4690a6953a61899252a9cf0c4409c54db8a2a145c62854d584f60a8417482c8a8bf0c44a2f54c59ad6541c6a85191906e354278ecf1d2322077c8624f1d83ea3c72654c5150a2e144465454c38786133aa60c48d054152e628a8517160952be9308876a94f1f744118087063e091417d85b2994716cc41182fb1945103e28b8337081d526e43b8b28967f2cfc576548f8032003c05b52a9a55214da4f7c5cb0af9104620889eea91343141d490c6a8ff07e4a3ec1f528f346b41d591b4a84b50941bf546d862204daa35c3230eb55116a2288de8813102429b5469a9122202a33c021002602eaa31c27f25fd516e0bc945a9aa70c7c1208d5304895186285875a943f0bec13d8a1ea8bf0c546b4545d86421412353c27f0d4d231609588c49e033c040fa81f91fb5516e0be8240a8b3181c000544188e65102a2bc7d9023951568c3837d0b420a8aa28c5950b320a7aa27c6d30dba38faa12c04528493d5e18f8f56a17f0c8ca84875aa16f14542074f8f9dca3e3a792cf25217e07840fb90b6a17f3c9485f81dd2195513628384129dcb09f417f827f1dc9512ea258aea932f05e44cb544b959620dc57b41438a2e1ec40a15449832e011aa23c27b068a0b12a20c27d01f550ee28b94f702852cfe59f88c316951a9e35392fe8913122c24454398fba04e2a1bce211ace20dc61554358fba20daa18c59b0d7916762ce837c93df16744f746f5868a1bd4986542f823250b2954d2a9028950b628b94f7028950a64ce8776a84f2bdc04a8acaa7b71d0413d93daa84b0c7c02189f2872706742ca8392a83b167c151541980be3c2aa06cda72817230c6c7540591862da25ffd25917fe0c1aa01c56b0abe1af29bfd37f0545500629b93fda552051a9fdc1e10ffd4fe628b94e0a7ef311c64a82d518fd4fbe15086771a9f3dfc6a753e790b214e29f2c51109354f8e18994aea7bf15dc2b687069cf3235491c8217068239e296cc5df25b14f0684893c111854f762bb85650d851aae28186aaa7ab1f44a5d86c1082d4f4e28192fd0ead4f3689b91c6a66b0c543ee923b10461d3c0439334852f1a4c14b53cb8aae497445153c7a4ba1d3a9dfc1c30595497e2c9859b0e6539ae19f83509bb7376c7358de09bb71a3c6ed494d80662532834d06919fd0046008925ea777004400780e28cfb492c33e84f6a76f0b5c72253b3850e0c1a9d8c6250d521d529d7c527299d4eae0cb81fea75319fc14342bf865e0afa5edc123024a2f6a9d1c36723bd4e761468158a7331acc1504b07864a2c1a93ec30d24f9445e1a091169bb71a346ed5387863a0ce495a5377863a00da995c5c726554dd623183670901381619783371c094d9e106830b0f3d1d2e187874aa6c3167c1044391864e0e429a7c4c50f254ca60c99328a69b0c9c34e8756a13f0c9c1834419a13e04da1bac50108360dd420c5349847e17f49a2c59f0c550a5e186829721214d06011801d01c1020e04183e69ea30d2c3a0812b24b23d4494640e58042006c072437586ea117299fc77d26730cfc99bc31906a13d4630f8f509cd71a4c73553358c0e090a8a9c32d22a54ca6059823ea64f0cfc3c08350a6431a042398286a62f0c9c314905523094c4e82a875497e7312c5f9910786760c6488353119ba239141698deea61b0a0c163530984ee0a52980c1b725f70d0493542858e860a1418352f5832607fa978c56f0aea1932975c021002602e296fd23911aa39e296cc1bf040d4b4618788a2a59b424493094a49ccf064c1044dbd82f205ec10040378a0600da6dbcdb71cce36f295ac78506a10a5e0838296a55f064c05982429b6f190431f8db6a55b0a04164527d8da649f2134d23911aa36cca6380c304d14a2693b837885cf53141735281874a117293bc50724ed09a631b8268a4fb0cc41698277024a148c2fa883b297e236c061820b103a523c12f52778c461aa43a94ed5868a3b52939c5070eb21d5c30e862327ed49be34486910ab949b62de857c8d571aac3a94ed78ef23b5a92fc00f01c9491e1a192f69f7706dc203826305f63eea920c341036e49043f788df0bea531c364863729a949066d980c3238b47142034d41a9ba16a43b38d40a45b0bac2d4522784c2471617d85a88fd70c543f5519d850216a28cac0c3080d460e07e81030f4941f62cd907ca2bf070c12f515ba4c606a289ec281060d449e2cc81a8a2470a042375117a472235474282fb1cf1441e10b908511b21fa473c50bba4a24974a4250b98b2a17ac2b586bea15b166412150a58cb61d3a357c607082d1a7e357869f134d427e1499244a1230c340838136a113041c9365085862a1f7491d90849cf30cdc73c48c3865e230a842c82324be1d3a840d22d234941e634791c6a0ef0cc4a4350758fba04da839c04528091fae3ee923b026e0a4492242bf8232147415f87eb028941c62ca86bea0db021c20b50699bde0b446e8505b86760d4214bd277052d3c1e18a8f071045415612282410082506a822d15b208a41460f681eb219541160f4915aa0831ab4815503d80820a72813c6b9204e406281cc63f0a3e1b4446a875e934f19244d350358b8a1932815c3230541409e40282a2a047009400b80b6a03f148c19b8144a0330c8c35c85030eb536ce19b8db2a02b)))) (q (q (ReplayFast.packedGroup 6 0x5ce0b986710576157440481b480b316d402c8eb48b6b05e42cc8fb4873b093c6614059874a3f6c001874305f21cfc3a082ff1ec201647d882c503c60ac4679806b20c616d41ce87d50e1a1c44368905d19d6168c25886bc8fab078c39f800319e233bc40f84c5051233a4a0d869520b901ae3a187410b8e212202cc87d12ea1f1a001c05900d60e949c8806b000601640fe8eab203a0ee41db90170faa3fca035c05903fa000c035901d1b2e54ea78fc04d10f101ae0bc805913de167c2e587450e8240b40ea805903fa3c7c7f085cb06be00cc7b0804d00d61ed4945954d1e7540b633386610c9a41aa7f0cfe1000601640fe81791fe63fec4f7859f0cce3ffa7f0c00300b207f43a2874302f20d742d2934313de4094330901c9eb341747fd90631e7620f6338883c93df1d143a1835f13dd000e0018f1f80b207f475a87450e82198481a8ebc9b3b19ac75a47d585e20bfc1e68d9d26a5000e1c3805903fa0bc417f80030faa0e941d7953926a640dc6cec48d054254723eac05903fa000c02887450e8636741ae85a5268641643ea884b0f7a45a40168ee928e240b23eac00300b207f46ce95470b92418c3ea8f609b3b01640fe800300a23fec01991690f66367498f8f610faa55248314d9d9f82419a6cbc7450e8240d2001c05903aa1d143a185ab0762365c1ae85a52a8e4d0c2e48d9d1e3e4ee400187131eb2422a001c7450e7e4e7c3358661207e000c8354f1f9b3a0ec444d82cd1e3d367602c8d970e8a1d0c2d2835d268619847f04d979b2e07546ce93a50b0a00cc454870d1f82423a9d2c585006601440ea87430e7e168c43c88a90f6a1c3494586bd08f255626cecd97200e168c02c87430e82199c7ff866120063cd4a9f4d97876216ac0ea8d971f9a4ee49d2889a9b2f07541d880511b2e36729b1c7430e82557a6cec5830b564d8c9dc870d1b39557e2e48700aabb1d1439f866b0cce3ac40018eb8aab7171c2538700aab316141db82acaaab195caa2551d8f860116022830305e25472814c5810b0641bc8218ccd2051195e3a2830305f21d042e1946f04be195aa8ed4712a3a0912936d5470b8641649368ee904761974829526daa8e170c82c830305e2021c1228ccd205b198c81b4fd38e623b2a7dac7450e860d7c9364f598b4a1d0c39f848d0d7a1cb484a4f538b7a081a701c73f0e1a1c3c7f2848d280536767e08fee9b331d0479a4d9791360b3443c4a8ba9824d4a1cec00f1e760e748c04a3f9f5a3e947d48ccd1f6922263a2874101a521e61db88789093129c385439787620edc7f9405985fe0be416281d509d213bc10395571112169c2ef85b90b7a12a402c8fc12129016602c82f905fe0b1451f839706060be413087411f5240941598d96872f0c0c17c82610e820e5c7a98fb9056a126454586411c050e5e3a080710566201c42483971ece365e1278a8b9b32365c3688d9c872f0acc3a08499072e380c8c0863f1e8528fe18182f904c20bfc1628fa11eaa3f4c7f082bb0932555251cd033146b404c1d58eca911305e417f82f9058a081c2cc95570e8a1d0c27484ef2a8e15f41af84a911121cbc39885e7151628fc8169033146a0eac7ac8fcd200e12643704a359d463a5415984991469222627484ef06be12a417f82f9058a22245458a3f147240b6762902d0756402a51cc74114720acc15d8f54947f3a747d483ab1f4922261af82ff05f20b140ea83a511123f047e384e909de0d7c2548741212a0acc51cca3f146a1b4451c4fc18e7e3db63a0854b0f1522267d08f551fa622247f44a8b89d213bc1af84a905fe0be41628741145a2a0c54586dd1fd23f041588f6caaaf1d0c3a085bb0e521c0aaaac24f1b2d554e7f7871321295546330903eaa9b1d143a181792a8e15f47fd85a30ffa4172aa4c72720cd551e3a2874302f20d742d2857caa87092c32b553d8e8a1d04a9e866101a63f82a9ec35f0e8a13cc3a1830509d213840bc953d265615f42d385c32a8655163309002aa87161433085db0e26420aaa0c66120d554f62cf85a32a7a16b43338fb4aa7b199c9dc906eaa7719848125539a03a3fec1d58eb4aa6f16142c19006a63308b498c55318896185475b552f8c32185c5d1552d8b0a0ea49b142038b721714101439780b612641cb483d852220f29cbc501272e123aa94c64110dd549e18986171d6d3b0e3a08ec2a803145ca0054298a2e3ada76ec3192109273e1a09428900708b40f589ce80ab01541f087c51005076676e81e303b242d28cbc0ab082d45a60ea806ca2bb013c0ef806a9a3b11342248d1c831f00fc0c750cd8a02106a860d15d216243340ec90c0a2bb45a40f781e322b945a68b481db232d102628a8408aa4b11345c7551f815a090aa8dc31d0ea927ce18f819113e55466298928324891abe44187dd2476208c6a380870d5d545e2ea82d50e395456356946aa513229c44346ab8ef21aac1e7861d251154461368ad0a6ef1e149bb54bf86921dc29ead3d503060562a42c5bd0735181630e8604a763188c35a875a9fcf0cdca4248e18e72083447085569f470c3409b4f6b866a42da656c3291f45147628e8f6a83e70d1c65641c783e6071a744c32727611c2638f87089197087c465404b866a3a2201dc03b00950c0618080010c0e0bbc122442d866e10b21cfcfe7073d4c1e19894be9183) (q (ReplayFast.packedGroup 6 0x1574255858f0cd6025c156858d08fe0b340f29052812f000c1f98d1908fe025c82e458f8e861cfc2d186bd0e1a1cb439790670b1e41ec00188051df512ae02a855d008a000c27084ef091e19ac25585db0bee341c2608d1e8bef000c02284ab0bb617e421e85f68bf317e468884bd1a1d17e626084bb1a6517de69484c11a1112ae25684ab1a0e343c21e8d088bb7011400187410bb617dc2fc8d0d097634bc21e8d268bf31d043688d15097634dc21e8d2a8bef348c3688d1a8bb7168c3a2873f0c561d0482993a100e516163359052855b000c83788051de90796022800303ca201475c8051006651dc15645819a4226b468c857d0d1a177468f43e18e7e342c689868d1a221cc482743978cce40da1cacd2d0c2a3462166c7450e7e4d120f2c5990e8a1cfc3158eec812f3f9400189ad0e8a1d0c17c82ff02f216642be85bf0b760b1c7de908b0566339a036c06d00aa3cdc166855d008a000c27084ef091e168c0f280971e750b3600183f107e63cfc4028ed283cb1cbc3a08d071a3e348c2568d1b27421b447a440978e8a1cfc332862b1e7d01b602a855d1e6e01b43a1873f012e1af43968f4c812f015479b8387008a000c3a2874305e21cfc17f81791e8e0a842fb81a9002e01042be8e9107aa3b4c33785b91e8501b600182f109c21cfc17f84ef0b3e168c7bf8f3f1e8e123c1f88d191a421a5466d406783f23ae202ac06d00ce0f84022809700aa3b2c7f785830b564ee444c889711364a2c98f81e480ab025c02a8ef283cb404c16687351e3e39dc2ed409780ce01b42c183e1008a1cd42a381e50e1a1c9c741900b012e3b14a968899112e226c945931f059a176a0f2c73f0e821e2a04bcfe903f63b12036c3e100aa418caa483e100aa418c7fd874305f21d0417f80970abe1c0438184911ec20b1475a805b008a00cc780806d0f664c7c1ca85af1b2e416204bc3e100aa418c0338fdb1ff61a1400187450e860bc427082ff09de05e4150848f1e7606a4148847f002e33742be8eb50b92078c7d8406780ce01541cb905c80cf1d0403385850b02025a033c3e1008a1cd40338899112e226c945931f059a07947f28e81200e07dc76085db8b5600cc1568f1f1fd617e499184630a320f6443841e587c201140f285db1e623a9c02887ba8bb7168c02287430e7e176c35e847906e2556401e8e908bb71cb4391909480cf16ac02287430e7e19642d181e50bb61c3403386bd08f2404c7a6803d06e220fc3de8ecb00a221e20f2c5a30b560f8402287430e7e07947f48fcd1e5a1c8c01e86bd08f20dc441a931f0cbe4d8c7aa849100b60e5232fcfa103ce3a8a0f2c1fb03ca3a742d187430e7e3b1439186bd09624d8a32cc0451fca07dc2ed870d00ce423a2fbcd131a161a5466c43e18bee197c1f0865900aa10e402280030a8e1d0439f8f011a2a344c687851510de0b7c3338eb68cbf0f84266806687c3196402a9067210e404c1f0866720f50f862c2804500061d1439f8741100a167c3158fc91df60fa41118039264620d441c86530f8a0f84791916f01d23f1c12593fa8cb319842fbc6c900aa0114833806706de1c347ac8fda872f419c1b7c72d00cf1cfc3a0806680ab0f4c02a42cf83c60dba02ac055059e000c2cc938d008a0c0c17c925504c22d0c3a0864117310b3e02a80030b324e341678045000649547dc81df1621015607880f3000616649c682f90606099402280551de23b3c128842f1b6101560018599271a0be41818265059e011427982f109d213842778055048a504400789bb072e4b14801929920d5015601680030b324e3417c830304ca01143a284f309d2138439f84ef0cae17b47e4925507d2169c11183971f724b140ef8054872f552c78281df049e331a167c0031fa60f4c2f84045874a0b3c1cb9187008a17dc1ce8a348caf1d1439f862a8bef17dc1d783ab1fed17de75883a71d4d01161d28397230e01141678eab1fe60ed480b85ada0660e762a3839c872f0b3c02283a5072e4d4c2ae854914720e7639f87410739157600184f309c210544028412873b1cc43c54397859e0e9400185f1059e000c27084ef072e41cc9bc439785e20bfc9cc42cf859e01141d2800305e20bfca9c8a8b20e50b3e02283a5000605cc839935302e60bc417f94c082e70e5c75583a91d4d01669998eb10762405a022c17300b216d40228ffb04ab16d4001926d0fa1011602c83a50772095402281f9059d01161ce9547008a1c4c701404589d20d7c0bc84e10e8a13cc18285a52656000c3e88045208d0e7638687430e820e74aad900a873b1c4c7e642cf86be0e1c001874509e60c1427484e102f20b3c2d290732a8e4d4c4f7932b0512170c23c839d0cc2420c246907f0ce21a64456865308574e2c7b3439d947e19647dc42cf859e3e9403191652a890b3e0d6955484ab01641c383a50e82160412a8ff7012f54dc7ff8097202509569a9848d205105ce02c8ea72a8e170c75e83a50b6a3ad432f8eb100061f442d2830305e23334215824480b301641db817902e627bc74e87430e8a0d7c2be85c309d21384279830526563b1400182f905fe3a5416782bb036b3af474e830305f209840f0839c82e701641db83a50b46167c2af858506aa0be417f9305282a01240318e951d3a3ae47608e8d0b5a195c75e85f704aa05cc76282c500d5) (ReplayFast.packedGroup 6 0x40142a585da896b12d42d28883096e16b225ac5b5110622f42fb85ad096a172a2dac43906ba1f7491d88231a8e021c30384170bf20c5490f84cd152d16261f78589087217742da84ab0bee220c91d8d4706ba1f7441180870caf181c20b85f989862a3a2fbc5350b5a144c2568a9c8b6b10e425d85b5151d12ae5578a950a0212aa2eec58907de14fc44188bd099a172e26484790e8e15942bb86bd0b962b0429a85131545172e2648439062a0d7490f88d10f5e208c04385cb09564c7427084b70bb71a34966843906be007c00b835d0b5a287455b83d50b9e1c5c36486d10db20a8c5628a3728120d1496945ad8b5a14d22e5c027003e005c0128a9309b212dc54845b589f612aa2d6c5130a222a7a2d2c3150fba48ec1fa88228b1f11142258a8c8b130fcc1f88e748b0349846a3453f8fba48ec3ce847f24890fbe48a816907dd14f63a0852524950fbe2c0853d14fa14fc0918737150a14d444187dd2476208c41b92451a8e0fbc4e586071016118c54084c5150e1a3ca538a108b0314f453e853f02461cdc54184b3150a14d444187dd24761e7441192451a8e0fbc405847d09622a0229fc581150612cc29f45818a3229fa29ec53d0b02152429f4581895613ec29fca850a2629fa29ec53f087214f42a48a850a6a54642c088830a021f74540847f0f3916061ae83630a6a546444186850fba1e7423f848f150114f629e853f86ba12ac27d8a850d5e14d229ec53d150a10ae2a3853f085514f621c835d0a72546444088830d0a48e43ee923b1046351c0438607202a2a04966868d14222a1c25c8a830a7a26244618a2d04f60a8418f8231139515760b3845c8a7b055448a44ab86c20d74a8584150c0e021c73a442b86ba403c809853d24950dce23f83728843162c401441f8bfa180413243d18abe15a431743cd809a00c49d6439782f615f444a8017280d0dc623f87fd05224a52166c04d2a550ab635c949684ab0c4c30b874e83cb1c543f641b5a30e02b43e8406783d246e202ac52508b9011644192328007000c02a907305e20bfc02283cd1515011602281b500ce410a0dac04500aa16943a1873f091a0792033c055000641cc17882ff28f5017676282b30369011602280552a8e19ac12a901d0b72198c812404580ba0154aa380450e8a0d743a185a5268616fc780866b0cd2000c8299059100a19bc774405d80aa0114aa385bf1b39011602a95470b4a0114aae86631d6a16e475e40458cd20154aa38045000619ac33182cd20b241ac7dc80670b7620141569083005a1edc02e844507a217e49a942cd80aa551c2d3804500061d042dc90531f622014774802d26fa025a156c8b11de1034e210841f1e3501b672a8e591bee3b8464d406783be3ee202ac05500ce018c2e594752721019e06980550b6a019c03680450cca3fec7d880330b120fc41b8932281a70ab402a85b520a619ac036405580ce01b421c855d00aa01140018ff301a640741ea83972042201477183f305990e5e02a8ff301a64074036843900ce0f542ae804500060fc4166c1f91a0d034e02a806d0006166415690210cb6409446487312065019e02a80670b6a01b421c855d0cd20b34810406780ce034a1cac4231e1d034e02a901d00da015415686652041019e06980671d690ab603684390aba0b32069c06d0cca3ad2036c2ad00da0154069901d00aa16b2069c5b5055a222482c806d0cba034a156c06d0cce034e02a80d31fe640847558003100a3b8c01c82ad203a01143a287410cc24094166903507d23ea44208371a67a4572156c59f008a1d143a1874102f2195c75582ad1f5216fc92a857d089e3cd448e89430c7e4092156c7450e82077c027915d0f66194c1d18f452049034e02280030e8a1d0c0bc835f0b6a019c7fd9053100a167c77489ef0afa00e47d885a70b8641641278eb5012f077c027943280cf1d143a080d302f2025c0f089ef0b3e019a0f0c1e10729025e0228179012e55042cf89ef2a79025e44b865306be1d14279830509d213840bc866120d6167c4f7932b1f7210ac841406d8e8a1cfc2ae82ad00aa405c2da839680ab025c02a806d1fae07d475840978e8a1d0404b8f4500aa157416683710cd2414a1b8c09706e20f863a2830305f21d0432680e90b8a097a1b8c06d000645bc1b8839583f23a721b8c1e100d9025e33180550aba0b34334906a80db025c036805506e1025e03680550aba1d1439f8599012e18ac7ff43719fee19ac7fd40978b3201540368ff70e8a1d0c0bc865b200616e46cc857c80db01542ae8357008a000c3a287430e7e1d040bc806d007a025c2c483950b320dc41f88d071a4226b44d58d23264615f441a85a70bba16e42dd8d1f0cb6182484186cb0f2d0dc61ca8599012e1624036803d00aa1574022800302f20f84255847906e220fc3de934b1d6112ae3a1873f0e5e1af21f0c7450e86138439f84ef091e410c1f0847f0b0218546964395812e01b402a855d0006138439f84ef0956168c247858f0cca410c23f83948b1f40dc82e83f108fe3462255c0970b1201b401e80550aba0d5c02280030e8a1d0c39f874102f212ac81b83f11a4226b44d58d23264618242be88350cb6169c32990590f2e4d0c2e08fb120c61b6c98544ab8cce025e02a855d0e8a1cfc04b82ada68a40ea0f2c6bd0e5a413a04bc06d00aa))) (q (ReplayFast.packedGroup 6 0x5c1ae8025017e18cc4f08095106e442488a87dd07e2102a420c45523bd122e245883690730cd4a7d42a5854a492c177875706ba403c09483631e96123c23f869995660dd44b142a585fe0bc400182a500063e741ae901306c63d342478698906b0d841b1908d211e13da418c3171cd5207e441923b29492026209858e900b0dd44ad480394fa15cc2b2836106c62a243158615011a41ec27b47fd887e246227fc12909fe14f23ead54120a51f1607981888f7b185430b89d08f77256c1ba8a708f6f0cec998458b8b164c6222cc45908ba13ec29e47a7868a3eea39ac0f324991b6e29384f68d970e2452746af8a0e115234cc47f0526285a338ca910c2a2aea337c93b0c2e23e232cc517065e4aa22d2c44512c114ee27d950a86eb0dd40c58397872e0d7c1b083630b6a152c29d8543074e40bc81984f6872f0d742a5853b0a86404c807924a83170dd41d2856d0aca0d7c337818b076a0e9c1d990e726d2438a0c5c66f0b4a0e5c0c584aa8b5b0edc786453f83220c7c92682fb0539062e0ea835d0a72220c3ee923b0a7e16b43ce8823248a351c01a80870b1a181c20b8373151e20fc3d3818b02b2196450981910462274232cc68f0cb119be1ae83970cde477c1af91cb06ea0e942b6856521a60ec49b491d68cdf0dd41af835d0ce219bc8e683b921a119be1af835d0ce219bc8ea467186ea0d741d790df06ea0eb41d7835d21aa19be1ba83a50ada15949b445a5872e0dd42d283a50ada15941af835d0cde434c87990e1075219c2337c3a50ada15941af8699074e0ecc873866f21c51a661d2856d0aca0d7c1ae90df21a20eb433790d48b4b0e5c1ba83a50ada15941af835d095616944418539076a0ebc1dc91d50cde47322d2c35d0fba48ec2d288231a8e021c30384171232059c52445a586ea0e942b6856506be0d742d285ad23be472c1d88671a9de19be39885ee8b0316043ce4397872e12aa332c27b0cc70c7ca4f465fa95e20da1cbc39725020dd232dc319264d0e5e1ba83a5072e115232cc4c5152d0e5e32c88832476351c303839701e60d841ae841b0a02059c52a4659887214e232bc40b0bf348ec12a45db866e0cbc53c8a2b149228344f8874122b220dc4e3458982ea05dc3cf439788724b341cb85391106162491d8d470c0e285441994a713a916261ba8397259a0e942c4845d087214e4441923b1a8e181c3ee882302ce08c404389c7282628322c4c439072e14e4441923b0a26351c30392cd0b122794a5395271379162621c8375072e14e44409239074a4b9422e815502ce261a1cbc589259a10e42b9856d0aca009c00f80170aee0d74012892d143a03cc0c485db15262a841ec85f70c0e186c4ec8ec7048626d400183971e3917de4188d468bb703c4079843906ea1d1c2b9856d0aca0d7c2bb835d1542176c2fb89d90c5a185c41990d7239e446c46783b1085e229c33645f7954215b42b9843906ea0d7c1ae924f03223b1c4ff8651266a181c32191d1114a19b41d890d88bb715942b683a506be0d742f689b50bae51f486a4589887214fc4418539095724b40b38a6287df10bc3364375896a176c2c48aaf259a2874496837507de0c5409881230e8e1cdc2b9856d0aca009c00f801706c215dc01284ab089e03cc549850d154206241ec88a3118e23443d7879d106e11ec4ec8829099a12dc18f850f1f1d12ae1ba8589096a176c557853f117a12ac1f787470aca0d7c2bb835d0bee11fc26684b707aa1af45608ab7229a173c8fa84990e2d17de25a85db0b122abc1f78ee7099a2b022edc4ab0b6b15242a5853b0a86412c827924a8b13130c1f744b589560fbc2fb8589096a0dd41f7835d11061f7491d853f104649146a380870d0a181c80a8417089e24822c4c3750b12220c2d6c7dd2476208c1fb8d468b1312ac2fb83ee896b12ac29c837507de220c29f85f886eb0dd426683ee86eb12ac2c483751046122e3ee840b910614e21bac08706ea12ac2c483ef0e8e15941b0857706ba102c24585ad151a4c0c35e84b5153916b6255858906ea021c205848b06ba0fbc18a85130a6e220c91d8d47243e195a245c35d152e2a8c20b85130c0e10ae29b92831a8d102e25585db0b110dd6255842b0b120fbc3a385ad081619640438375089e1e4c2ed84ab02621d1c29c85b5152e2a34441850d0a2648eca939251091627445098edd13e627e413789ac8cb312ac2c483ef10461f7444185f78a6e144428984b7153d0dd6255842b0b1216b4205808712660dd448c85db862a54c4451861509a620c21bac36106ea24742ed89208bbb1a34a8c440b89561d1c2b985650c0e351c315878b11a2102c3a088590a6e143c28b8513249604ac4c645db8d1a144ca8c45b586c20d7420d8a970b6a172e9f388d08b6b0c541ae8363248a487c342848f151d16b61ae83ef0e8e15cc2b285ad089e18ac8f3866707a6478a2d6c35d095616241f783d30a72478c441923b248a24cc38a91b08b1312ac1f7842b0b1224b45508315004e007c00b8025089e5254549458987de12ac21584c315821d1c2b2857706ba2abc35e84b58d1a476a215c35d0856152c8ef44ab87de16242648315096a13342da843909562b047c285ac8b6b169425a85ad0986132455745ad896a12dc3a385650aee11e435e85ad09922b022d6c8bd11060d7434691eb200e) (q (ReplayFast.packedGroup 6 0x15c0b684aa80af009c0778f350e82492c0b0801f06c20d743e28f7300ad03be0b080271e6a15cc2b284db09d61dac29284ab098603bc316816706c20d74811841b00ad03be2b9856506c20d740b394cb204611649b840578ae6159431794cb07e1009e077816101de009c79a84ff02be2c1c22d40279e6a03bc27f8a01095621043a085730ada12d432883490316136c293876d243a015c1b18129064a085c18389b10ae61594013801f0aee18ac43a8287027a23dc054823b080e056447885b583d246fa02bc129042e0d7c8fc835d23be26c42b98565003e15dc01284cf074a0d8c31587cb02be4f743cc80e31e9e3e9c89a911f02b246fc0ea90f300ae25321b1c35f23f226c4a5692150ce212648a7418b8ae615b479a80ef0ca226c419281290e8215941b1861b0c56062a25acf3501de13fc50089b10af615cc2b68565195a18ac3288f350a560c94094874106c6062e09d925681df03bc2da84ab0ef618dc0c584b50a72220c44387dd114e176c2e7866d0c0e12ac79a88410ada15942f485eb042e0d2400b84c3100a1cd412e80ed293207fc12292cb13121a6239ac21701ea097c04381fd10fe0c24193813912d5176e1af835d07aa28745214533810e03d225ac18b0632085c79a834901de16d425588410ef618dc2b9856d0aca0d7c1ae84b507aa17ac29980ad01da097c0fe89d90c5621fa299c5cf063209143038539251219b225ac349095621042b685650bd228744ec84b4831715cc2b6865081df3cd43bd85730ada03bc32880db06d903be2b9856d0ef6062c3288f350692113c4ae89d90ef616d451185730ada062c32884ab089e26f4299888312ba0c9c10b87dd04960f4c39a80c304ba03bc11f82070aca005c0d482891e4a25bc4a385db29f11cd679a87410ae615b43288349064e085c1838565003e005c12f8735280e03cc11f4735842e009c2bb84070e6a0a1a4aec5730aca18ac3dd8217063203cc122418b8ef6059c3bd80f301e23cd42da84ab108215b42b285e90c6e0d7c1ae8539110e229c4ae879312ce062c2e991fd2242478c88890f9253a19b24aec5b50ef6212422a44b592ba12d45444a33810e49ea3bdc8e91e6a15cc2b686510ef6009400b80b91466244251dc4fd0a7928ce10b83490ae6159418c824513b218aa3bdcf3514660dd449d8507072224b43bd816e946728fc516c77d0721288e00f87c4943750e44414a17800609021f9c33729f50fc61f883f2942b53b4a754877864652aa244c36106ba0d8c244887682e705cca9c418b9512062c4ae4a11862208c409c4a0580060c0c1788240940312ac420876b0c361e4a4ecc31d1e5d26c61b0835d0a1202d420a49ad8ae615941b0835d2046105420b899b8a0e18b24c7c44b10dd22f628488bc93030d7c1b184a892fb0c5c1a8480986c20d7421c880892c7111448e4953a9fe42424a8c15f08b52106516815f12a6254426684c5097214bc1ae8963155a2a0c55d8a91089a1de41b3884092c713345168167148614445168155089a14cc440888310da1f744be851112a213142668a2d12a6059c2268533110248e42b9856d1186263c4b18a3315660d1437687790ee22604328498f889a14cc44187dd0a5e28ac1a286ed11120b2417589891d7e1cbc4c6c455143926264b5909114451b2e3658a5a92cb261c52d8a55065e04647ad49618ef21d0492582f705de1dcc391875692a728b44a981671009254e0af8a2c92a328b40af8155099a2544222844d14fd254626284b9137a14cc44187dd12a22ab44b2909114360dd444b8aba92a326f429988830fba220443692390ae615b44be88c312a219444a986c713b1254e3bc89e525ca253c1ba8a0092a326f42998881247221b444187dd12fa230c266856d0aca0d7c00b89530dda26044b0895d071222244a894dd0bda251c0d485d7131244c24c0c6ed0a66221c42788830fba1334262898115022a741c48889142e3e8ca6e8a17150215b42b2835f002e17b40d489b10bae26268da828d22f5260637684cd0ada15941af80172122222450a8a11071253742f6899b0352175c8bd91b503de0ef2365c6cb1485254e2628953146642445028375112e28ea4bec9bd099a13141af898d131e26244a2838908c626b4848849d27ca25f44448981056a46da4d6c77913592a160608727135d298e2259524947f0dd449d4a1d86be0d7450e94ef075228e61d890d2946f1cc439483ce945f1de41c84a2d89722494266852f08ba2474266835f122a11141c491f90e6228761af835d239616b48f74a1390ae221a4ffc389086127e6a1a888293d310f429b492d825624b24b3c96706ea2b1a4f2c96106ea2a9a4ecc9e925ca28ba033c1ed00cd27464d68944937b144c28b898c9377054c47649b58252142492549ad86ea26424d5c43f07b243ea4bac6ad0f0a1f2a496c7411ebd2486349924890d74244435848490f321e4a3c90ca917b02ac20a43fd887e0ff2458c27b208122b619d831d06a12296194813c913707ac89d4899862e525a44bc50711ad222613d83451eed21e6a4483b1076e46a243bc503091d21c613b82d30db20afa424c36106ba18a4056927a8c371cfc094850b24950fce4af896b0ae6159400b835d004a02fc319894b10ee186c46891e7222a21641f98538881709ec19c82c487e30dd454d85730aca) (ReplayFast.packedGroup 6 0xe60b08038817f0cd447040978a2a144455f4039812e02fc0b3816b09560cfc195803908722404a94894284430c7495a40d3a5421d3205fc01f02ce408c0c4809702ae02fc1a8831d05dd02fe0128573044200e421c80d302d612ac1a7830704ea02fc4e881250a2e28fc4a7894b12d6083418983330e6e1e7c9e242ef947e23a205fc16b09561df447c88e9297223b44a189010622048c19988e0812f025c01c80bf0ada15943989532817f007c0b3833b000e009405f42a5a5be4a1204bc33b02ce001c00f8025012e02fe82d82ed02ae54d204bc161017e0dd40b584ab007210e44a5825511a2216404b8530817f059c0b584ab2a2624ec3be8785128624cca838908812f05ac2558157137900e60b3803902c226b2039c36106ba1054039841680df1454177403f875647e201cc16b095600e422880390ada159415285ed06ba01bc53d91d9012e056401f859106be47c401c90eb0756014443d8915017e442a04bc00700de29ec908835f23e216bc1ae91d9054a07f48cf90eb049e0eac0198096854b15cc2b2862f054a01be01c806f143a0e52037c607007215b42b2806f0bd21e14397951a872b272c30c8a7c80730d7c1ae803907a90a9690480070cc248420e9d2110cc2482201cc1d302ce00e4152831d20b60e52152c5730aca18bc1524039802e00940b380bb0ae6159431781d3074a05ac25580070ada0d7c1ae87310bd607541ce806f23e248448ec910b21d616bc01c891911f224ec99d851329c10e760e9816b09561df429c8881110623543ee8919128623e44998395231e20dc48488e9248226ea1cac8f904da2402152c06f2429074e0b5858f095502fe0768017004a03d40b280be81a713a4270856d01a60e541e9839d03a60a921cac73f0ae615943168395000e199c32e9058872b001c3ea40d389c21cfc3a0816b0956001c1af836106ba12f4209860701a640fc80b83951e2610bc5548aa713aa14541898eb6872b12f41ca835d09c20d8420a801f004a0ea2069c4e106ba0d8425e8415003e009427c80d3072a0ea61d49022872b0d741b084e101da1052069c00701a60e5227cc73f09c20d741b084bd0826181c3a0816b09562aa455389d50a2a0c4c269c7a90e9d12f60b584ab0ae61cfc2b2863309c22024037903a89770c0c50b4395800e0d7c8128395202d12d648080d111d90a9615288348913455c0ef90aa88b30cdc4c3445188a22a342238a7e88a310f42208a7c8753054c0714363a3be47e41d590f285df144c55440ef862e4fca055c33110dd023686f836321cd009e9e394c6800f0d841ae8f35000e10e401384ab05de0234283944d125a10543148963010e02ac4de80ef0b49023601384ab000e0234098844513c9023601384ab05de001c21c8963011a1692177c0270956163c00340ef8a6a220c3ee8139062211144ea408d86c20d7445e4027800e10e479a802709f614eca2c853c804f009c003405781da0622013c1690ffa2472003c00701de009c79a801706c20d74012805709fe0bbc04680b7017e11449e442ef89fa28ec177928c80af03bc02b802709560ea44e3853911061eec3ee836106ba256c08d8311146604e21d4c4ab1e6a210400380ef004e1d042b283610aee0d74a5683a90a12106c20989b501561db402a83d309861af449983f187e21164912871123811166387871523910fc68e3922f0e26488a1d4d4ad00de254490a400781de015c0138f350ed6001c2a084ab140221043c98507095614e444187dd0237256c4e388371491001e3a0801f002e00949258129023602fc003411b8252007c00b836106ba009420d84130f8a02da077c0271e6a1d04303807301de1dac000924a81df3cd401385730aca18b403980ef1082258429284aa81df3cd401380730ae61594316862f0e820d7c07789b50652149c3b6815f027a10348fc914f243a126449240ef804e15cc2b2862d0c0e3cd407784ab000228ea077cf35004e01cc49685730aca18b430380570e8215b41af801706ba14bc0b780012496149c3b680ef0bd2133c43a81ab023645248ea90df225a478c1d8802f059a47b208dc35f0d9647f48db90e722fe44cc0f683b702350d8e1d490f881df0d7c1ae83a51802487489a91df23f2453c879803d0599015e0b3805680e715cc2b2899b0c5d015e79a816100e6009c02b80ef03170cfc4ec40efa04615942bb808d0956210435e869912ce19bc2b985650c5a48ac346893a811b1d0429285430ae61594316836106ba492c20d806f011901ce79a802702c2015c3c1877d0f0215942bb86bd0ae618b425587670c6e059c33780730a72259c44388a70cda1c4c38791c280af058479a80270e8215cc2b2801f06c20d7407780570f021d9c3c1877d0c5a062c0ad83632496023403787c508250d8e255850106c6252c4a2895f27f225aa1b1c50109560dd44f08a9b1322145c4fc85308317009c2b985650c5a12ac31b9023031601bc039836313c20dd44a543639276095446788d1114e2164336853111d22464499870f09a602549f1406f8f7a278430c8a9a80af03bc79a874100ae122428194592995015e0778161004e3cd42b9856d0aca0d7c1ae862d00ae408c0c583f1095613e425e84bb100614f42f4854900dd062e1b0835d2199015e01385730aca18b40b0805709f214041f884aa80af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbfc119829f1b8a0ad47b8415d9fde1c340ae81cd212a1c44119908e82bb1c347f780030e860bc439f874105fe419c38a9553211e1c0c2af815c82a73b2c0c69067036605ec0a9903313de000c7ce8fef006207bc15481e5211e168480983b70b3641ec7b8804d084106360a9903300920be417f82c30591054e00381b302f63fbc0018f9d0e8a0c0c3a182f105fe054c83385bf0afa16542cb859328a2423c51a907b04820a3c1168d4482a73fbc0018f9d1d9607bc01883b10b0e3dc41e687b5257e054c0c641b385f20bfc162404985f20bfc02482c500923fbc0018f9d1d9607bc01887450e8613a417c874100be06f403181c90386053c81988950366419c1d885ab1a2a331c624801f267506ce7f780031f3a3b2c0f782f105fe16542cb9451211e28d41478cd880933fbc0018f9d1d9607bc3a2874309d213bc024806320663dc40d9909509520ad424c8ceb1bf2070451a83b1112a165c83341b380c640cc76580031f3a1d0c3a085c90e061ca438681c720cd01260249095036601ae035903283673f1c7f780031f3a3b2c0f785b706a6201c0d943539f8e16dc02490951fde000c7ce8ecb03de00c49608353211e510c3f98653036706cc7b843538e7e1d0439185f3274e073423c90132ab2419a024cfef00063e7476581ef00623f1c024932500e108ce001874305e21cfc17f8232851b000c7ce87430e7e0a24147908f0e5e41c2119c29d20e107363a187411dd5057614e935e82a7000c7ce828d1e99046e17c82ff0d920b1c98d407d800e0914120807d256d03ae0038341042e09ec8ac8d77025e0c0481e80292832457a071c33f1fbd025e17d82ed053901ce86390cb075a4322037c0070b3e54fa025c0070266062201cc0070dea269a012c2cb0ece1c9c3c8401f809648d4972401787221cb48c240078072025c0378a79004a038c293852b000e28ac2618964800f025c26484ab007214ec0378a791082038c2938a5b0a56261c2758a4f0e82001c2b6856506be007c00b835d068a03ac3e987930a7a1364440923925ca27c4039821724d60c9c98094070bd608fc07983d480e7025c26484ab007201bc53c80e30a4e296c29d895b09b2220c3ee807281d714ec0af8039149e01bc53c80e30a56261c04b84c9095614ec2228539110248e497289f111061f741a284eb0e82001c4ad87bb01d601ce4e3811b29ce113c043807281d7085c93583270581038e01c8097099212ac29d806f14f2293c22285131082001c071844f01d60d140aa8775130e1e4c298861b1102220c91c87dd25ca046c4f880f1294503ae01c8097099212ac0378a79004a21040038a2b096e130c9ef89af12c9038e01c8097099212ac0378a79149e11142898025108229a4003856d0aca0d7c1ae83d5096e130c2e785eb0a7a296c52a895b0bba14c45388881110a21b43d587170d0a1a4c506832301c628ac9ef851d135e261a071c27b288e07f414f40258072293c01c8097099212ac29d806f14f2210453486c901c6296c36a8007135e261c28b8125074a238c1af835306ba111401285cf0ba21c4c1ea84c3089e295452484630a620f6444088291d4207347e88fcb006601443d98068804b00e404b84c9095614ec0378a79088a1b240718a5b000e26bc4c38517024a0d7c1ae84c314aa118c2988881247200941ea844f14920f6441482e320ae406c24c842f0291009601c8097099212ac0378a79088a210453486c901c6296c36c8a2b068a001c4d789870ada159400f802507a617aca6b89f101d6034411940e3896e025a037c53b02aa00e44c3875d00de220446a80e3298d01be3ae8097099201bc255409780720d8453c809714d2054c25584b3097e296c52a851b0da2118c0ae89870bea236c93f86cb093505760a984ab02ba14ea0a9c039012e29a41b08a7902a612c452d86d10a76055422c90b682a700e429e895b06c229e428a809714d22954a8385351456220444188d50fba13fc1a08152812f14ec0af803912b6290c25c8361099612ac04b84c514aa296c53c844d0a62220444188d50fba155c2a989f114560d0427fc53b007205548488987141a0e5e13d8e8486c30d8442084cb09550d863a08039148614ec2bd85730ada15941b083970966149c25585e9089a14f44c08525143a288c357867c872f00e429d856d0aca296c1cb84cf0bd2057c01c8a430a760e5c255844d09fe261c3dd84d9110248e44618a2b0a8221244c645418072271c136827113e2544c4d2453d82be14ee01c8910872f00e426483971485149601c87ba80df01bc29a45098f220e4227fc4ab0072001c060892d1082140c3c944b58e621e321bac44d288a155a177c5250edd054e527804b13e1038e01c8a790c7e293a01cc167000e038c01c8943096a054c177403982d612ac1ba891909fe00e400385150a6e220446a92970aae24049ad80c3123a18fca3944b58a560e721bac03901c6054c474816b095613fc095837512761cfc1c88a2d0a0e1e144a1924b126614542948537123a249481c888081c700e40b584ab000e007c01288ed12c62474071935b120212d4199940089ff05ac4b184aa89fb1e141c844fb867250f227cc5150aad138619a9528897b0cec9354451815208fa1d4d445231d0e763be92ce872b18fc431403982ce00e447c827111e107c60fd81f12169) (q (ReplayFast.packedGroup 6 0x2b5476e8b7880db174457f402d862e085c11f819b06760bfc921806f06de49348ac8fa701ae0d4492c89f72826167c22986050a9635dc16d857d0456030c14c85b700da00b41c28aff178a48dc5d5456d8c521e2a1c2c539110248e41c28af90a2e15b40a3832f1c010e16289863f160a220491c8147065e2dea036c54b070a18a43c584b9099a160c226844500d90e161c28a630b072e542218baa805b43b48f9910d242e482c8dd802d0b061c540fc88a88c372c1c09e850b0c5515f619d8317042e493411f806f03360bfc921836f22b23e9c06b925913ee504c2cf84530c0a35dc16d84bd0c6e0b3c2be46058336167c19d9409097a17f42dc82cc88a7114c43e84bc8bb70cecaa784bd0b92287a2e8cb1b17822dd45dd82d52919161e28b8ba916e648cc19793fc80df0c5c10b823f03360cec17f94130b3e45644fb92591aee163c2d586370a7a17f403782cf05b6036416685b90afb0cec18b8351282616dc7928217047e066c2cf924d0a962c6c2c383850afa3b6c590438587aa130c1c245879e4a536c2a58629160e1e2c25c84c5099a161c29a888110da2c5c5868b151632479459045b78a9a116c22e8629099a1e2a2d5d35b00be12f22d2c8b9119212f22c7c06100c6097a2c3c587189107a60f4858f03ee07d4857458f83d2459c0fc90aa83d307a482845879a2a344c8838bea8afb31246288c451896347405542ff862e0bfc001829c840308048228994897709ec0758743000612ec10c829e8033006400780b88af7046416986d9065e48fa2bbc737101515ce1c484368adb0bcc17d92de8acb087c302454f8b2a4a3a2a3c05d0ee5150e37c86f300b114f610b853c8a83085c952853d84be495c037823e87f30d9c1fc453b94260fe2292c10710d508de11b8239060d146e3ab84db09c61dcc92c823289ff15a413d856b0abe07b2274c2a30fa24052269c327269a3a24946861f00b101762e0928d0bfa0172255c6ed0a9d116603092bc88a717f42e180588843105c3e1815887c31e742298822879b145c95443a38e0e4f6c38040818bfe02041f34007800e1aaa1cfc007139d0de600390be86df001c73d4361800e2ffa1afc00727a50d76003927286a7001c4d342f9800e1a7a16dc007196d0b3e0038ec2859b001c5f242c3800e27f215cc00719710ac60038ed08527001c4ce428f800e283a146c007073d08ce00383788267001c099422b800e54fa10cc00705b507b6003889283cb001c37741d7800e1ee20e6c0072a11026e003809a8393001c45b4173800e08620a9c0072685036e00392fc80bb001c9794059800e15f2014c0070051013e02680f728ae0722019c03307560b32024c04f00921c9c0b9404f839a054c02780db03ca075c02c946f00ba0ee4aa8405d8006173c10082ff05f20b1c02e8ea283cb073407893ff0091075e7d683b91d3907360b98153009e036c0f085cf0092000c18182f905fe1c9c39682c70402097c0e681d703ca3c241268cc483cb000c17f82f1053e07940388cd483af000c17f82f1053e3e847ba8fbd051e335a0e6c30305f2097c00185cf04020bfc178829f058e07843c481d703da3e847ba8fbd051e337c22681cc83db000c17f82f1053e1d040f28fe91e120ae41268cd3199e1984a7d41e580060acc7ca908b1e420a3c1268cc083af000c17f82f1053e1cfc3a08cd519e233cc676830f0cce072e28a84d282a7013c2e780db000608140f0804905e20bfc14e8cd900e21cb47e040db809e173c00182091e02075c06d84e905f21d0417f81cb00be053c0a941d781b6012402793910b9e000c780820900b24ccc2a3817300060bfc178872d053e01c40e6c741198233842708cde81b7073406d916f07c1036e024854b039a013c9c885cf06060be43a082651e02075c07880db00b234546878d090f5a31220ebc04f0b9e01249c88f01039a4ffc02c8b10839b013c2e780030411072e9f582c90395072601888ba838f1534821404f809e01243988fc0831b000c0c68ea303d23a620c6c00303d607d47bc41738e7e3db4024411b8e5641c2038c00300e23de47c882911e4d01c6996828f05263cb2027c04900063e1c7ed81e905e20bfc75a82090062046c14f905d051e510c66c87f30ca6013c038939102e501c60018f87031a32bc116822b038d013e75a80031f0e3f6c0f487450e823ec402780710746418c82c81cd0b824074aa187fe8237000c1048eb51f0e3f6c0f481c906de40dc0eb93911f62073408d90628393000c7c38eb51fb607a480e81e500a207247fd894d1e7507960e4817283af0ed40e48ffa839b3ec40018f8700623f6c0f7874305f21d0417f85c71ec20b1415887030e1a1c7c3f6905c8393000c3a182f10e7e0bfc2d0829d0e5a1afa0e3cee91f02414a0d9c1ed03ae3ec20aec003036605747c541b3845a08ac776418d80060c0c178823f1f0212ea0aec2311db1054e6248d15198e007c684406b83ae07ac74e40499d96054c0ae804920ce06340358003038e3e720c6c0031f3a0124833815302ba3b2c0c69391038e40ca0c6c049212a419c7f780031f3a3b2c7e382cf10024afc9718f4c8093054c024955721290126003815300923fbc0018f9d1d9607bc018874505fe13bc0c6872f211e510c3f98653059e3f1c0bd85bf118207420c6cfef051a054c0ae800305e2) (ReplayFast.packedGroup 6 0x27b413789971341008e0a5817d02f2008c486824f12ae08f42878a6d266a220c526923302d2297a11ec2ff0aea159c0be8179148e09ac0bc817d049e255c17f8607000205ec0bf8087047a39d4536873f060e0cac1a48a7501da05a41318a5f0c6e263a17fc17902fa093c4ab945b04862e841938087015a29b441187e511a6114a011c14b02f612f4011874125e10bc61a4830685a303b411f426b847e0c9c315424f864a11420a5c015138903863088db280470cec2be401d803a008c0a580e084770344321843f223908c618f8230844b1c8c1514201a50613620f0c5170a6906ce08c8f5c82bb36cc7fc94c6823714543b1406b8a16229200ac06b002a0ba4118406b82ba01aa038c3130c2e113475b406b802a0cf4035833b12f225cc135899712d901ae00a833b067e01ac03889e280d700540b38523024a0ce419f856f0af205e408d87031206241c498806b11e9046e0b381b3002a0ce40b08903120e059c00a832b126e23d49bb811b123d06ce00a833b11f9057600a833f02ba059c49f415d802a0cec0ae818982ce23f20aec15d0312005419d833d02f606cca6381c702ce4d020e3c251049e44620d9c15d0b0e1cdc00a83390366059c48341b391b2049400a832b04ee4d9c18d415d8312057439b801506760ce419f833d065605ec0bc897312f6264c4bf89790626145413b820d0366231c3a781c70ec623649b3822d1f2d071e323898a836723544138763049e3f0a0c4c34d0029057621681671251046e13b812506161ce410688270fb6424405bc16711c901c61368a0280d71b4c18582d3260e08948b54015831201ac0b381610ace1cfc2ba8015004602dc316815c80d707842b3857903121cfc03586bf0aea08ec84780710c5a41bc33481c680e307842b3857903121cfc03586bf04761d043c5908e80d70784216818905e21cfc3a085750ace0d44316806b036636f410089b7137226cc28a86170b0a549a035c73f009205ec2bc817f02361c942f382c700d609c4038899880d705ec0bc89bf132a2704168806b1ef108c60bf81790539078617f8188836705ec0bc81e103663e1a0c4c17d02fe08c418e8188840305ec0bc82008463160c2c782310637059c47a4231932e0c6c00a80230afe08c42448167016d12260bd8179045a12240ee91048b1f05f40bf8189860e059c0c445838b0605e40bd85750ace18b4860458782ce240a2c1c17b02f207fc2bfc16711dd062600a801d004604a405b81888afb05f40bf831928b65164183450f8c520c9ca2d445394124b44523442d82d605a4486438584ee4222166c2cd070a44bc1da9128870b0eac1d7912a859b426484b83a7213509963c8928c847727744df868f13bd06d614987d282cb0d0410b826502520c941838281050614f404f80af0051056e21f9472826711342228b9080e706dc969406f97822f143698b7480c754bc5968615167100b60b3802d06020bfc19d8d77042e0c5c17e903d051a0d44150829d032215fc099858f02f203ac384807310a603cc031878116322c3436c8b1c80c71c2409484eb05fa13c4095831700c601bc6288cf31a62230c36c87e91a7216cc3c28d3a81e713ac27884a880df1c24095806f188a1b4c3968c4c80e70004333905e80df13ac27884a91632345c586406397f22f345f38ee109522fc2016c2ff067635dc10b924322b200b4043806300de2e847ab819d00820a3431b82cf00e602b405a918501e6055c0ad8ae702b602ac2168bd282b7056c28a886f0a6e0b7c50d415b82b652e429b415b91063b745e540f382ae111457c8adb175e441c5d8407382ce085c17f9159005a0cec921806f07822e84020816100e501be19d831706a200b411d82a3042e27dc2cd80630a5e01b403785ab02ae23da037c23b0546166c3a882cf0e5a1e2a036c2650456097a031c02d06760c5c1a8806300da08ec747406d86760c5c031802d05fe4564921821717420f047ab875b00824614285816700e5018e016833b05fe490c8ac83171aee085c1a8806d17420f040ce8041051a0b3c03185a50f12059c0374063842e01b45d0819d005a0bfc19d8d7700820a34167831724b245641a8806302b61e2c03780ad01e6026c2c783d509823ce2037c16100dd056e19d83170a960d42039d35700323e9a031c21700da2e840ce802d05fe0cec6bb8041051a0b3c92183c122b2018c8c381b5016a05ac037cbc316ea2f145d58ae120ee3b7446c4063842e01b45d0802d05fe0cec6bb8041051a490c1e0915902d6059412f8fa700e6018c0ad806e82cb03b4a37806e80e70cec10b82ff22b2490c016806d07822e840ce8d7700820a34167816b04be3e9c031806f02ca03cc16680731a6e2fcc69a42cd9cb6397464e9107186501cea3f807303ee53bc87183a721a901be58d8583172a11742eb94ee80db00b419d8217062e27dc17f8d7706a208ec151859b00da02b40598621051a0b3411585b9040641142a58b1a80db00b411d82a30b361a14303808706760bfc10b8d770c5617f420f828d01da02bc0b58bc31e0e2b82016c2ff22b2085c926833b00de3e9c2be89fb0ad2504c18b823f0b3e27dc115835124b2152c921819b06de176c6bb82db01ae030c30382750c3600b43be878101c61ddc287806d070a2b2c57c8b03062a111475b43858b0e50ec29a81191106))) (q (ReplayFast.packedGroup 6 0xb8c17090311106424ca1683c30fba4d4c09b8f9b001200147f68ec902ca07bc3ec89cc8aa30c9c1c8837d0b3a16843aa400b80161abc34c865306b21314564876d14cd002e33786af0d320b8428b853511061f7409b8867110221b4329874706b2156c1ad855506ae1c242db93e50d921b7c45a92c9115e002c8488ab5156228c43bc866120620b2c1e193908017156c1aa800b000a0d6c2a8810d0d2e1202384c3590d5e0d5c55e872b15721de446b83c50cc240c41e192c28ca71dec3298a590d5e145c29a888310ce16dc529835506b61c242408a2914161a142c3477f86b229da329c6af0a2e1c343bd86990ca614d4440886d06b20d6c1ab877d157a16dc9f286c90efd194e357865306ae1984a6190308eff0d6455a8a3d0e1213ec512477b8ef629643bd86af0a2e16dc514877b0d5e1a6426c835706b6220443693e5110e213c3bf4783889a0eea3bfc6c90d5e0b2c2618a41089a0d541ab8a410f8e0eec3898fd08ef71abc1ac86990eda1dbe0b389408edb140c1aa877d0d7e123480843598cde1abc091835b06b21ce428a93f08ecb140c06d87528e8b4a8c030836c8e6b0a0c9c1472b95562864241c66f2122041c3ef886909051abe32986af14c11c96240870f8d0a525a384c66f06b61492381c5030eae1d4c17586230c3a0a4c0da92ff06791afe18e877d0ead0bde23889da846f1d043ba82f705d208dc27b85ff25190a5e13b82d3052d1abe32986be81630ca427a86af00d5028605080b100511bbe3b3805c8dd716542c982f88d971fa4461448386aa0d6c24146bf82ce24aa357c41105f11aae1a58f6e8d3f1e4c1e7469986b60d64092851727e119f625390308ce30d2c97b466f8cde25640b388e68cdf057c0b0890e840308043a6466186aa0d6c1ac9011201a4fc20bcc50302f1194e0b58169121d193e2e987168c67174c1dd461b8c0e021c93c46119dfa17a2302c0ad0c523b1a292c6930a49176e21f885e8ba318546a345b786b60d5c08c849d10e61fc446144c78db20cbc08c84c68b5b0c8c3568ebe8b57491c9c445a585b6053a2c8d45d06423f7411a829c817708d405d41e3a38243e40f191a28b1f163c8f183ab23f9163e1db83b123a9038691c88d501c1161e13d902a842b05d411382148b0b0d04a6b45839bb6377c73486951cdd15fe19c85a929ba06dc17d86c91f8a09820b6c33f063a141c0b64567869249aa2a1c5bb0e4a17a200ac0150acd04b600a812c82db00540b64179802a05e20bdc01502f505f600a817c82ff00540bf41b5802a06d227fc0150a85017600a805c89a70054269439f802a13fa075c01501d501f600a807c8073005401c4007802a001a1bcc015073d0d7e00a837886bb00541af4353802a0d7219ec01506a50b6e00a82da856300541584293802a0a4a11bc015067908ce00a823283db00540f641e5802a07920ebc01503ad073600a81cc8137005404d41c9802a072206dc01501b5016600a805880530054014401d846e069a00ac01504e2007200ac997002915f6289844101a500564d080150446007217bc2f709d61dd20edd4eb142a483c1db90f283b307648cc916d03b6433a2bcd2a1294915d60ca887e8adf141c3ad4541a91653343b744bb81ee014c3ca439d80a601d49cd42f9865251820b2c0f7056a047a096c12d01360c0206ac1550682543c10b825f038615040a9856f06020c1c18c830902ca4a9425d86370ace101c111824b0aea311c6818cd717d2340406a839d19f233fc290844524664b34a988eb7110633ec67b8607266a0be42bc40d59a0a3a1c6818d05135233f419b85231346267c08b811105921b243b288d911be1f743f7885910461e746d98075006a1e6c3ca87c90f8205a406a809913d233fa2bcd073202915d61a0950f042e097c0e1854102a615bc18083070632059495284bb0ace101c6818cd717d233e492888d110b248cc0b48cfe8adf0d04a87821704be070c2a08153013604b41838319015a021c0b28567080e340c67b8be90c2a39d2033c06702b1054e1a087430e824a943a2821704be498c0a9454186820bac1408283013615022b3c341042e097c0e1873f064e159c04d812d2279159e193873f0682085c18092d50a8112ee18f84ba8a8f149c375877906921dca11bc003046d06ce19781b28a1f041c4904373807a0dca255c1fb1e3d12261d985ac88a7179444f44518632416a216c33925a50ab619182ac8833141c9d8418f8b22063a0c4c2f503110e763bf84aa8103101404043938c4223fa19ec73f1d3d04ee094813a83db0d040f6431b861a1062181c3211f110bfe3a08ea885731674a12426b85fa3b92133c2f3143d09362c99360847b164c1c94231864e3d420c4c303057105fe29392e70aca150a0bec5270a861dca0bdc52702f30c7419f816d8efa151c1ce40378ef200da0a5c53925d23f9a05bc33f0f02099a011c3270c5250fa00ec14b0aea15bc0bd817d02fe05e4011823d0632516c11f8607000205b405b824f0c9e0d340c481c701da00720e3c1c7224a09348d340b782c208c405b416d82fa05fc3a0833f060d02de05b893712d22884186817d02f20c6411f808702721f8442b817d02f20c6411f80ad1532021ca2d860704d605b4561426b90a22a9205bc17d02f20c6411f808728b6181c73a80b6849f1cfc84f423d8046) (q (ReplayFast.packedGroup 6 0x2d5a17cc52f004a05ba11bcae716ce4b345e541ef95b22e4c5ac92cd172d05ce5dc84e11691056e5a184e1173104ee5658aef15f64b3458140b182e6028c014402589620092017c44508962e6a012c15b005e3d941a2918b0a4e3b5425c8325025214bc3c984ab004a194410b879700b21fb42ba905505f100962e28024815f145c2898af8813f2d049728b80805f12dc0ad80af005e142c25c8527064a04a404f86f30df21bbc25187ed046e0be41af876911c1027e0ad81511e2a142c456806b106a149c094809f095211c405887a325cd02c629c88850f563c5419280e716d22e2403280b10eee0bcc40482a111ce1a14a8b40b1a91617144048f630fda3d5a04fc09f115a05442938741025212842529391073204ec1f392e70eee158417985e910123c94473402f896e14bc25c879302b602bc78a845b0a4e04a41118133005e224c46094cf059e477c0ce8ffd229e43cc0ac81db009a07bc4e940af896e04a425c815b02a223ac25585270a161d04297845d016223bc2398133064a23b427b84a508e20a1c17880e7015e019437588f189122df2178c741042e0bc2476c8ed07cd23be05a8629082d23b604f806a91d72bcc28b8535116b220c91d88b4815f0c94057402f8a5e056c78a8a6308be12e43c9802f237d23a686481df2325239e5748b15161211dc58948e588962dfa471c55f0ac61584143930e8dc3476c8cd90d30dc246aa44ac9af28de0db2375c6eb0b7e2252470cf571b211e8e32482cf0c9618941af44ab8c3e519417c418f859e0a32041c603010500be144918b0a4e04c41118491096e117c449914f21e644d48ef80f7009a00bc08587cd25921e8c9da87b50ff6047c255818f1ae6483c0ac81fd0a81233e2448cf49183116c3c991be917b22f46e98e4b0d2a38da45ed3651baa1a346e6415b82b62e3245dc4b7173114ee1ec853a82b7056c45bcaf30f5a2e020adcb0716fe145434d888111aa4a5c45b8b69248e030c5c0863f02b522de83b8b808b8f2db45b88b5516de171ca5248b597062e2ca528b56915f144c5d848ad864a5104057462788ba1052310c6270c4201620b9c17300511e663cc81e291531ab48c248a588e212a2449c32509ea0ae22d2c72d05411226a7784891472472a2c7c3470b4902362c7808c82e705cc9c2487ba72251bc935487388e21a0a239c02108e6444a435ce2d231e37a2431c19129c902be09e809f015d08561b7821490bf388c70d94a51b91215ea838df29093085c11f4841a91653340714835896e298a415c51313d12026192949e900f025c7a048058b72098a374c50b0dd1200e0db930c90031a4c38e47ff838a0b0a119ce890465061e11994be815f02bc0144185830a061c3dd47fd8a161ab4a8a8c4300d51fc63bc80c1079e49dc3f846e989a60d2419481290e7e3e7c3bc86e90f9652b434e86a907a20cf416186c7050e519c03546e986521de43e5927706a61a7437444d38ef23a24269934d0dd30cf437494be8fe7047c9b7800c8fe31b9419e47ed8c4a187c02c47e78c86056a3f0ce43289e37b23d2c341296d19fe3d28d8085830b0433f8ff08fbf0c3409c47d58ac64daa3e9c01926a11f263038e7e8f8b49949d943fb86ce0fea3ded2e51c511e6e28b879a8f771dbc3bf47b98fba328a3d2cd7f0da6355a3d0d2510fce4b923cfc5d505ae1c723cdc51319411e660fd90008f2f1d0c96a421581f600a2002c005042912ee00284ba873b00141ce43e1800a0f823cac00524dd1e260029182801b00140064787800a1e923c1c0050f291dfe002882a8ef700143cb476f800a1e823b6c0050f351d2e2e9871a8e8b1a543a5472b8b2618422e5c5cb23fd0e8e4fb83a281cb36440a780e5050d1c2618795308dbf421444146af84f616ca34cc1b71a8111de290864301a24b94959815a8027004c23b466f9146112c2e54555842e4c0420386370186056a241c7a9243d0d661ac8b8486b71114a93435986b2055c57e4359970a15541ad933f06b2120c5dd816b17090a7e0ce829e890719bc2418ade8cdf2ef43378b848d2f031c2db88828cdf19bc5a585550632421445f467d80a603142dbc7dd247616da337cba90cc30ccc222865381a250022aac5551709171e94189e88aab05845c2855516660d6c3be826d115a2d2a2aacb8515be2ccc5de85551066234442c923317510d6e5df835b1696007c5d445b7800a0c543ce8139114603dc01a94228b3b0c5c13d85b302c90d6e5df835b090705845c2435b970a2b7c1ad8bbd115a1e1c2418bba8ab71f6c4638a111a8d0d6e2aa91071666092c491835a8aab05ac5dd44838f5a2ea21fac9f90d350d6e00287ad0622095430b88c711a239d491c87af011e407c6d9813701ee0e721acc52117510d5e1748e8486ab0014347805324a235c446880f702061ebc08f8823272a1f5a0b2c8d90bea1b2427d40098b8e1d12002c00500120554487400b8fb62204463882307ea14da002c005130a0026002815702ce23aa002c6af0d321cdc002893902ce29ba002c00b09620014004877f0ef2299c52986af0a2e002c29a888310ce1a641aa835b09061204342816514163f2c15184b726a5059635785170a6a220c433835b06aa120438a8887109e002c1ab84b70f062902004c3590efa1dba002c00b09221abc28b866f06ae1a6429a86610cfa) (ReplayFast.packedGroup 6 0x6413780b2804300440ab8161003202dc3be8021039e12dc2f88f24839f2c7458f8b1715d22b3418a8517090502ce58480b3164106f6293918b0a81064e2ea871682b752043dc40218632149c4208ed50dfa17140e780210ca213ec00787988277190441c40b5889a1382059d50309f100660088ef9096e0062058c02f016100660088319003214bc0ab8351067e04cc22e80e9055e447c128921881630abc270815a8033004477c84b7003100962738c6e80330064008852f0162009418c8339037e02d405986f1072608d2059c1bd0166064c104945310e502d619c8202804b02c400c852f004a02d439885bf28a6243a05ac025016200642978209111602d42b6813b038304cc22e81d282771e2c8c28f330962519205ac011069a4624297845d02664bdc14284af12110096008834d0162462400c80b70a4e1df466488a1004a070492a85e9047a201c04384b1016a04ec0f785170a6a220c1bf844d03290dfe3ee9335059b1f7c5b2419595a62b942bc8adc82e72c0ca648bca816300441a6852f003207fc1038195032205cc166856b0bbe02c43c542cd840e1cc4375428596862e443308af482e7149c10380b70ed1006625b801880430a14328401980320dfc0df8011120214bc22f8a63059a4e440b98655004212e42f4402180220c6400c83391202164c01082af0d923dac0ad417382e6082232ac319067202dc37e85e90b2600821c0caef21222b2a1bfc01903fe081c0ca84b70a860b2a157caed049b2d1c3d68b5282b72ec45828477174902e68c386550481006625b802f0a5e116c48080b9059a4624008852f02b60abc1bf824d032a0064121437f8702527424442cd971e2d0c5c8847715e9056e8c48011016e1cc4104815b02e7461c24440b98022081c0ff81950a86461c0c88193005e14bc22d849111c602e437588e101c6056c25881732a020dfc166847f0dc24772471c731040d224e2df87ec8ff307e40f5918c8d874eec3e9802d12050dde1bb83d48c43144ca3942858436332a140c3390f2d079e10b9359050e06a42788306835312a425b887a80374d6c016801b0f16498c93280b1a30a12c4361401b8f6e4d6c19d83190036070c43282830502224c29e401b86320cec9ad87b70162171400d862108e221f420e40b1842e4ca4058401ba6b61edc2e281e7005a0cec10b831924f2090405980b11f4e21f40d4801b083a13c447140b1842e499c0dc833d050a02c220ec5270ece12a202fc2870ad6499425e805f0ff212dc10b86552576122429c888111aa1074a7c92df065e37ea20ecc9b083a327a209c1c50825107620e94868943085c18c84a091ef097416548e98c0e3bda447d3ef09f51b6e3a086da900f164c85646ff8a4e3b5237bcd111a2a463c67244138dfe0b2a11ac78b0c524abc22e82348727080c3c591850c524abc0de86ff0726036a157c00f0326243410485bf03fd080e2938ed50dfa06f40c992af04060aba0dec2cb037a0b2211ac78b230a141c314888f082648c427684e7122212a437b86ff00b2514c0ca8208837b0a040de80b081e7064440340258a4e0d3418c8209040e222c0ca88a111ee0704079802481734624474402185960b240fe92288033058400c8049069a24342b58911122a16ec2dc85bf01e6038c97a81ff29321e2c05c8235049e0084143491582c20d3418c8e670412222c9aa80b9046a00849d94911a72223a2487d1850f15243695586ea91d33d4c375c6eb040d238610381ff0b324c52250d27909420902012c02509511e662b081a88e8723a40fa88e083cf1d0c3108a0483c7078c3cc90cf03ce4662484d3530911241e02f82069207085c18c948324f124060ab801091fb13c415c46678676085c18c92790dc6107c31541d383a61974333920a90e7090c11f862105f621ca470c1dd21791cae0ee90c28dc709142cf823e89df1e5c31042b989de4c8418341db8c823292012c4712642364402c4011896212e400888e1004a14bc56b8b8317122e0422285cb17160e4422d8b7f096e0ae49d18b7c807f076c87991df0bd216f401f437d88961382008c37d00210be6294858e802314bc3c888e10f1e1ab439f801105f214a41a38d770ce335d42c7437d897200442978793004a238447e82170a5e05bc371867111fe354a123c717056a1c72102c377008d004647080250a5e05bc25c87910f2619c400884b916fe112c10240118962461435b801111ee12dc252845d06f9081625b852f004a23843c884b108b605bc7b28cc90ce253cc29482b900224d5c2528901032208143958246920317c479288ce91ff149c30f8625059e13fc97344a395b62b449728aca872703a41c9437d8a520f3c254879309da18a425142b986fa168415c48f78ece23da268c4d10a6923f68c286b70d4a23aa47cc50706bd23de1c984fe91eb1f7402248ef8a260f6421e843291db4a0c91948e1896e2382475c33d02fd239e3c9918a91c300945be8b5715ae2e0422085130a6e220c3ee909109622e0a460cad908822b6a456c48d29e122566478c7d21222f52449c0b3016120d671d8dd7212230ba1bfc45706fe43bc8fa83ab23b520266f18e6d212230fa3d1ce0d183e42446e347699dfa1bae2f484ab8b3207fa252c4a71129128e8c2888f289912860209356846f08dc5dc4473a59a2f1a1cccad72122)))) (q (q (ReplayFast.packedGroup 6 0xd7a14fc27b064e1bec14981cd053d12be3bc84f088f706dc8ce84af01b2035c97a802880c3085c030443f8df61baa1ffc34528790f861dd8051031d0afe22483fe831f1db442e400582aa057c5ed818f1c8e324c52e8e49185238ac1ec8477087e14846d482bf1bde0cbc18a86150e6e228c73a85f7118e2344048808b247220a43d788c3028a051c3ce810f022a11ec00683e10e7609dc2ac8005104d0afe72389011aca1854000874122b237442fd8e35062a228c46388cd252e1eac2aa8cff098a39149db868f0baa1c720c7c15f02aa324c7248c291c5611dc4808da91aca015c1938def031e39143bc80370c76538c71a8dd1278238f20c7c3270e7e134c6e8818f1c7a06cc36c8e3510ea406479e860719fe20b416a82f104ea0afa269c29710e238d42588e3c84670d2426984db299e1dcc32482328c7710f4179904080c3218c0304057842e0d24193801501da036402b92570dc61e5c3f6833d038a159a31cc63d0c721e52278cf830dda1b1c27284db0c96192427880590d52497c3a943878186528c31b8387083917ee18a8695212249847be417782ee38d21edc1150f6e2112109c3db0c76182c10985fa8f7f1efc13d821b1d4905de231852482eb05d40bb8826921f09c467f490d8c7e009a0cdc19b0051176e1ec863f0bb5242628c94de8877190401343fb87b210ec1fd49078a320f6421d89fe83cb0d040db81e5261910c676f843088b311641cd4903a6b63f549dd89029203186404a8837227e0ff2218d01f1b6617d407b80cb0da61fca1c3c387086115d619386250ae9116622c85c32722098a3ddc0f707c10e361c6838f0f7523fe28a87db0fba1f9446a888311a6531c852853691ef356c41b8c1e859b0b3461148e99bd20e246f248e38a06181c3a8949306ca123a450c8c31aa121cea988d6890cb0cfc34c905a894321445c0443d863e1d043bc86ad078a3a2430f84a083bf10f40ef47bf84f60d143df81cd0df606fc969483d843a0c921a1c27b068604ac18f8d911079211e594883715ad21060e284bc907b36340f2943c9073513c3688df09007154c6358edf19090c1628885131cc50ac6158830501d51f4e7118d5d06b638623e2c78510ed0d5692888c72472407c1aa8db28f73144c28a8e308c57526c5c5432586824d1a054c3250152495c3158325042e02a437147b78f061eca3ccc0d70ed30364014409381260e7239ac2e921091cae1a48527299e19240be87730de6192c39f8217064e063c3f685752625063e1938349042e35dc0c784e300020c0430380a517421d6c146819d0d4a0cf20c7c349042e23fca098ba1014a06740c74283850630ba390c61910a11bc6061854e8dc31eb4601400b862a002a36dc515288a1d7a361c5130ccf0c4c24146478c8e110443746558a264a1c4f446538a2614546524621983a20dc6ac42518ba6094433645c797a2528460645c5839a276a2c8cadb106e2cba2c6cae7012a2cea2b6cdb90f5a36fa00ec59f003900f601e88468a9f10f431042338ef208ca2a0c34110050d6e289835a8a7b0bec2c8451b8e2220f2286c01106b113c63738734895f085c20344a38e42153a039c34100e50e7e1a0839e86e716341b944a18ef2146a075c31f01d50dc601e83708827113472943a9889a39421c9ccd10eb50dfe042802886d30da470c84411c110da6223843d1c150b3641b8d5e85730c8c0e68756855f11146114285888a112c70c4283906e35aa127c7ad1b4508d61b583690f75080e07b839c83cf144c28b8c8c83bf0ccc32941a9a322304a03ec5d306ce0efa030c09b2499017e28a83a880372d1c3208bb0803306ac020806a8023004418c801906760d440088019042e0c642978157005a017c03084b900364b5c0ca878b0ada4c5c93394dd00fa241c25b8542832b149c76a86fd11ed018600c801100be104c0b0802d02ae0cec10b83190a5e0184101879709721e2c3f69279094209047ea84070082456a059c38115f50186008801900be0584016815706760c64293877d09623b5437e8865015e00bca6e82830a6e1b0c29e8883010e1f740ca88230599017e00c80110a5e018402f84b9005a055c19d821706321e2c2b6801b0e7e49e496b8fd50166499427581e681670cec10b831924f228143e28fd480bf01840088019005a055c19d8217063214bc0b0845b005e12e43c580b3018612849dd92d70fa60c0411f805f049d02ce19d831926b61edc9319265045614f477b823480c3004405b801902ae0cec10b852f0166006c0d484f1060249c47ea8061083906a6008815725ae149c00c802d0676085c18c82b905e24ea40d440b380220064016877d02c2055c05780b7005e14dc441923b03be12c4017801100320cec10b83190a5e1434059832f2802030c9ad866725de0a144748000850b0ae436d42358676085c18c9279140a4bac9d94203800223a418041ef96a62c140688bb082b748ec0ad41df96022bbc3a68b02838f0c5424141bd9602541c57840b38b8e2de2058cb4f25ca2eb200cc4b10031008618a9530803300440b081570032008405981bd097252e415780b1072214d444088832472235491d84a302e6155c9228bc90d1a2ee2059c0210022055c05982af01d2039c0e341cf839e46640ef90ce839f07d439540b380424ce40084021804200440ab82af015e) (q (ReplayFast.packedGroup 6 0x221491c88d50fba219c3d588c31fce363c6d7827b055a0d146d2846300ba06d46d08663198a0f8c170882d1b220a7ca1e43e39b4e3694231872485c31f741fb83eb02720b8440541b5872246143df8685198a175438b86c907fd01766c782ad1b4a0d1413d8c0b0646145c69f85a329ce141c04394971efe1a14352848106ca284400083e308364db430e805d036902ee225866a80ff09ec191812900d64f6c14e903d00fe02ea217c2bb18da10bc6d645c791aa171c60745a39b42302c1fa8d3e885f10bc127c24f1b5d052679e8f632932222c0a486a5112510be6d184b1085e3d946c7832f29f2030c28b85a31b4a14d444188550a5e12dc6d084551b3e14cc1fd4703815a03d2217cf651682368c6d58d8f065e145c2228539110248e40a380c7028a22143d58887114e213c441815f1b1e302c2178d3f0722461479e86852a2e3312217c9eb0fba0c44a738137011e12ec3d984b71b3e174c1388a1109be19b421783bc8d87220c4408317067209ec3578e85181d0e5e19c83968d0336b433fc7a904aa34fa335c1190cb10aee0aa82bb02ae2d02301c35b1b4516a628387c489c70d6c5a342bb82aa0aec0ab8b56850f1a0414340e5825603944e442bb82aa0aea1d1c00927ae26ba15dc1570c06138c2d482bb0e1a0c7c29783a30f2609bc0798b0e85772e242d4835902a20aec2888ad717022e2c22285310ca336d4441460382ae4a9a2d4c1570b47004495345658aca30b22b4c26d17f915966118bfd18561b0c61245099046351c04387c887db09b456743a3869604ac06083cf07da170410d83a289c7055427144ff90721f82279d3730e3513a636c8b7a89c7055c09d8b8c89af1b4436e8b7689272b9412a8ace87c713cc1f1443da4761f7418a88230e9e021c30384e8886b1c3433f86d91ab110b628a851318750f0626188ac865b145445742f58da242da173c445175d0aee1a5843c852711145d842578a0e21da124c18904c1090e0ac94bb084105de2c191c682933cac0c88327251a1d541e0849309b6138c3528d910eea1dcc2e08058825b1cfc00a915901b204b2053c2491b51005e17a82fb058900160538005002e1592002c16702921d740538509000905262b48149014e1d1c94d83910ac905262b28569014e02b4314832724ae0e443be8da90526029c1938629015a495c1c8877d1b5205dc6f7832d02be30a40918e2b0c8639148c28685262237440aa830d04ee324ca5e852101a238f429380230486082c17a821b0302168c98482e709fe205426b87772472203494b84350ca2052412b866b1dfa0aec8304177814e0e443be83270c5202b492b8da902ee0a4e763824984de33fa0bbc0a7064e18a4056925707221df46d49185085a057c72280230486086c2d1829302ee09bc06d8cff037e09222b4c1671c9115960b3800489a712eca10442d8dfe3d94258950128ca194217ec2fd1c910d7606b950c85fb007c71541779ba238f40bb8c2884cb09eca2885eb117216ec21640a782aa029a0f2d54f28c60cf2053c0a702ce3592053c4d3014e1c0c0b3890f02ce00140f281871c9222c43a941e582ce00142838e4503ca39243c8822b1f5e18746f782b90da606ec41d8207018620120f2c16706461cfc34e834902fe37bc71e81b31c6a1ae415385b106ba0bec17e80d701b20d820d5c44f082d029e26982650e06059c4878005014e37bc0c3873b1c91029e28381b72a264b640ff85e30f8606ac05381e50aca17f4301841a83cb079402c426584ca134e0b38c9284cb1c0c0b38dd11c8a057c614826509a637ba132c90f000a15a472485a904ca38aa2b4c1b703fe081c2cc86f50f6e0cf446585688e07059c381486385aa52423cbc44f01e91c0e1368da88d471e5c381861d0c461a8c19e81b484cb48dc17d919484570c8ca8a826480bb0c8c02e928d04564b4a2b9c4430ae51a7613d902b06460d2435b869c90bb1b24a0b47f3809a063a3dbc6230d8e52ec2a0833d0b091e5e46587030eca1ad432581b485ef14ac30e86230d8e0de41e7833d0ea24fa20bfc17f0c3a188c47584ff0d4a0bda0bfc50728d6232c47c86b70c9605fa3b5c0ff0fe51a763528353067a4b4c2b281c503990d761a483230b623ecc20c85070e7e192432586ef067a0d7406d846d25fe1dac2b7848f05fa0b722b4c2930b090d4e28386ef0aca0a4a0c3c3490ef249dc0c3835305d615a419e856500b115a63bc869d25d9061e2b4864b030d1b1e30e862305251a561a485270d2a1ddc325864911f2073431182f711d51a56194850b0de61be437788eb0aca17ee31188f887f311241fc40198652142ca5880188bef0bcc2acc2fb04fe01b2002ce1f000a05546494005800a156472385f70c2a3c5c01345f7862a057c6144559800a05540af8c930bee156467f85fb0d8e1a543a9cdef0e773b8479446c784e235922fdc15f02aa324c2ac8cff1c8a17542fd86951bde0b5436985f511b61aa63d5871a8d2b00540618f108bf7243c6b24559985217ec34a85591ba21aa4a508e2a8d53236415ec7dd05791a5623d8def1c8a3b8471e84f11ba20a5c2588e348bf730a46b289011c5517de0aa8c931b5211dc71542bda122131471a425384a60af22acc6ad1ec513c6a20806084671de4119419d864e085c120925706921d046bb819d051a192c32482cf09c6) (ReplayFast.packedGroup 6 0x71412d82c306f213942e240e38c961be407145fb8abe15842fd48f9a14207e48a0451b83ee07d486a90f5213a146c87b48f796f20d6c5b740af815e2c0a33ac675188123ae2e98b1c915f41d444143058a2a0c12456ce7d05b51306359837b1f56130422e939691530dec7d5901487871ac41e141b98372081a1e2c77907890f0e1e1833d0181228e3c087248bbf06ec2ef82068ff34ae48bc467b8d420a6c33d47778d420b0a3aed22523fa12648a8471f8ff23aca0c4c26304be16e40c443c78eba34921e1c6b10d421c7c3bb4065868e053c03284e7078e0f0c20a48979c4e18fc71d48939f4e0bec150467b8cf60b0a43bc34702560bec16087fc9073220c91d8749171520c6a8c8b96902b078ca0881d8901b453c24c91f880cb06e403245e18bc2179402c45c3a53e170c13144358da210d2402d23b0fba1ecc24947fd85f609fc3f0c33d04c11f26586855316411f161a3812b1f7e073415047bf8376178410347bb97ee2fbc1ad8be28f5314bc3d447b781621ece41194e716711ec679281e910fa1f441ea47a9a71e2c423bbc33d135d1dae12e8e9313f51d76696835b19751d4e9f092db04c51cee0dd923c8e4b0c5c82d45c384be499493185c30311107e20f8ff48e1b085c18f95228e1708749c246cf8ac6157c38546c38efa21d2343c5d51f25194e0a4801b02ce0d62301cbfb2a0e3012220cbc707db541c5bc437d86fa09b459d401b872e006c1f681df0a2e11040a4459187d2018c3ee923b092620dc6a38b38888305840b380110d36220c3ee859087db05241cb82bb02ce00441368aea838f30e461b9507182902c657283ed15b9006e0a48167038e0e5c00d86611735009e30b8026803705240e382bb072e058400d80b1072d0fb6567866715c502c6293816d016e004425883ed088202c43308ba681630c5428b94f7090602c2220c3330c0653e21f9c51725ca11043d841ef91fe04da00dc33329f203440f7801b07e5071e0a483970576071c0b380b703b7076c3298b05066a51a20e3c167038d076e32181da815f2c045758afb015e199a0e3c13b15ee2c14293816d02c200445818af90962144c1368c65179e071c630467584aa313a211c3150a2e53e4211942c8cc74b9471346059652199c5c1460381a22eba232c3330a2e53e429a942d01a2220c6118e2f14961f74a2f841a88772f3c12a8bde8627185c189843a87ff14fc30142798d0e119436782790ce906a61998517285a53e429a8053018a220c91d81a88293198c1ff815f02920e5c19985170cc219aca1694f90a6a014c062860511051a062f891e28c0b48ec7178a4b035320cc2db4149872e198c1ff815f0c0a05241cb41358cfe06a44e1807d021e063a048c091020a04d233fc8f71c11052628b853511061f7409d86611c3238c4166814904de33e2302c66104de09b467c86051abd19ae3308c228cc70aec1cb83ff02be198c5ea8c97062a19ac337c66f191519ae0f3856d04da09bc2158c59188e181c0568ec68cc70aec1cb813b1932168c0a4860384de311a2d1c26d18b115b62228c8c89c7111457c439782b6362c0b383968847106c3ee87e51106234c29b86691a8d0e5e59e815b80ba0aec0ad839702ce15b4301842309c6004428685a30262136444086c324722cfa2d1c50d1dc20cdc85b86c909f60584604442389c6168c09186030cc6059c211850d08c60cdc28a87391dc253e4a7d90b727e21b2421484fb1b25198e28a8c790b5212e4638869b18ea22c44408f0318d5180e0b38b528b47138c2d186030cc6059c2864663866e3b8485b86c909f6366c4ba8c088c0731e44ba8bd08b4737044ba8c0e89c7168c0b384e28b47059c2d186030a2e2d4459185a907ea2d12301c161181e1eb460645a398f2314c63d89750b5214545e883f518e10e5e0ad839700b9108e5a8937716910e5e3c0883082b70e5c15d85a30c0631b4a7a8daf1682057c6059503298e0c7c0ad87e9110636cc29b84231b45180e02e83970576168c6368b4102be302c4f582231112363c2d6c32f0a2e14d4a1694f9110604543ee85b700ea208a2d1c3970c0634fa1cbc05d05760e5c6d68c6d0a2e22a46d0869b110248e412785ad097250321cbc2bb00ba0e5c6368dad0a2e168c44b824e872f057c15d92dd254e01743fe8b5080bb0e5c0b3805d072e198c0b0850d09b2220c18b815b15a1198e02e84e389c62c8a2fcc5350bf2220a2b6c16715d910be2ea86d905aa1c6a1cbc3971b55106e02987bb026d0e5e15d805d072e31b428b853511061f7491d841b063e1d1c297879318160c5409c91ff248a021c6d286850a7e525c2618cc50be2363c2ea82d52381106e28b867e872f057c297816f072e31b21ffc50d254d0e5e28b8535110648ec1908747072e525c34287490d02185478a8da0872f145c29a88832476095444092391646502c286405d857601740b383ff16a2059c0c5841b0a2e14d4440923916a60e5c59f441b831615b40b084b102ce145c29a88830fba220491c849100222d4c19b9507216e36cc80f86c900a613ec6048d9513ce0f8c69e43ff98f231dc0c58c7b0a2a541c29a8c6b1102235427d86c924b631ca1f5c227105d0f8e18894e7011204dc01a876a80bb0aec2178c6d00ba36b20dac85909b101765a0815f0646145c0928dab1b4e302c26c88811106))) (q (ReplayFast.packedGroup 6 0x2fb43e88305002614d40ab8359029e07720c4c025005612e40098157001e0a8c3e881a106b20c1429a81dd099a4af40a78189035e08ba0c4c7330362078a0a7c52f0e4e12d45be947f10f207dc87b90e3093242a2027c83115b100ae012802b00261334024804f0d661ac41a3812b0bbe19ea027c72f041100ae01284b906b20c1401586b1034e1cb439787230a6a077440a887d0eba07c48e49143093246da026c52f0f1d00ae012800f09720c141ac84cd0e5a1c8c29a92bd1102235411787c8804b00940098157068e00ac15380fb0e0a0c140278e7d09861a9c15188ad033205340a7804d026614da0a7c1b9005105360fe8188809f1c14297878d06b20c1429a888111aa05c41f882a3099e0f4c0fe804f052618141f640fba8820be2026c70b010e2014441402b809a140473e8013004a00ac182815706b214bc246814d098614e407d80872892163c273862681f7220c3ee888111aa1ecc57380658aa62b52026c013004a00ac182852f009a021c26781f300ca037406f82db06de03ec26e84ed0cf250c46374065868e053c38584e509b6019410a41f3832e0812026c53511061f743db402b868e14a497b944109620be42f99403032e12dc98284a908e21af47fe8208804b01340158439004a004c0ab82a30fa207cc73e8501272e123c7d584e50b1d07ce182870506b214bc3c684cf0a6a22040ee88d502e20fc41e59411001e08ba026c02b004a004c0ab944105f212c421c82a31f560cb405887d1082e14d4303888324762e346a384408057009400981570a5e1e3401584b106b20c140f984b10e0a130c2808e7d1d9a123c272858f001e095a015c0250026055c297878d00560d641828537110223540b887050a5e133c02683d307e105c65e4855316ed00ae009802502ae0d1c29492f701be14bc3c684b70a720a8c44187d10fba48ec01581cf10fa07442df85c907e202342548c350a12397a015c88111aa2c545c68b1d24262c32012c01302ae009401584b1060a053621c8685098612344608535110620e43ee860720da1eca015c02508721a1400981570a5e1e34a01802b06b20c140b88535027e220c41c83650fba181c20b80b1010e1eca015c34725ee27ec25b802b0f5100960ab8013004a12c40a64257a57a08be0e781d10b7e1d740fb81f9219d05361ac852f0f1a05320f9c1dd0a6d0536382852f09861174026c04f243a21f4406402ba702078a012c01302ae14bc3c6802b009a500c2678347039e07444fd948f083e053c26d80248057055c009852f0f1a14bc25b85f108ba013490781f7237d004e191801304f64d740e287c4802700ac009814d017a1ab4153904104fa163c26d951507a24ac435682a720823aec17d827d0c5e07cc16d85ff06fd053601580130d5a0c8c2b7861d0bf6095c2d2827f0bbe0162009c02b02ae12e4009802f06b2144429b88830fba042a009c15700561ab425c8323068e04ac29782570a0e17ec820856f05f609fc13e85590ff2053416d84c10546004c3e88401099a1cc409988f0844f0a0c71241dd910223543e44171976a2dc4a838bb8827f1364231889c823b027486481f92371042e4238b7e813b07dc0fa90e8809b14e4021c88111aa2c74590918f161900ae0ab852f0f2200ac1ac8043009a1c14297802f08b64874027929f1019013619185070eae1a942fd87590c3a01640dd852f009a013c3df8132809f1c1490e91a1237e0acc1bc404d8d4a17ec30e80590f7e1172021c15700560d6428887050a5e1e44021802f08b602f490e910f0a6e220446a835912ee1f2413884348087055c015852f0f2221d4191873f068e04ac28385fb0eb21d5c352804d265e010c06e80df029a004c2028403009e0c1c1b08299008d013e12c81ce8087055c021404d82ae14bc3c883230a0e1d5c352875900560d643828875025601340a68013080246fc8a7921d056a0de2009c3230e7e09ac27b80131f9d01360ab852f0f220c8c2fd87590056010e3828359068e170c2ac852f0f223f3c00787530eba136444088d50f9209c42ea8d668057055c2978791027e0a2424885292882163c015809d03aa0a9c0cb86b7096e117409991bf226a453c879815901ee01340b8804f023a00fc3eb804325924afc3b6910f0216022439e41c784e22c3a04ec157068e4bdc297879106461cfc095809d005e116c05e904d2092443c2d389f7060e09d40ee842d038e14dc2c68ad51102180c1988227045e209a0eed1bf166e07747b489fb0b7e4874389920e83bb46fc8d08d7303ba2c322d3c2fb1efe247204ec34725ee14bc3c883230e7e04ac28385fb0eb21d5c30e81cd123a0c1c14c809d096e04ca04ec3472572124409f85a7117212dc22e809d226a453c87991f902b2483c1d8804e8b4f169c248826127c2411425b845d237e44d48a7918123412476297809704b21f440e784b70f52117401f8b1086ef10e41bb813286f32ddc3688b7a848b1d041a48d77063e02b4122830105e1091618f8217015a021438682450dc60de4014491986b637a248ac44d172d144e2898c5e921f18fc62f4697819a1a5a0f7c31503dd1e6e22685368b8b1eb46f445b58fd21fbc3ee88df28da308ca508c2e87cb304ca368d50813b16d40ac4085843a035c1f2809d01090de606c8558864b14443cd425b84f60d041918fbf064a) (q (ReplayFast.packedGroup 6 0x23c4409239049606e40e0ce4f14d602720dcc4b902ce145c29a88812472390446188891be506c628b85f8835f2c0c0b38c96834f0d6c57c41a19c9e1eb471741978836407a0c4cba706b62eda0b8c35b1c4d04f64448d50824306dc785411d8a2e14d444181250e6e0c5424185890845038e6308bcf18ce319418a8513090502be1258b71120a2db407f817f16f602763d6901f073a36ca04bcd6117fa47fc6b3408d991e31643338c9480cf4914a748bce809f37d427f840e809b0cbca17403d86761cfc13d94a9292e4fb41328f7f0d4a3c9402587fe806700cc0d080130a5e00f40b0806b0a16409c18182f305f609fc026879104561f2c20886b700da3f549dd804f04322052027c52f1faa275c464812107aa07da026cfd50c96192419e81cd283a0d7a01ec52f002605bc01e8ffd11722324019801306760c8c131826105f64eec7e740438c4237f201ec043007a14bc099845d0239010e0d080330a5e004c0b7803d031612dc19d83230f620d640f4845b09b217ec4408885034e23543d5800f277605c444986850baa545c1bc8716807b0684009803d29b6010c29a403d8a5e004c0b7818b0067004c0268033067614bc0cb878b06a100ce026833b0a5e004c0cb83510e8201340b0833b0a5e004c0cb81a1006612c426183590be200f44298f2510fa013c17d82c108ba04cc04e88f9236612648de404f89620d642888097098614bc1508f891f7e1a147fa83c108be298c244804e807b144429a8881110648e491d808c8067004c02681610a5e0cec0cb81a1027a02bc07184b7007a09fc133935908ba04cc0c4874300ce027443e87d111f246cc86491ab006646f20c4c7bb163e0f1c2e58b1c807b149c7bf8fcf0542003c95d803c827b3ff42f588b90ad61ff46a740af80260684026816106b2144429a88812472220c91d808d0a5e133c3d88439015e230c5bc8ad516ee17745b8408d8cea230c6788cb110662f9a026c1a1002614bc0b7804d011a3f7425884c3012e17c40f9408d8a5e05bc3c98197027a12dc2f881b9161e073c0e0871f10fa0774046851b053207e209ec52f0f2606bc0d881cf1ffa22e2026c52f002605bc3c981a106923bbc026945d1fba14f425884c3012e09fc0f88fd503121aec19e404d8a5e1e4c777804d038204f425b845d0266027209ec52f099e0e942978793039e21f40b7819703821c7c3e883d50a8a116c09e8f990606078c14c89f50a350136297816f0f26065c99785391102220c91c923b0cea2c3446183590a4e12dc3b985f10fea06e402641a1802614bc13d94a90682065c0d09416825f04bc41e41f99f9e500c00781d083ef1ea429c84891102235437b41f38e0a14bc3c681f119ea1c7c0e082990a3507c622c808c83c73f3c0d3937e83bb4fbc13f8f68837313d476641b18a5e1e341ac8705035e3c940e0887d03ee1d720d7c3591952077429a41a1a6ba0714a4b93ed1efe19dc001804b0585065e19092c6812f12347664025971218145c5401382aa009400980fb06da0a8c0a88097150a1fc41e2864911b903ee35083c2812f004c012852f01be12e451b8a85099a0d641d1825d026611742888f25040e2c4458f87bb091254643e88d78804b054401281570a5e004c1b6809704f64d7412e87930181025e29781570026009434f852b068e025c07d8197054e19dc3838efd0e75065e34f836d01be037416d836f115a11d49f7870705da3a5a07dc4b101f60a9c94784a3113d025e29781570026009434f81970546025c33b81a11d2e1c1a0d0c36d0ed614bc34f84b709621be42539381251e41142d0804d88ba01320cbc52f02ae004c012869f0a560d1c0cb89f51dfe14bc0ab8013004a0db43b5879303c62c3a0cbc01306da1dac2978157004a1a7c1a380fb0de61be40d0814f867a0922026c7a9119d00f694788a50d79009600987410646009401e829d054609fc35b833d10ee26ba01ec0130646053c012836d0a5e013401e414f84f60bfa026c32301be03740cb88ad06de133c3df87c4807b055c009832306da037c06e852b068e1dac01e86b71dfe3c94587403d8e820d1c0958cb505420d840d087fc804b0c8c1b683470d5605fc25884b701f602f42529455008e01340d0876b0be21ff43e286f90c961732009c151004a09ec745801326ba3e3494f8891099a1c8c11287290e4e1f440d740138026055c297878d004a09ec9ae81c511223a2c0a782a30fa206c438085630bd6009400981570a5e1e340a7827b1d160a8c9ae81c511221f440d887010ac6069c2b8929f060a525c18480250026055c297878d04f64d740e288910d923a2c01e862d0c9a0ddc45485391102220c46a87dd161e07040dc8bc927261d7a0e0d0cf03f247020dcc52f0f1a159409b81b90e2a478c910847f112d06e688081fb244506c6151827b26ba07147458891096e03ec25381a10bde06be04681898a5e04cc22e91bf23be453c89a921b01ee0dc20a7c27b26ba071474588910a5e19dc9e785ab096e12c412e9381251e166c0e0404d896212dc07d9455289100960128013007a055c009804c807b18c4297802f08b600ae0319214804b00ac0a782a7004a0fa400981570a5e13342628ebb07061e3c099845d243646fc89a914f23be03dc1b992930079053e012802b097213340c482a3034e157c1cd86cf2822) (ReplayFast.packedGroup 6 0xca02dc5170a6a22143d58883024a013c03b83230e7e0d2404b8d611ace016c6b181b308c6354413d869d292e3ebc6ae8f7f0d0a32cc09f85d505c21c5c41686c904b60b1a02dc07702fe013c6ae85170a6a220c3ee8d610122013c7b28d51065e50b428b8535110248e40a3805300ee05fc6ae844b1ac2221c42788830fba14bc6af80c7096e356c09a945508aa0d9c16a91aa809f004c027805b17aa013c009805b02ce2b2a02dc05b009e01dc4588013028231fc2d48093190505060d38013097232a429a8141110216a446a8c990aa632420a0c0931916059c57b405b809e01dc02d81b90282145429a88830fba20dc009834104f60c8c29781d702ce1e4464587590a0e187415c81c50589075e1a08121006506e603b804f0026016c0a08193037a541c0b38c7e832732540b38b008283004c64c811382ce2c1202dc1230026025c6478c950126322c0bf8c91064a136444088830fba539c2b68c8d011e022402d869d18fd016e4368af308c6260c36c93e5093e016c1c4811319121db422787b500d243c475790f30ece242421290ec8127112c245404f809e024c0a08167185e05763d68c2282832b9c3d68ada815f235491c92df02ba087c0dd81cd1969013e0498077009e02bc28b83f50282059c09e8e3a82832e0c2d48b9c827b1eb471340ff8f5a2e9a057c517049614d4440888324721f74a73946d011e02bc0b38e3b14a2407c07b809c815f2ee40198bb52a0e3ebc5b8404f80ee024c02783110a2e14d444187dd29ce51b441b808f01fe22c428b8535110248e44418125049602bc0b3813d0e720cdc2c4809c827b145c29a8881247237d446184b91c8502be05785a9171a242c04e40af974a245c04e404f8a2e14d444187dd28da03fca73808f110248e4049824b009e02bc0b38e4d14ca0272057cbc9125e0272027c5170a6a22040498077064602bc0b3813d0282013c13d83411d0a3ebc1388d048283145c29a888124720cbc46181d6827b059c28b8535110a1eac1258491027a050419583371bea0484a0b94971a0a1b2434281928283145c29a88830fba0c4409294f9285a014c1f181b914e504f628b853511061f74a3680ff29ce023c44088d5065e463ca7c942d14e60e7422281af096e385a057c5170a6a220446a8033015e0d640d98fe71f5e2dea057c5170a6a220c3ee94e7011e20dca3688812472092c09e8faf015d04f628b853511061f74a3680ff29ce023c44088d5065e463ca7c942d127a0e7422281af1175024e03b8097028230940a08077034e145c29a88830fba04f40b38c2b0126309c0d98c131f5e07061388be88127059c4aa85170a6a220c42a824b1eca05fc6098c21065e53e4a16810f012612dc60f40938c320fe415f83d90125050603b81410381069e1a481a6838307040b385170a6a220c3ee88371c3605fc34e8e33009a37aa0e0c097170505061a480770282069e3bc86ad11ae0f1464084db0eea507419e41418a2e14d444187dd110248e403b81a702ce07040a094371c7e1a744618df08283220c3ee946d01fe539c044808f106e22143d5888110da059c1a4832303e60cbc0fb812505c6145c1448167065e07e423193f10d3a289c6f48445028250ec08b81ef0ede1db41d2844f104a1ed4034827105b243220fcce1d0d3a37b20f9c8812472145c0a388830fba539c0438837110a1eac0b383490646075c0d981f703e607ba0fbcde7292e50f47d786850d92064c67b41f381861e5a0f7c52f099d075e44092390a2e05140a380530186220c3ee946d01fe539c0478087106e092c70e8a57073a0f8c22281af0f2e383a0e0c8830fba51b407f94e7011e20dc4409239034e059c28b824b1eca05fc7108de7148a0cbc0a28147073a11140d784b70cfd06c61388cf6835f220c3ee94e7011e51b407f8089038209c41ed41a78a2e069c3ee88be834f0d2441b813d0ef21ab446b8187078a320415184db16fe167c0eb413d812e042c5c4817f0d3a0d640d98b68812f1df439240778026069c04b8c610026319c2898013179e0c540918971090654c46328c5f24661114440888308564a5c43687dd2476183c30481370272019c08280ff08fa1a2c25c857718c601dc1c68099093a1f0425d877b0c7a10da04bc1a7027a06bc18a80970a2e069c12581f302ce35ac4e18d6111fe07bca7b8139020a06c20f9c1a7012e07c628b8b3b2a060cdca438b2e836303fc04e4097834e025c09ecacf02ce2ff204bc1af062a145c0d38535110648ec92986850362059c04b89c30b5a04f20d8c8f3165216b444c8b26835f069c59c81671ad1069e00981b1035e069c0b381e986b632320d7c1b1002606ba0eec8830fba48ec508874e83731ce42c441418282109c24e41b18a2e14d4441923b036206e42498167185906e60d885170a6a220c3ee888110da48e412594e728da023c04481b9176e24d407f8b8b062e02745e588a300662f1c0ea886516f20cbc28e942d29f20d641ce83db088a070425b8b968383220c3ee8887114e213c2e983bd14220fba0dcc1671c72059c28b853511061f74a73808f28da220491c824b01fe06e40e081670a5e1e4c7258e2f03ba39040d98df31f5e078e1388d0283bb11140b385170a6a220c3ee8887114e4ebc31b84b71c2a174c508866c8373145c29a88830fba51b407f816729ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1c3ca7441938512004c0ad810b00fe009423c84648217059c14480130ca6144429a88832476056c19994f901a20c5c012816100fe11e408594970d0a064ca748bae83272ce456788f30845042e199942d02322de40468905084501fe14480250216057c03f82ad0026056c19984790ca6144424894f90a6a50b406288811106046491c87dd0326304c1f294e7011e06e20c9c025055a00f2085c02500fe0a240098653009a0ab45b4407f82ce0a2401286c3055a004c0ad8653066650b408c813b16f5009614480130ca6144415d8193021601fc14480130576194c28880250326042c0b08bd917ba2f3c3338bde8327009414480130576042c0c981dd02be2f520eec19302160a2400982bb15e5064e14480130ca60aec085802502b605845ee84d91102235476f818b17c1042e1448013004a064c0af810b0cd6056a0c9c2890026056c085833329f203445c04135866650b408c8b688217059c144801302b600940b080e3866653e40688ada811b0ccca16811915a901fe0468c96804b0a2400982bb00fe056c2d18167004901fe144807f015f004c048c26d02b501fe14480250026056c19994f901a2059c6af406d90da1444231849b089602443b687b51042210c13784df05b201f4279403d8512004c329815b066650b408c94f901a23552012c1310512004c3298511057600f4012806d06222c0457d8483160501b614480130576038a012c03d0512004c329851102b601b413d8025062e223a036c33309b250b4441811924762de45b891ff16ed00f6098828900260aec297816f007a0a2400986530922102c27d818b0b924f3c2c3403d8512004c329815b007a09b4144801305762baa01ec333285e53e40688b6e80670ccc03f4013807a1314019803d002602bc0b3815f18b22f54188806d192e12c464881dd09b101b60b381930a5e0ab42588c7f19221b6426c888500da130c3d593f70e963222057c033002602bc5798161159502be0858033002602bc1ac81350377136458192e1110504d6019801315d502be019803d00260ab409a888111aa064c5788af3231e1b0c5824033807a1314019404380863902027d2390ab500ce28b8535007a00cc0b3815f009e042c0dd827b055a0d040578883247609540f140af8a5e1e4c28b8cb3015e2ff46b48d631dde0c5426c8873110635742d9843d05361c7a0ebcc13009a309a0ddc03302ce00f40858141009e057c28b8535110248e40dd8c131186309a0ddc8830fba220491c851708f20a241888139026e023c04481b9065e09c467141b9828e051402980f7021a1f343c18a270232295a027c03d0066057c0b3852f021601b4027819984f606dc8ce94a9275600a406b821d080d013e28b81410a6a220c027923b04aa390408c8df2828335440268d6280db059c35c8875203216c415382a3196a1e44179827f04fa066419e806d06ba1da2085c4b10079013e28b8881110648e491d8145065e37cc60988331aa100ce01e84c5007a00cc09a4043809a37ca019c881021648e401e80330282013c0b0804309620d6446189191be5042e91c803d00660504085804f8642013c00193ec8283050409a803c82ff13641ac414180663ebc0a088812472220c021803d02fe230c0d3c4b106b105fe91d817f10662de20bfc2551835050601980430a5e2ca418b8725028221943c54141910248e401e810b89620d644618b26808700f4262803d006616c435c8cb500863ab4a2e82f302c2406443a80130a5e1e440f28fd4808700f4009852f00864ddc0b74043807a04d4019803d0d720a8c65a85b105e609fc0cc84b106b20ab480c88812472230c021861d00b206ec1348b7b0d862da2021c03d09620d6444092391186220c3ee86b9196a16c417982ad00861b0c0854043a5be010a09ac5390243130c09940bb990e32ac2a98ca6809f0c8413d919d025e52a474d8028807b013c01e80130103057c0b08af2809f00f40af804e80ef35446ae80bb1ac5013e01e804f00ee058425c835902820d243a08321025209ec1cf94971efe1dda03bc03d0a5e004c027808102420d6409a816109b2220444192392476230c03b911711ed04d601e835902c235ac19b90b71dc21b24a0b8d50824312e402740818a163e7c03590412a2a020425c852d04d501fea168119164d013e01e815f026a0484027803d02be05841ac807f0283145c0a0853480ff057c03f4141910248e4a02407f8d3a01fa090c03d02820484027803d00d6057c0b08695010e145c29a888310aa2dfc30c84a08283057c09ac517007a05840124121807a057c0b08b28812f215c725407784aa393a027c03d02be00cc0b0815f171a3ebc5b49507171100f601e8013009e04846348077012e3162090c04f007a01dc09080131162315c198890f29f5048628a8013009e00f403b832318ca14d4a83888518ae1eaca4b868506820484a0b8687188102be6b38d6b1ac6016e19b82f4807b013c03b803d00b6069c3708c0680b7013c01e807700b6301c04b8bfc80b7013c19b90b710ba180a01ec517009e01dc29a8881247200f435681a71162410465a82f325be356446184b91b0100f603b804f0a2e14d4440805b026a00f4a628077009e016c28b85351102059c19d8033015e2cea01ec32304f60d040908e85197e00f46b541359ace361c0b3833b015e) (q (ReplayFast.packedGroup 6 0x1fc01582af2a4e30b425881d70d460704040c3490d3100ae15780070055019e003807f0102019c63680070b45019e0038c59002631f40f48c9700ce036c44287ab026a130c6444135896232440c38c95026a31fc13886a30f4e311a033c007191a326403384c5192a1b442588c9083b7115407a41d38f7a369a0ddc6611c4d06be1cb86611b9504863d68dd681bf1e8c47a8e0a81072ff406f8c1080ff01fc00380130102145c29a88830fba020c089c1131ac242446a14113906e51b470d81071b91020e03f80070102020c046c5691815020e03f8bfd04e22fa46128c2317fa308430c85170a6a220c42a87dd07b20fe433f84b7238a075a040cbd518b2024c645407f8102001c00980830a2e14d4440888324721f7403f808d2122044c3318da48227004c00380810106145c29a88830fba01fc04690912476358412a8e391f4603f43ef8089061a061c71384451c6e00d452885170a6a2234092827119f647146f5827705a6196419783db1d420faa046c5170a6a220491c8013011a145c29a88830fba004c6a194e70a66372c22285170a6a220c91d82551baa061c6e98a071b9a113c6e380dd238a370c32c832f035e53e206ec27119ad01fe00980070106145c29a8881247201fc60592e5184501fe00980070102020c28b8535110648ec5fe807f1822061c15780dd096e113c0eb91c501bf4f545f440dd982230946158693110a1eac44187dd0f46174c38e871705ae0b4c36480dd17d1020e63e80830fba220c06d40dda9ba304a06dc1e70ada14c2040c081000e004c06d94f50a6a220444192390fba20d40418739024a0cdc157830d1f461f7c0ba803501fa04ec04e40db802602042228dca815f358467d8183048502361cb92e51b9500ae29c888111aa00aa041cbd52122323a040c007002614e4440888311aa1f7404185391102235400380130101020e01588352122323c44b94c6810331f46eb94a11b95011e0268dc2805f4efc1a092ad005100ae6178c2329422f52003c157000d00261668e18800f001c004808d02aa130c262852f08ae00bc318879300550026004808d0a06044c0a884b1098a130c1b6800702aa037c1d18081008e030437785c10c92097417587650c5e0f244fa4047811a0554089800706da130c262852b02a212c406f83a3010200bc06e85030a5e115c3a0812b25f2011c24384f707ce15842ff854303a5011e04684b1098a4be4089836d01be0e8c0038155005e02f429784c308ae14e444187dd0106448c37d82db008e02bc06d859903a5036e00985432a260692057c013297606dc375408393ea076c33f4081805e140c29784570a561d0409589af04ba238404185f109ee14e4243888309121f7433f400782ae02340a884b102aa02340908006801305549534007822602bc004800702aa0d6400981550a22023429784c3098a14c422e80d30f26220c04091bf23f22e043f58389172d02be0038113079e0234297934e800f05540468121011a044c0aa81bb254e002400385010a561d0429784c308ba02bc0ee82f70df6232ca2680db201107764fa81db16f902be095837b090e0b74246858f015e15ba0edc03f0a8612220ddc155254e044c4d7815506da14bc04680070c960974261845d0dd61d0c5874113811a055408981a681a714445698ae301a62b920dccba507ea2cea0c9d511159d044e0ab815502262e340adcb8917021b44033413585a61b643a54113898a0232085cda11b46025439040af85d611ba046c15102aa042c0aa8113011a02bc08d815709722e2208dd0910fba220c268852482270554009835909b2220c3ee81570731042e0ab8b82815f055c0098b568123055c5c6408d82aa055c56b4081802600cc01e92a080cf111431f86da807b11145ae403396ca20cc59240258662154c08d863f1c51004e1448013004a00cc15d803c804b059c18b8025264e00cc14480130576076c0ad403d8b46056a019c03301020a2401e832100ce004c0ad83330ca61444a1685350232220c91d815f037100ce046803d0512004c0ad80250ca622240af8032811b0a2401e801302b6194c28885351102057c0708b3a8103058401e407f84aa30b201ec28900260244012803d111200f403f80670512004c32985110a6a220c440827b1ad22ff46b583570d5d01fe03382890026194c26c8339062e09ec44088831d0a36243578c0680cf009414480130ca6056c033816102be22c409a406780ce0a2405740678512004c32985110a6a220491c8067004a22c4450406782ce019c01285a90512004c0ad8653270e144429a88830fba0ccca16811916da20dc0464067804a16a4144801302b62cb40c5837c804b0a2400982bb00fe0204012828900260aec085807f0ca61364441923b00ce095464b406782ce0a2400986530576042c03f84d9110648ec21d828900260aec085807f0ca606ec012c28900260aec085807f0ca6319c5e784d9110648ec033868500fe042c14480130576319c3298c6509b2220c91d8d470c0e0c543ee8139010e221c42780250ba23174261901518b60d9422685d307760e2462f410b851201fc00982bb02b6168c1448013057601fc01282ad0ca6144429a888111aa200c361811280ff042c03f82890026056c19986530a2214d4a168883023248ec0c9832102be2ca40dccb8b16d2) (ReplayFast.packedGroup 6 0xcdc0468333021620dc0fd84b11c3a130c10340299b9202546a14017802e001c0f380390026020c057803b01ae14dc01488831ad248ec0fc40d789860792014c0170072004c04180af007600a4076800703ce549c0f981e2815f424496687dd008a38ba041cd431b960d6c6ea403b9c7205c46b04017810600e4009801703ca111406b8dcb0236133471640178a0e00a4076800703ce00e401580c30026500429b832b05be0cbc19988830fba04e404380d9089e130c06e80170076350a00bc44f212237ac05781b72a261bd400b85e50fc100ee01c802b0186500416f800703ce14dc44187dd0272022409b8035028603dc043888105c6004c5038dcb1b9a00ec25b8dce8077048c009811712121dbc1eb87fb082a0d943e1813f02b209c401d40dd872e42446d240d981da00e401580c328020b7c00381e70a6e220c3ee8139010e22143d58887109e0ccc014801301b2350c69f90910282358206cc0ed0072001c0f38537110248e4014801301b2131406e81dd0381037606e81ae81b303b401c802b0186500416f800703ce14dc44187dd0272021c199832f0052004c06c90911b4a37ac0c380f1015e06dc21f94dc81b3030ca00832f035e370c0c3819503dd00a60768029040a2e02014c0ed007200ac061801301b600a40f284451abe38c46d985b5020e035e2618e26805303b400381e70056030c009852f280214dc19b832f0666220c6fa8daf0fba035c06c88352246131426180290f220dec25880c328020cdc70b83331b5e036495e80f106c503b600381e7007200ac061801318fa260c62c856d191a14dc4408883110e21b43ee884f112a539ca36808f011203f42618c89098a12c464a8c910ba60e2442d83bd09aa09c43f9849c807300e4041c00725b900e6015800717aa00e40418c210896145c09280c318460f6434d940102862204171832f252e20a460988ef0a9e125431b86ff184d020e61080c3185e0cdc2ed8c22807300ac5fe800717aa087461785170186004c157952704da30b460585070106087c0db951301da03c40ff81810f861664210841500721b1c27392e6843f304c1979400810703c4041421d818648dc61142198402319210acc1b294a3062015c0070a5e00ac0b74209823611ca102c7ad171907a67178dad07e63852046c2271c4a1954718407f9b5e385c1f98e3080cf0cd4323402b80fe00ac033808d03d2357469f84771abd07de12885d307ee0eec24c838b0f2a1c5a0f4c51707ea09b46d041e384da36b203fc3e90056019c046807f0a2e14d444187dd0026270c6a18d3f0fbe3e8c199803529f250b406284d280ff019c046807f0056004c26181af098a070628b8535110248e40e084b103a5070613681c10a2e14d444187dd28da03f40f294e7011200d4443884f13d6367c6d185d3022e07a40f141c19b5606c63308e2c8127145c29a813b03b50236015808c80ef076c3cd402b83ee070401580670a2e14d444187dd00fe004c0498d5d1a861c246b48077286e12c46b180090a2e14d444187dd0026350c3ef808b1f4603f4081844b138622143d58887114e092c08b87890ede204c13981358baa0b5c38d871d0daa18e43ca860b0cd901de2a384af00ed024e28b8535110248e40498dc9040a379c2588e1d0126145c29a88812472220c91d82551c4607ec1428e19040e04d40d84207822e024c71085170a6a220c3ee946d01fa2914a738089011e221c4278e0903c6174c0f4c38903d1081646184b11c3907ee2a384af1c3a230c6f341f7838200ac03385170a6a22143d58887109e220c91d87dd00fe004c0fb8d430fbe021c0a08d6903f349442628d668283130c6ad8d5f088a004c6a18501069213142588d670282358c2e986a307120eec040836519660b5c3a5871d0d921a1480a93e9091e188c19e894883ef070401580670a2e14d4441923b00fe004c12a81dd03e707cc2588e4083e7145c29a88830fba51b491d8255002607746ea80fd14d638bca7384c31c2a0794044808f110e213c1c48117098a392c0f185d303d307540c783bc83bb145c29a84c303ca220491c84c5096203740ee8e0f1c52295c71f85d303d237b4351808104e233f20f4c5170a6a220c3ee946d01fa539c044808f110a1eac44388a7065e1964169940100a6091c38d87890ede1a4434486d70c721dfc306866c83cb11342228e0a83bb145c29a88830fba51b407e84c529ce130c044808f03ba1a8c04081e304e233e20f1c5170a6a220c3ee946d01fa539c044808f110e213c0f1811703ca09c467a41e58712174c1de8271133e063a0f1c2711a01077628b8535110248e44618887109e37c46f48de511d2289c2e983bd04e2063c08bc0cd022e50ea06ec4b11b9e230c6e186a3010203720edc8812472407c44187dd062251b4a73808f03b5070603f8067038200aa0edc0f70139070628b853511061f74440824b0026036c0e0830d0fbe3e8c08180fd013a35aa0e0c01301b6145c29a88830fba2204125831128da539c01a80fd098a02740e084b11c85070672685170a6a220440d857b0382048204ed239024a1ce419b81750139070613891c51a0904862e28df481b704846e5402b97fa019c03f802b1842145c34d888310aa186461183fd010e130c06d4135880e06dca89821f0dea178206dc52f03b500ae5fe80670a2e))) (q (ReplayFast.packedGroup 6 0x1eb45c8406b8266549a02ac0710066145c041831101b2002400c8161002614bc0588055126a2d9407f8bc707ea24542e9833f174614dc03585011106221c08180fd100a213c4538087011201dc0ea810b06ca53c4303907d0cda123c235826d0c6e1184272835916a2131c967869916f101de06c80b100aa09c458f40558012062c004803301b2020c18e809300aa416c0934055810600cc28b80d900ee14d444187dd29ce02240438887114e213c00980090032041c02a831100d603f408181d5089a174c04981b9127a042c1b28109024f09b45a9410b87c20efa084c009069a006418e84190a0614bca7886070ea21874336848f08d618dc230846d06b2131c02c8b7b037e489a03bcbc9016a01da02ac503063a145c0b083f5089a2d6c085841902f21afc3be848d00aa00fa083c0190a06002418e8033010603640b080130be252cc0838127021205e402a813302b2483c0c188ea821317c4019808301b2042203bc51700ee2f22093c77d0213049c08480931641049e1388b1c820f17c45858b630bb2113408581790efa015490740ff8066020c28b80d9122a14dc44088d5000e2f2c0b981da81070364004816115b201c400480d902c22b64004808301b200cc0b08007016203fc572818b089a14e444088d50a2e058457394a10aae463c2e39241182d03fe0b08ae280e300cc28b8070810700240b0808304e22faa041c0d9001200640b08013010602c42f880ff020e2b34084c1830bb20b5c8b3410784e22fd207fc52f0f8652ec0d186c1034a44dc007855f202a12c41d08a6308be1222058c4c50031020e06c800902c2004c56940338032130c01980d9000e2bd406c8007089a195c581403380120c74019877d01b2001c82d826d15d900ce06c800715ea00cc07f80828067001c004801901b22bd42269377160214e407f888111aa2c148c78af1006615fc05840ff8a2a2c12058c00701b22c1409d8aec80670364003827115d1006600c803301b22cc2019c0b1006502de92e84f8806700cc00c8009016e059c0838ace816f00240098167164900ce00c80070012059c57540198012058400980070012036400c803315f62b7428b83f5173a03fc5dc8189176a2d7c18e85070efa05ec1ac887127e62dc2019c00902c200ca058c161001100ce00c80d90312006406c800715f62b7401984cd172500ce28b83f5173a024c5dc818716920fcc5d340198012058400c80328143544c05094dc803300240b080d9003202dc004831d020e02c43be905b2a2102c628b80b10a69041e84887dd1106078205bc009063a004c085877d0211006600c80d9000e004c05b4019899a0062058c881110623543ee909115ce528456d40198012058400c803380660364003801301620c440938517020e2d8c2418b64824f082457740b1800e2b2c28b80b08033036400c8013000e2b6457a8b590622041e083806a8227060c16b916c8033002401980d9000e004c29781ef02260cfc3be817b0a4e141c3b9845f14c602f4364910f12ee509c28b8531110a1eac00c86930c9d006600c8ad2822752e405b8535110622143ee87ab021642445738ae32a0e04ec2e98ad515a2200492082d71599042e5b3809315a502de5778b0102362b2a019c00902c200ca041c07116050066577801916b500ce00480d9000e00cc185810b010602dc08994b90a6a220c91d84928227041c966806b1605020e085803301b20d6404184d911061f748488ae48217002401980d9000e12e40c58ca90a6a220c3ee909100120c743c283510676064a019c0d90012001c009810b006602dc5698aef01262d9a019c01306b21364441923b00662b4a085c009063a1e14084c351067609b41cb40d982ce0022035c517115e14d2023d2df27e9006628b83f48013036400c8009008e001c57985170a6a220c91d862b00d6021c28b85351106215430c810882031a4c2338101090904261fe8b8081db1c5c9b993e481431b24a6840958d264dd203dc5110a2e324200cc019008e2dfa034d117118d006606c8007008e00640f08af28033011c04a88812472001c5798883247609545c580ed171200642588b830026242c5ab85271702027c0348b690dfa53740e34069888a1a4c1858517110a1eac4418817110248e442c832f05a6196413c814726121c6408a810f018e1b2436b92e7030a18dc108860d07ba049a00cc04706b2220c91d888124720254004800700262bcc5ab825511862e2c5b48019065201a420c912300d602849538353277d01a64409239110648ec12a8b8b01da2e241ac8b8300d6021c4418867124204040848693027e242c44287ab111a0fa42978b81088a045c085807b0f0e01a441f840d101e056203dc0c7041e0f7c03d40698f0e1db441f87b52646203c03486132161042e1d285d308ba4e7440040ed830e027a06cc0471651035e2618b7c812b011c5c68007116d023622685388107207c26c404782be002201dc0471b9d00e67278e3b259a375a015ce3b02363932014cdd7066e53e200bc337066636ba004c039024600ac06180070026079c0768017050a500429b814305c6220444192970fba0024089803b106e00a43e9403b9aba0f6447784b1101612546b14029802600e400b80ed0056030c142940105be001c0f3853711061f7409c80290226002442a88812472) (q (ReplayFast.packedGroup 6 0x462c2f884591c8202361c491fc8107017c00d80710692001c10b832700ae02940418dc3065e53e401d80c30e5623f4a51825f27221072041c007064e085c01180b90a5e115422680010a2e14d444388a711061f741a487df010e495c11f86070ba619b431b94a30ace21ec92a848880e3059c003801b02aa00040418071089a325c29c80cd1105020e0aa8071192e15f4646407180be001c00d8155042e14bc19380570046113422a80b90ba601c436285750bd2244424440718be24fdc8dc401b82ce020c00d80711b55020e00d80b480e30fcc716401b800201c414481490036015426c88830fba020c0468333023a07a2046c00702aa000464b8823010e0ffa041c52f010601341f98de9055a133a041c00702aa32342e9844d09b2221c4538881252e0c7c321826f0cda241c6238607191603cc3ac407180020554041808d00e20e5c50381a91ba901c60388000811b0234441923b18fa494464b4083810606bc000844d0a2e14d444187dd1f461f7c01a811b110a1eac44388a7109e220491c803301920fcc1998a4b1c4e53e4a1684b100ea032c25d81d30f121f0404c821303ed032628b853511061f747d180fd0fbe00d404388850f56221c4278881252e48e400389eb1b4603742e984b103a60e2408b83bb077a0d940648da10c52461493d868507ae1e7c2198075031d032607e8035110a1eac44388a701161e2409a818e812f124408f408382aa0004636898318fa046c22685d3191e14e425888811106221c6468c91252e1f74427864307121f7c7d1826f01060ef401a80fd0192033c0c740718a2e14d4441923b24a207a202fc16700be385c02f815519121eb4705406b82aa322202fc16700be3934297879100be001c0358001026200cc22685d301c214e44408883110a48e43ee87ab00e237d432c88c3048e29cc7218685012e16b47274097842e0c9c01180b91c4a1d5c28188351c7613c41b3868080e301ac003805f089a14e4441923b1102174c2978791009211ec03885f1012e41948ac8dd681c3055464c405f82ce017a06cc5150549011e28a804680bf1454035805f089a14dc44088d5016a528446a80071cf221aa05ac1551929017e28a800700d60554000844d0ba6017c29888811106235491d80b5012e036419b8e79294204746ff40d981b2001a05ac05f0a5e1e4400380710242055463f4071842e008c23d810880d7059c038806b000205546d78e4f14e606a464c407180d601c405a8daa80e314540008535110201c40aa839701c2040a038c5150a6a220c91d925106ea36b2035c0711c9a001c2978791072201c40358327000204c429c8883110e1f7445381551b5e389464c801728020944303928d0eaa140c34288351c7600ac0a48367027d042622a80c78be2483a038c0070a5e1e441c88001018e0554083807109c20e5a038c5150a6e220c3ee8881061a32543ef8fa3006a03f40384107888e0ea2063c5150002055429a888111061f740818017285a53e4063813b072d031e46a85f5298e48e428a873902460c3408d87df1f4605d403a803501fa10c4063839c820704ec63640ff800e085c00092df05d203e68428e4a81b3325c066ce7318f9031e21480cd018e20a43c384970ce611a204bc00124a2393c0038155012e39e464b40bd9c4a0fec71d40b1888e14c41b3853a8003059c0af8001016230b46119233110648ec3a694a51856131461240b181620004144815517aa001c05e866b181502f61938517042e0d2402b802303ae23f461182af1826308439583d910560cbc4409401252e0e1a000c15517aa145c0038c11063e02c405e8c2108961a6c44088832472215491d80d9185a54c430a82df0e92500434280c3000200fc46194971825000618f82172946000461182cf07fa021c37140d9817a30846088007014a0e5c23b8c22817b304400382450cd60e5a058cc2f02aa05745ea40a58e820d2402e8d77033a1e6430386250bee0004921409d889a15e2049c5990299020e28c857280fb0c5c132406b8896104a02ec0a50e19006e248801a80ab0a2402e4033844600ca01fc2890ca5006607c82868013112403e4007800e00cc004816101b200645758517007e1a6c2c88882807f00cc02a80d91659006600c8503001201ac0bd80d906b2006426180550a5e036422b80090032058405e831d0a0601ac3be928d02f213ac35f86b5067e05ec041851726ee1cfc01981330c5e0f4426c910f0bfa18041cd8881091a44d487992190ee20c1c8fc9297237e00fc01a82c1285616bc6b68d6f23421f9c455406b80d6020e004805502c2001c0198c5d18be20ac44187dd02ce512a035c0d9006607c202ac05501b2006401984c31655015606c8019034e015405880d9000e00cc009808301261364443884f110648ec3ee83a5002614bc226845d16720c54a1488230c0e021c20b842106ca0c6c035409398aa0864633408381620364003803301060064004831d0832036422683a50a5e117405885010d7e1df4246803e8107113426c888111aa020c59d87ad029635f2041cc5f18d20e546324077a1020d52038c4e1013901ae6a48d4d071218ca02ac0330012058406c8ace80670064261801901b2015404180330012145c1fa8b8f00e22e6403b806b172d01de280817b0efa2e441ac8661009a2d0c3518b6a80e3) (ReplayFast.packedGroup 6 0x1fc010802b83ca14da010c881110623543ee94c70c82037200ac015004100a671c89531ba9008600585170002001c1b485371102220c91c87dd002e03749728e191c16389c1b389531b960c7c01f88c3027e1c3c6f4401b9b6a1fa200ac4cd0005002e00180010262001c005821702aa15b40f38015015a008c64b85370856220c30387dd2826131444a401582aa079c0008c8b0036001c00581551916079c646856d000608cc64c863f0a6e02ac4408c7f252e1bc400a4017898a000a005c0030002002c0aa856d03ce005c01084cd191100860038a2f192e1314647809d0a62194463e401782aa079c0008c8b002e006e0108c96802f002c0aa856d0006001c29783270ef200dc2668c8f1916115464485512745002e0aa856d18da138464c400382ce00ac0148007002e006c000800b00060914261803a800700ac01480610a2e000400380171cc214dc4418003063e03e2001c02900c2000c01585171c42374c3848044800700ac01480610a2e005c00380031c42374c3848e4a801700ac014800100c2001c00b801b001602b422784c301ea030c01d8003010653e201dcdd3015e38da005c02b0052018428b8001002e38847258e2d1c9a002c41580ff110500ae0b38007002e085c011802900c2145c000801b005600ec0528e610a6e220444192390fba130c0218dc5118612dc6ee4043a12238da01dc02b000e005c10b80230052018404185171cc214dc44088d51c9a521c716402b800e005c10b80230052018402b83411cc20364726402982ce018428b8001000e005c00d8029005600ec02f831f048a0a1429b8883210a010a02fc0290a5e1e4c01d80610a2e000400d8045062a120c02f844f098618d445e8e27088a486a02fc517050a14dc441923b24a2351c30a8dc8808b018400d8043896e010a01dc017000e00a403085170002006c297847b00061e4c2618635117a440429a91c7110607d491d92451a0500ae003802b063e00a400080170076393c0228e30805700a401580610002006c090804d007600e42568e42807701840158121065e001c369883b0812030c21c8703050900ae014800100c2001c00b821700360d0400184c3008e00e2014c061000e005c00d8029014a015c01584b7007500ae00080610a2e005c00380290036085c01182850a6e221c4538883102e1f74440881b00ae0d24193830d02361f7c0438301047e495c17881810c0e09d4015832f05a652d4a0080c32946097c31b81ad1f6e19b2015c4c31bd500a60038017042e008c01480610a2e006c142853711022354090804d231e12dc7214029805601840038017025a0054061802880570004030811b00be04f4015406182ce02d4003801702aa00040308c7d00d6325c18a806d048a19ba036c007002e05540358c9700c231f418f8001193201b463f918f210a2362036c15508f6311c0c680ea80d7001c00b815500c231f4052812d29ea3264a828c7e80070c7c10b80eb00060b440a9405f8986006a02ad3af0c9205f200bc16700be005c03581b100a901ae00b8dd300be005c0d88001002e006c6dc923311061f7484884c31b75017e0b380b5002f059c02f806b072e005c036803f035d01b61998001023a53e40688e2f00020ccca7c80d11b96136444287ab110e213c44187dd285a044406280cb110201340038a4b1bd20d14156943d03761b2414f806d0436008c70c405f82ce055400d800100e2079c2b68c970bba017a038c01b00d60e5c00381550002048c1938c7d191a079c2b6803f0c8648cc44188870986219c4538c8f04de118c623888b1ec603cc2e78685072219b424082e1191501ae0b3806b00e2006c000811b098606ea038c1670036000408d84c31b4901ae0b380618002046c0aa801b00bf130c647401782ce017c00b8061007e036a00bc05f002e36bc3308e30802f017c03880010a5e1e44003801700d60e44142886f0c82093a038c06100bf01c40aa805e80e301c4000815518da326464b80b724a101c604680e1066a01c2046c52f0f22001c1c887b9050a14dc44088d501c21d8c320807182aa31b2035c06b003e292c03b8e2e80d727ac03b8dac80c3005c17a94f91b5e0344718405f872e326463e833505ea00fa00dc001000e006c030806b1cae017c72f92331106421418c8e1280d7006c030805f00d50116842804480d7059c003800100d638547058dc724660c7c36f406b8002385470588ed24a1017e02f801b00c201c4003800100ae02940b3813101be3794026806a80e30554489406182ce018400d8d9f0cc2382a035c4b11c1d01860b3806b0037059c000807100c200cc046801b010638b45328e4b1be2113491986590d2e500200dc06100e202340418001000e006c0aa805f0fc6085c29780a50046041c22a85352802220c06187dd01ea021c3ef8dd2811b001c00d805f00c214bc02b847b0f26462c22c85f10a5e1e4c7168d011c7e175c0464083865e37c2038c167016a01860b3807100be006c1a4800700920004019852f01061e4c05c80c9089a174c06682451aee115403080c6819b375450385ad1b85032600d852f01061e4c003847b0be211342e9920f01e2470406a81f521f102e602f801b00e214bc04187930002145c29a88850f56220c91d8349000e49442e980b91be6010c169852729b21c6a05cce2f08f6)))) (q (q (ReplayFast.packedGroup 6 0xf400c8515007f14d444088d50aa62da201ec00b002a00ac0038019064e085c01e84d911061f743ef8087007e13140ad8018807b00ac00c8015007a4ddc0ab803315c6016c565403d80662b5a00ac02b007a000400c804326ee00540ab8b04807b002c01e800700320c9c10b84d911061f743ef8087008600fe93c845106021b8c30f828100b2071425e954f059500f6019800115cd00ee01992dc8057002c0158033007e0d64288853511061f7401d8007042e220446a85532476000401e833b009a0c6410a92df210a014e0ab80ba807b00cc01e404d8fba00ec019804c807700cc000803b101100ae019802b0a2a14d444187dd00a600f418e800b06764ad40058007042e145429a888106764b7c0ab81bc80a700ac02280330056145429a88830fba2204026c00b02ae445c05940458066145402b8534805700cc01580188067000c0b0802902c2054445b402980022e3200cc00700061432005c00b02ae000c5a08033003200a400582bb000601145c0806701ad0116001800700be1432021c00100062e3201dc00100061d1c11b402b80022ee4573802b212100ce0ab800a805300040018091001500660a8800b800600cc005800129722bb45828557036a237a005c00b00020932005c13b000219845d840018e8200a400c8013069235dc021800b0002004410b831f0a5e00ec095852b13ee011402680fb0ce101363c9869f018227d40e44045803200a40098217063e0d2401d812b13ee1d046bb8043001618ec02280130002143426c88850f562da45c4842f161d011618f81910d8a1fb443f403b80160004297803b02dd010e18f812f04f64fb4a54819a8077006400980290e8204a48ac800b0002143426c88812472501457940198006002c00c8b568053000c00c82bb001614bc9e8802900320e5c15d800b008a19ac5ea402980320aec0058285007614e200cc00b0002001c0218019051200a4262800100a500a61a587791dae0c9c11983cf0dca00a2021c0030086000c0a8804d098a0062026c019009a002c029c289116a00fc0bf404d809a28bc003404d8016079c37488e50a6e00ee440923900750066001801880571f74a7e40198032002c5c4401980060184015801900a6002c2978ad7000e1434314918509b2220c3ee87df010e0f0200cc00b007e0d640298061009a00ac5bf8ad709b2001c4408883110e221494b87dd10aa229c3d58fa30fbe022c0358b6905a60062035c51100160db403680c317021f9c5a0401980162dfc56b87df01163e8c94b850304620c9c225803f06b204ac144806b16820bc45c0806d16d2006436c88e3072501b60058b8107b2112c56b890b0a220db42aa80c3161e216c09a838f0f1101ae94b851100160db406187e71701018600180530066002c02fc28909b2015e44187dd0079014e0a8804d8006015c0158043001600fc1ac807b15e6242c5bf804d16d21364441888510ce1eac02f8b830d26040404a879f161e014c0508b4080a704fc1b5846309b222143d5888110da48e422581df0666084c47d83cd00a603143c3884b01da1b3436a823480bf136444287ab1106215444092972472002c285800715e601345b483290a0a027c5c0808710a215543038b0f0eb61a143cf40578086011658380068087002c96e403f8022001a01ec399170500ee04f8af28057002c000802b000e0044005800106b200de1008b888057002c0008b8a8017000c0054025867e00ec32588408017001c005802d0316001c18c932700160094003803d00220d6418c8b650a72220c0b0908501a500960ab8161001600943be8451000d009601580070a1a0c649938024805700dc015403b842e0c6493c830109dd00de003831900164c9c286851105120cfc29a88811106221c91c87dd114e230c01b8081007218dc01d8ae3210a2f1a01dc50d04020b9c58f8ae50baa1f7c30d866c8073085c481403796ee08045bc40338a1a001a005c00b0efa00ae19f9337000d00a629580e48017055c0b080070052002c001801106b20e5c100800306324c9c5a7400b800e00a4001800b01c62b2a005c00300220d64288802b09c614dc441800b1b6a2bba005c00300220d641448025098a002a015c0030cc2246c0d440298052000c5a8402980062ebc3308b02804b2c0c1008b008047055c57740218b7e0b2a00bc4e9179100565e4887116f5002e2888afb29fe0e02001c1670003000c2668007002a085c01080230006021400b800b0a2e000401981e50a6e220c3ee923b004a09140149335210a49149a982eb04721a1428488cb005600dc4a980cc806f145c29b8883247649143ee879d062a1cdc440812314a237346f5828b065e196408a8827280201e42db402b8dda00bc341819f03d9009628b8537110606840128e730071009610b85170a6e036439a88828043000c266800b0a2e00041428537110648ec00b8007002a000c0108233004a421418f85d110bd009629b888310aa38e47118e2f1c2a254c1b38861016237646ea40218016145c00082850a6e220c42a87dd002e001c00a8131004238c470b8e3b017a389441a8dd9016100860058517050a14dc44088d5000e00540018e79024212e401240158006133400b80150016145c0008003000e00840f4802b062a1cdc091888111061f7406e833302ea06a2010c517145e) (q (ReplayFast.packedGroup 6 0x242044c10b00260c5439b8007065e015c09180ed0112024413b82d30d1e494446388cd11a2209c40c87af052a208c0c080870452212404240898026001c1978057051200b404288330c2e231c4668e7524721eac044808f11860d6408681450a420162086c0bd021e045425b800d008a4a442e9810d0d1a091a085c00706760aa402b80bd0efa011c0378ee124fa17d441d83590122236446d88df096200b43ee884d0f561fbc0598085203e0c44087813702720414044839d10c612dc02285d30886193c23f810a81db1d1c39b805706320c5c042809101da09dc169868f119a234c417881905c9040e1118091006e0b5c9e68112804f009c06ac1570005009e01380b7014e04740b780a70206011c19b8027016e0194003833b044203540094103804e02dc0538103023b11dc02c4103804e02dc032800700061e04228806980b224040424027804e01a43c0816e80d305bc013833f00ca01a40c38451002602144be86170122040c26280b282074244930874480d3009c003826d0cb60212013c0a700ca02f4023816f004e001c081801309fa02a2013c16f008e029c032833b004e16a40168013010a0c54419859d118e0adc05d402782de011c0538065004e4e1c0098069220e185c042402782de011c05d806501220c3419d80a7023a11441a8808500b20c7431f802700250476048830d06761e1415b8013118e441c076808482070c4c08140a984da0212052c16900ba1d041a48d770f320294122831f254a010c04380a9005a016c05180ff81fe0282054c05d0e820d246bb8799014a09149528649015200b403340e181c2028a08dc7db022f48e4088d2e500b104261a4814e82031314080408b81160252083c61700f101a60348d468117185c0454101811a019c05892cd0145035618a810101a9040e32094c91d0e3f6433e88d881ab148c39c8615062a243406a41018a464f2a07fc6151356174207ec00101d2488207dc06d04e201ea04dc09b100d03e603d826d00a50356091861501a903d60418005010903b6009883301d9018e303808500c6185c009831d0add03b60b0806481cf157c78c406380c61f3c05b8619010903960928523260d038e373854081c3028403d865f00cd037e002879281bb236446f883b0fba48ec3f791ff032d036e42287d92a41035618a85d10b0239d44638035247205d40a28203028d00ae3c980c10055033606680d481b30e6c3e38f5281ab057c0b380050146019c050879d0fca234c2e840cd82ce00140518365019a059c06a815f00ce02746b885811dce1a143038617016201ec056901481ab057c0b380d500ce1e742c087db0c0e185c91c807b015a034ca09808d259a035e26280b081ab001405140d380a64b9402d40cf815e230c05a40cd82aa059c0554001800236da002c00100090326000858280df000403740c7800241a2061c0011c0903060009310817b000449340bb80022dd205cc0011cdd02de0008b9e816b00046f740b380022eca058c0011c6902be0008e3c8157000464940a780022bfa051c0011c8d02860008e1e813f0004708409d8002391204ac0011a9502460008b60811b00046e8408b80023782042c0011669020e0008d8480ff00046bd407b8002359203cc0011b0501c60008cde80db000467f406b800234d2033c001185101960008ae080c30004699405f8002399202dc0011c5501660008baa80af00045e04053800236a2026c0011c91011e0008bc4808b00045ca4043842e4d2492b403f800205a4723403d8b324dea01dc6eb0be100de0008b1a806700046148155000236a46498033000238ac6e880051c8e1e847224033800236a46498dd11c56000497282bd0fd1005e0aa8016805f00047248e4721763912015c0010c6a05da014c0011c8a374416b8cfe8033039c074845b0031008e00080a6803300045a68b9f15fe08ec5d54017800236a417e8c92802b00046f78e4510e2324a009c001178500460008aff178206cc5ba400b89ae005a003c0011699000e5c3800180460004009800b042e000c0088007068e005400c8511005a00fa011c0010026002c001802d0051005618f8343118a22449b18f0a800f00040018013001600b401d4001800600cc0008007006e00aa000c033005e000400c801516ca4ddc5b182f5066e008a019c01516ad00be000800b000e085c017833b008e0054011402f808a0002015c01500662b4a000c01500022d9a00ac00300560054017800b0002001c00c8011042e00f426c888111aa010c026833b006e4b7c029404d8032136444088d50086154c5c58201098a37c2021c03d0032136444088d52472001c0088001008600dc70388c300a5010e00c8043040213140008e4c80870004727403d807a006428880330a6a220446a8064807b006428880330002307429a88812472230c93a40378016143418c86df09b100be01b800b0682005401580070032085c18c8157005e13644419085007a011c581403d80022f2a017c00b000e055c00c85110632085c8918341006600f4021830f039614d4303888124f2090446a911700820a3431b875f2a621b245eb80a3005d010e0198ae4806f00ac00a8019098a00dc5c5403d800200cc61f80190402131461e4015802a00f4021800b0676001c00c821709b2011c44088d50aa6055c5784043802a) (ReplayFast.packedGroup 6 0x12c431a8f6502ce1e32000c4b3231612e42588003000a059c31a804904f600dc0cc8911000203a407c8031063e003201fc03f009d018e30880190be1017e06180aa80a317c400c93148087058c0014031a3d2480c02190fe803300642f1854b00d100662cc81ff003200c42cb85e52722013e03991de8063165c2c985e50bc612ac9c88549006201a402740318a92000c2c985990bca1154a8f84ab2722165c2ca81d500be00c403291d321b645cc0288062806343148b080310b16197411687f7235e20446188cbc80cb178c00280650b32165c3888079010608b48bb91750cba1e2c3b3917080f3178c03285990b2a185c34782a30129019608380b880bf152400185930b32179422a951f000a12ac9c885970b2a178c02f808b045a01e4032807e80bf17942a484550b26000c2cc951f000a12ac9c8859500be0214044808b8546022a044c0030522033203cc0790d1e03d2042d0ab0086458a03fd10123d6010c90240638062507c2c5405fa2fa010c85940198bca10e42cc85970b26017c0428019082e465ca8f8087011e019c73a80630c2e01fa00cc5e500320224050808f82d20212044c167010b179403180191736179402f84390b2e164c20b8063010e000c0b18adb0cd239d202fc5e500c60214001800500bd02162f2806302d2164c2ca8baf0a964f6203bc077219e46fc023803d236e19148e04081a3be43cc008920e80fb020403e805900ae432a040d1ab219200448dc407da18a00f48d64077a19e46c402c91be80a7452c02c9146807f014c01f804721bd014e873805923a9013e87e92010086479a01bc0ef004603ac07d401b800600140518077013a006c046868f00ce494401988cd0f5600dc03d847b0f3e01b201bc005006e02bc04e80a324a22334434850f016209c403684c30075006e00d80a5033203ea00dc06700b60554055805306663d9405780050146034400d807b00a602ac19980a3009e23ea00dc01b11f501de444800b0201007600e802280eb055400140678012019a039d0f3008647e201dc1b72a2600ec2dd85b90b09005600a808c80df013436e80b480d3002c001806582ce1e4a02ec00f0705007613d831f0602085c02e94130682007411f4011876e0042031c443002101661da801080af0ecc008404b87620042023c3af002101161d6801080870eac008403f874e004201ec3b9002100e62e98010806f12e447340358b7e00f2016c03f1715009e04680b501620e14033402581a602aa00fc023293203e200cc4490021002e0028002800f002c1ac4003800e000a008c0130022027a009c16b001100460b5816916f900369a9829c80130584004400782c2001a004c167000f02f4032802700ae03540538025017600dc1448007062a0024023806f01b9002600f833f003e00dc18b800d06a1001e01b80250022007c00680d5004e019400980070a4e05b405b806900ca009c06a800d003e004401280372672001e00988750166029c05d832f00ae011c03785230ec220ec46c88db11be1f7442687ab0fde407c0878115000e0c440428391005a0062003c123017a04e409b803500ea218c25d818f0f821c9425b8007008a174c004871b01320aac05f403780ca009c008802500ae02ec0488297011d00960088491003e003406a80a7004e015c03280bd2316011c01c809100ee0094009401186b2007c00680d5014e009c0328037012200e405d8011118602cc3f488750fba48ec00992450d0a351c3038823010e018c0859279000d00e600f800d01dd00de1ac801f001a0354053802700ae01941448871017600dc009868f24a2231c91c805700b24b94003845127e602149168102806f009c02b80d5014e21c405d801f001a009618e93f2801b003400fc0d502dd003606a802700ca022405d800d000e00dc048801f00ca009c06a8089017600340038037012200941ac80a70122011c88b87db2122023a01bc00d000e022405d802704f652a418b9497005a021419c93ed1efe012c7df8039051e01cc138803680731e2c7d781cd006e01f40e28f24804b029c02b801f008e49047f386d1006e236c16b85d50d51007e02b828906721df4009925111a21ebc0408823006e021c1388085069e00940218038801b0354053802700ae01940068091003e1df40099251022e231a00fc0d5014e011c00f8058801b022405d827b062e03540538065001a1df400985b30fd20442006c06501aa029c04480bb0152009c05e80470f1619040b28fd91d0e1f7406580c5001a0ab4059400d867209ec16282c90b9204dc08280f7113200349e7936f012d02a618b83150622004c042826f01e600da044c0d5014e009c02b8065055202240548013063a1df4023806f0a463b8413785570c8220ec1ac803711b63a1c40e80e5012203b418880f3010903b62ab88db0f5623643ee826f006e048c09c8087096e14fc02280850ba602fc155871a81cb0cbc186827705a6094c07240a980ca009c044805702461cdc18a80a901221a3c92888c7119a23448a988190f5e082c10694b5104602140c08087277902a606a80a70112046c03280891046021c076853f0151042e4118087062a20cc9298d47010a1a1430389f301db09bc01b40dd81ba4692047c4b101650226032802701aa029c0858013000e015c04485811ae2185c3478085005a))) (q (ReplayFast.packedGroup 5 0x4e01c807500260234055803711b248eca5280d68027003c00980239116008a00ac4b90012002c00a8100802f000c04380ad01fd005600a8067001200e4004800f1116017a00ac00302ce005400b801301f5005e01c80c7098a009a00ac0090045004e00182b1014a0082007c0130b7e00540078017036e17ac0018167005208f407d4029802a000c0078013002e059c06f81b7006a00a4021916d03d6433a00cc5f1003217a200bc00302ce003c01180f90062005a00ac00f0006059c01880150066008c33280f8802b003c0018167002616fc1a081c3036e13342f68729255a026c07d400f8006059c00a800f006200960318066802b005400c800f0042007c07c401581f6003e0018021002616fc0058015014a00940e8800f224e00ec25c84b1005500ee063807500da02ac05a80af0232226c8504025800600540af80670042004c03a801903fa007c01c80ab016a02bc99a86ca803f000c25c80df009d00560188067000600cc01c80751b6a1fa40124013802a004c0048003001600c49e1801b0f1e073c03685e703fe005c06c80f90682066407187c3012603c401f401580260024018801b002a005c01193e125f5005e00d800308f6005a00ac0310012000c06f80130016005400c81ff003e00cc3e194d30076012407080410355007e00480130006037c00a819901f100560e7806c8027002400980030062007c019401380260024010800300aa0054052806100c700e402fc05f00f50186001800901be0d24293804f00c6114c2cc81d900d90056004800300aa037c0108015009e00642cc81d90085005603a801480ab0024098800b097200e402f80550201017e03a8833118e48e406780aa80ab00240108003014a01ea027c34900a9012600580e700163dec7e487d50c0204243d280208087018400180df001601ac0388029217241e2010c0b500ea02ac02180af023200844598043015e01bc02d804d0a3e00847f14043897200e40188067062a016c02680b5013a484c46c923b243e12c405840398016028a01bc05b29420132010c07500bd005600a80ae802700c40334001896e12e40098001004215740274021800215340094001808605a425c800509620002002c5f100320082000c04302ce12e40008039013900060218005097201248c5800101fa488ca8980370191010e2598002802712cc25884b90086004c03a803102de0014000849105520194a6a82a3094e4d4c01f406580ca03240ea913922aa036c8804065805201da021c4b30972010c027c0df0005010e25980088043003401085e88063057c021400d8be2006493440018966000425c8003000a) (q (ReplayFast.packedGroup 4 0x7c00540018036005400e8005003e006c00e80150012005c0018001000a02043e382cb0026007c008807d000e2ddc389802323c5001e15a801f00f90016000801b002e0d640018009002a00a2000c01700120054009801b000a001c00680510001009600a801b004a5214a07800e804f481c90e80472205008e02c805721f1002e005920d21ee011c8fd40218012008a008c02100a6004401e9144804700ac0118027008e43e2015d20f23f2012c87940298eba002c4068027808a008a012c01b003a007e00f92bd0abe0172005c00b21ca00f48fb4023a3fa00f48734021a14e428c02b90a8803316f400c400185de000200fce710001007625f8000803712cc000401782d2000200ac4c90001004e2658000801f003c00990f100ae43da009c01100b24832007d1e121ba00f48ee400b808a012c87840098a960002001c549000300c4001816700120004009800f01820094005802d0962009a007c0fb01f20084012801f001e227a009c0010012004c060807500ce002c01680ab016a0274046802724a2231c40d857b096202ba009c0030042003c052802280030024009800100ce000c01c805b002e199400e40018036019c03a800b000202ac057804d011a0cdc017401381f6003c0144009801e0054004801b002603ec014d51301f1) (ReplayFast.packedGroup 1 0xc00086c9004a005400180130002003401040018006002400a8013003a006c00080050032009a002c003001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41802 : (runProg 6 (evenMask 217) (s41802,get4 s41802 0) p41802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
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
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3989 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4041 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [12, 60] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [12, 60] 1 0 (by decide))
  have Z5903 := (m.poolC false [18] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [12, 60] 0 1 (by decide))
  have Z5947 := (m.poolC false [58] [12, 60] 1 0 (by decide))
  have Z5951 := (m.poolC false [63] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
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
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 57] [12] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 63] [12] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6399 := (m.poolC false [17, 63] [60] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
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
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 63] [12] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6499 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [12] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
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
  have Z6625 := (m.poolC false [39, 63] [12] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6667 := (m.poolC false [51, 58] [60] 0 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 63] [12] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6711 := (m.poolC false [58, 63] [60] 0 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h24 h32 h46 h56 h64 h76 h80 h103 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u75 := (R u108 (R u80 (R u76 Z598 76) 80) 108)
  have u74 := (R u108 (R u80 (R u76 Z604 76) 80) 108)
  have u68 := (R u108 (R u80 (R u76 Z609 76) 80) 108)
  have u92 := (R u108 (R u80 (R u76 Z610 76) 80) 108)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s41802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,Z6554,(R u1 Z3 1)⟩,⟨(R (R Z1037 u88 88) u92 92),Z4416,(R Z7790 u64 64),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1953,Z5093,Z1953,Z1953⟩,⟨(R u113 Z2714 113),(R Z5686 u103 103),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3758,Z6694,(R u65 Z227 65)⟩,⟨(R u93 Z1292 93),Z4564,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5248,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u113 Z2939 113),Z5942,(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z469,(R Z3996 u8 8),(R (R Z6882 u64 64) u68 68),Z469⟩,⟨(R u93 Z1496 93),(R Z4781 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),(R Z5370 u32 32),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3046,Z6114,Z3046,Z3046⟩⟩,⟨⟨Z883,Z4208,Z7540,Z883⟩,⟨Z1761,(R (R (R Z4851 u8 8) u32 32) u103 103),Z1761,Z1761⟩,⟨(R u49 Z2523 49),Z5498,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3297,Z6369,Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3582,Z6584,(R u65 Z28 65)⟩,⟨Z1091,Z4462,(R Z7839 u64 64),Z1091⟩,⟨Z1984,(R Z5139 u32 32),Z1984,Z1984⟩,⟨Z2770,(R Z5722 u32 32),Z2770,Z2770⟩⟩,⟨⟨Z282,Z3803,(R (R (R Z6768 u68 68) u75 75) u92 92),Z282⟩,⟨(R (R Z1356 u74 74) u92 92),(R Z4632 u103 103),(R (R Z1356 u74 74) u92 92),(R (R Z1356 u74 74) u92 92)⟩,⟨(R u108 Z2217 108),(R Z5286 u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2976,(R (R Z5987 u68 68) u92 92),Z2976,Z2976⟩⟩,⟨⟨Z618,(R Z4024 u8 8),(R Z7162 u64 64),Z618⟩,⟨(R u93 Z1532 93),(R Z4798 u8 8),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2397 45),Z5388,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3080,Z6164,Z3080,Z3080⟩⟩,⟨⟨Z929,(R Z4270 u32 32),(R Z7611 u64 64),Z929⟩,⟨Z1815,(R Z4873 u8 8),Z1815,Z1815⟩,⟨(R u113 Z2556 113),(R Z5533 u32 32),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3325,(R Z6408 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3642,Z6618,(R u65 Z67 65)⟩,⟨(R Z1143 u88 88),(R Z4515 u32 32),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2035,Z5193,Z2035,Z2035⟩,⟨(R u56 Z2796 56),(R Z5741 u32 32),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z299,Z3861,(R Z6813 u68 68),Z299⟩,⟨Z1401,Z4700,Z1401,Z1401⟩,⟨(R u108 Z2282 108),Z5327,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z2995,(R Z6020 u68 68),Z2995,Z2995⟩⟩,⟨⟨Z741,(R Z4047 u8 8),(R (R Z7347 u75 75) u92 92),Z741⟩,⟨(R u93 Z1590 93),(R (R Z4815 u8 8) u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u108 Z2473 108),Z5422,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6218 u74 74),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z972,Z4322,(R (R Z7722 u64 64) u92 92),Z972⟩,⟨Z1845,(R Z4895 u8 8),Z1845,Z1845⟩,⟨(R u113 Z2612 113),Z5586,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3372,Z6444,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3703,Z6667,(R u65 Z127 65)⟩,⟨(R Z1196 u88 88),(R Z4535 u32 32),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2083,Z5215,Z2083,Z2083⟩,⟨(R u56 (R u24 Z2847 24) 56),(R Z5793 u103 103),(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨Z347,Z3886,(R Z6848 u68 68),Z347⟩,⟨(R u29 Z1472 29),(R Z4763 u8 8),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2316 109),Z5351,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3023,Z6066,Z3023,Z3023⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),(R Z4160 u103 103),(R Z7512 u92 92),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z4833 u8 8),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2507 113),(R Z5457 u32 32),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3234 u64 64),(R Z6272 u75 75),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u24 Z996 24),Z4364,Z7757,(R u24 Z996 24)⟩,⟨Z1894,Z5072,Z1894,Z1894⟩,⟨Z2664,Z5645,Z2664,Z2664⟩,⟨Z3455,(R Z6520 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3506,Z6562,(R u1 Z11 1)⟩,⟨(R (R (R Z1041 u68 68) u88 88) u92 92),(R Z4426 u32 32),Z7803,(R (R (R Z1041 u68 68) u88 88) u92 92)⟩,⟨Z1963,Z5103,Z1963,Z1963⟩,⟨(R u56 Z2736 56),(R Z5708 u32 32),(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨Z255,Z3762,Z6702,Z255⟩,⟨Z1307,Z4584,Z1307,Z1307⟩,⟨(R u108 Z2165 108),(R Z5258 u32 32),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2950,(R Z5954 u68 68),Z2950,Z2950⟩⟩,⟨⟨Z479,(R Z4004 u8 8),(R Z7000 u64 64),Z479⟩,⟨Z1500,(R Z4785 u8 8),Z1500,Z1500⟩,⟨(R u109 Z2364 109),(R Z5374 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3050,(R Z6128 u92 92),Z3050,Z3050⟩⟩,⟨⟨Z904,Z4216,Z7544,Z904⟩,⟨Z1770,(R (R Z4856 u8 8) u32 32),Z1770,Z1770⟩,⟨(R u49 Z2528 49),Z5508,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3309,Z6382,Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3591,Z6592,(R u65 Z34 65)⟩,⟨Z1101,(R Z4471 u32 32),Z7846,Z1101⟩,⟨Z1993,(R Z5143 u32 32),Z1993,Z1993⟩,⟨Z2780,(R (R Z5726 u32 32) u103 103),Z2780,Z2780⟩⟩,⟨⟨Z287,Z3830,(R (R Z6773 u68 68) u75 75),Z287⟩,⟨Z1360,(R Z4648 u103 103),Z1360,Z1360⟩,⟨(R Z2241 u75 75),Z5302,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z2983,(R Z5994 u68 68),Z2983,Z2983⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4030 u8 8),(R Z7248 u74 74),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1536 93),(R (R Z4802 u8 8) u32 32),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2421 109),(R Z5394 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R u108 Z3086 108),(R Z6182 u74 74),(R u108 Z3086 108),(R u108 Z3086 108)⟩⟩,⟨⟨Z933,Z4275,(R Z7688 u92 92),Z933⟩,⟨Z1821,(R (R Z4877 u8 8) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2577 49),(R Z5537 u32 32),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3331,Z6416,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z88,Z3649,(R Z6625 u64 64),Z88⟩,⟨(R Z1147 u88 88),(R Z4520 u32 32),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u56 Z2042 56),Z5198,(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z2828,(R Z5746 u32 32),Z2828,Z2828⟩⟩,⟨⟨Z316,Z3874,(R (R Z6831 u68 68) u92 92),Z316⟩,⟨(R (R Z1409 u75 75) u92 92),Z4727,(R (R Z1409 u75 75) u92 92),(R (R Z1409 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z5331,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z2999,(R (R Z6027 u64 64) u68 68),Z2999,Z2999⟩⟩,⟨⟨Z750,Z4130,(R (R Z7361 u64 64) u75 75),Z750⟩,⟨(R u93 Z1594 93),(R Z4819 u8 8),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u108 (R u80 Z2479 80) 108),(R Z5435 u103 103),(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z6228 u74 74),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z982,Z4330,(R (R Z7732 u64 64) u92 92),Z982⟩,⟨Z1850,(R Z4902 u8 8),Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R Z5599 u32 32),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3384,(R Z6494 u92 92),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3710,Z6674,(R (R Z163 u8 8) u12 12)⟩,⟨Z1200,(R Z4544 u32 32),Z1200,Z1200⟩,⟨Z2107,Z5221,Z2107,Z2107⟩,⟨(R u56 (R u24 Z2856 24) 56),Z5844,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z351 u103 103),(R Z3980 u8 8),(R Z6857 u68 68),(R Z351 u103 103)⟩,⟨(R u93 Z1484 93),(R Z4768 u8 8),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2320 109),Z5356,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3030,Z6080,Z3030,Z3030⟩⟩,⟨⟨(R u80 (R u76 Z821 76) 80),Z4182,(R Z7517 u92 92),(R u80 (R u76 Z821 76) 80)⟩,⟨Z1729,(R (R Z4838 u8 8) u32 32),Z1729,Z1729⟩,⟨(R u113 Z2511 113),(R Z5462 u32 32),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3244,(R Z6282 u75 75),Z3244,Z3244⟩⟩,⟨⟨(R u24 Z1000 24),Z4376,(R Z7765 u64 64),(R u24 Z1000 24)⟩,⟨Z1924,(R Z5077 u32 32),Z1924,Z1924⟩,⟨(R Z2675 u120 120),(R (R Z5655 u32 32) u103 103),(R Z2675 u120 120),(R Z2675 u120 120)⟩,⟨Z3462,(R Z6528 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3547,(R Z6567 u64 64),(R u65 Z20 65)⟩,⟨(R u29 Z1051 29),Z4432,Z7808,(R u29 Z1051 29)⟩,⟨Z1969,(R Z5116 u32 32),Z1969,Z1969⟩,⟨(R u56 Z2746 56),(R Z5712 u32 32),(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z265,Z3767,(R Z6710 u64 64),Z265⟩,⟨Z1323,Z4600,Z1323,Z1323⟩,⟨Z2189,(R Z5262 u32 32),Z2189,Z2189⟩,⟨Z2961,(R (R Z5964 u68 68) u74 74),Z2961,Z2961⟩⟩,⟨⟨Z525,(R (R Z4008 u8 8) u32 32),(R Z7026 u64 64),Z525⟩,⟨(R u29 Z1508 29),(R Z4789 u8 8),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2383 45),Z5379,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3056,Z6138,Z3056,Z3056⟩⟩,⟨⟨Z920,Z4248,(R Z7578 u92 92),Z920⟩,⟨Z1787,(R (R Z4860 u8 8) u103 103),Z1787,Z1787⟩,⟨(R u49 Z2532 49),Z5522,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3315 u120 120),Z6392,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R Z6599 u64 64),(R u1 Z38 1)⟩,⟨(R u24 Z1111 24),Z4487,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1998,Z5148,Z1998,Z1998⟩,⟨(R Z2784 u120 120),(R (R Z5731 u32 32) u103 103),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z291,Z3847,(R Z6801 u68 68),Z291⟩,⟨Z1368,Z4663,Z1368,Z1368⟩,⟨(R u108 (R u76 Z2272 76) 108),Z5315,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z2987,(R Z6000 u68 68),Z2987,Z2987⟩⟩,⟨⟨Z671,(R Z4038 u8 8),(R Z7259 u74 74),Z671⟩,⟨(R u29 Z1566 29),(R Z4806 u8 8),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R (R Z2456 u44 44) u46 46) u64 64),Z5407,(R (R (R Z2456 u44 44) u46 46) u64 64),(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨(R u108 Z3095 108),(R Z6196 u74 74),(R u108 Z3095 108),(R u108 Z3095 108)⟩⟩,⟨⟨Z959,Z4288,(R (R Z7696 u64 64) u92 92),Z959⟩,⟨Z1828,(R (R Z4882 u8 8) u103 103),Z1828,Z1828⟩,⟨(R u49 Z2588 49),(R Z5543 u103 103),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3341,Z6428,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3661,Z6654,(R u1 Z92 1)⟩,⟨(R u24 Z1158 24),(R Z4525 u32 32),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z2071,Z5207,Z2071,Z2071⟩,⟨(R (R Z2836 u103 103) u120 120),Z5758,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z320,Z3878,(R Z6839 u68 68),Z320⟩,⟨Z1415,(R Z4754 u8 8),Z1415,Z1415⟩,⟨(R u45 Z2302 45),Z5338,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3005,(R Z6034 u74 74),Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),Z4140,(R (R Z7387 u64 64) u75 75),(R u80 (R u76 Z804 76) 80)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z4824 u8 8),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,⟨(R u49 Z2493 49),(R Z5443 u32 32),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3195,(R Z6242 u75 75),Z3195,Z3195⟩⟩,⟨⟨Z986,Z4336,Z7737,Z986⟩,⟨(R u108 Z1858 108),Z5059,(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u56 Z2639 56),(R Z5603 u32 32),(R u56 Z2639 56),(R u56 Z2639 56)⟩,⟨Z3417,(R Z6499 u92 92),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3719,Z6681,(R (R Z167 u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1214 24) 56),(R Z4548 u32 32),(R u56 (R u24 Z1214 24) 56),(R u56 (R u24 Z1214 24) 56)⟩,⟨(R u109 Z2121 109),Z5226,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u49 Z2895 49),(R Z5875 u68 68),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u80 Z388 80),(R Z3988 u8 8),(R Z6861 u68 68),(R u80 Z388 80)⟩,⟨(R u93 Z1488 93),(R Z4772 u8 8),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2324 109),Z5361,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3035,Z6088,Z3035,Z3035⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4193,Z7527,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1736,(R Z4842 u8 8),Z1736,Z1736⟩,⟨(R u113 Z2515 113),Z5466,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3259,(R (R Z6292 u64 64) u75 75),Z3259,Z3259⟩⟩,⟨⟨Z1004,(R Z4380 u32 32),Z7771,Z1004⟩,⟨Z1936,Z5082,Z1936,Z1936⟩,⟨(R Z2679 u120 120),(R Z5660 u32 32),(R Z2679 u120 120),(R Z2679 u120 120)⟩,⟨Z3467,Z6534,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3566,Z6578,(R u65 Z24 65)⟩,⟨(R u93 Z1076 93),Z4447,(R Z7814 u64 64),(R u93 Z1076 93)⟩,⟨Z1974,Z5131,Z1974,Z1974⟩,⟨(R u56 Z2750 56),(R (R Z5717 u32 32) u103 103),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨(R Z270 u8 8),Z3794,(R (R Z6755 u68 68) u74 74),(R Z270 u8 8)⟩,⟨Z1342,Z4614,Z1342,Z1342⟩,⟨Z2209,(R Z5267 u32 32),Z2209,Z2209⟩,⟨Z2970,(R Z5976 u68 68),Z2970,Z2970⟩⟩,⟨⟨Z531,(R Z4016 u8 8),(R Z7106 u64 64),Z531⟩,⟨(R u93 Z1528 93),(R Z4793 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2393 45),Z5383,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R (R Z3075 u44 44) u64 64),Z6154,(R (R Z3075 u44 44) u64 64),(R (R Z3075 u44 44) u64 64)⟩⟩,⟨⟨Z924,Z4262,(R (R Z7587 u64 64) u92 92),Z924⟩,⟨Z1811,(R Z4867 u8 8),Z1811,Z1811⟩,⟨(R u113 Z2552 113),Z5529,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3319,(R Z6398 u64 64),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,Z6610,(R u1 Z42 1)⟩,⟨Z1139,Z4504,Z1139,Z1139⟩,⟨Z2030,Z5164,Z2030,Z2030⟩,⟨(R u56 Z2790 56),(R Z5736 u32 32),(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z295,Z3856,(R Z6808 u68 68),Z295⟩,⟨Z1378,Z4683,Z1378,Z1378⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z5319 u103 103),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z2991,(R Z6012 u68 68),Z2991,Z2991⟩⟩,⟨⟨(R (R Z695 u16 16) u46 46),(R Z4043 u8 8),(R (R Z7291 u64 64) u74 74),(R (R Z695 u16 16) u46 46)⟩,⟨(R u93 Z1580 93),(R Z4811 u8 8),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),Z5416,(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2461 u16 16) u44 44) u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6210 u74 74),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z968,Z4310,(R Z7706 u92 92),Z968⟩,⟨Z1837,(R Z4888 u8 8),Z1837,Z1837⟩,⟨(R u113 Z2602 113),(R Z5563 u103 103),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3355,Z6436,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3677,Z6660,(R u1 Z102 1)⟩,⟨Z1186,(R Z4531 u32 32),Z1186,Z1186⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z5211 u32 32),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,⟨(R u56 Z2841 56),(R Z5767 u103 103),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z332,Z3882,(R Z6844 u68 68),Z332⟩,⟨(R (R Z1434 u12 12) u32 32),(R Z4758 u8 8),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R (R u45 Z2312 45) u46 46),Z5342,(R (R u45 Z2312 45) u46 46),(R (R u45 Z2312 45) u46 46)⟩,⟨Z3009,Z6048,Z3009,Z3009⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R Z4147 u32 32),Z7493,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4828 u8 8),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2499 49),Z5453,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3208,(R Z6256 u75 75),Z3208,Z3208⟩⟩,⟨⟨Z991,Z4350,Z7743,Z991⟩,⟨(R u45 Z1873 45),Z5066,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨Z2648,Z5608,Z2648,Z2648⟩,⟨Z3427,(R Z6510 u92 92),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3737,(R Z6686 u64 64),(R u1 Z206 1)⟩,⟨(R u29 Z1267 29),(R Z4552 u32 32),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2136,Z5233,Z2136,Z2136⟩,⟨(R u113 Z2927 113),Z5899,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3992 u8 8),(R (R Z6873 u64 64) u68 68),(R u65 Z452 65)⟩,⟨(R u93 Z1492 93),(R (R Z4776 u8 8) u103 103),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),(R (R Z5365 u32 32) u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3042,(R Z6098 u64 64),Z3042,Z3042⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4198,Z7531,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1753,(R Z4847 u8 8),Z1753,Z1753⟩,⟨(R u113 Z2519 113),Z5479,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3291,(R Z6360 u92 92),Z3291,Z3291⟩⟩,⟨⟨(R u24 Z1008 24),Z4388,(R Z7775 u64 64),(R u24 Z1008 24)⟩,⟨(R Z1945 u46 46),Z5087,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u49 Z2687 49),Z5666,(R u49 Z2687 49),(R u49 Z2687 49)⟩,⟨Z3493,Z6546,Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,Z6556,(R u1 Z4 1)⟩,⟨(R (R Z1038 u68 68) u88 88),Z4418,(R Z7793 u64 64),(R (R Z1038 u68 68) u88 88)⟩,⟨Z1956,(R Z5094 u103 103),Z1956,Z1956⟩,⟨(R u113 Z2719 113),Z5697,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3759,Z6696,(R u65 Z233 65)⟩,⟨(R u93 Z1293 93),Z4568,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R (R Z2158 u44 44) u46 46),Z5249,(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,⟨Z2942,Z5946,Z2942,Z2942⟩⟩,⟨⟨Z476,(R Z3998 u8 8),(R (R Z6883 u64 64) u68 68),Z476⟩,⟨(R u93 Z1497 93),(R Z4782 u8 8),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),(R Z5371 u32 32),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3047,Z6118,Z3047,Z3047⟩⟩,⟨⟨Z894,(R Z4209 u32 32),Z7541,Z894⟩,⟨Z1762,(R (R Z4852 u8 8) u32 32),Z1762,Z1762⟩,⟨(R u49 Z2524 49),Z5500,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3300,Z6371,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3585,Z6586,(R u65 Z29 65)⟩,⟨Z1095,Z4464,(R Z7841 u64 64),Z1095⟩,⟨Z1987,(R (R Z5140 u32 32) u103 103),Z1987,Z1987⟩,⟨Z2777,(R Z5723 u32 32),Z2777,Z2777⟩⟩,⟨⟨Z283,Z3823,(R (R Z6769 u68 68) u75 75),Z283⟩,⟨(R (R Z1357 u74 74) u92 92),(R Z4640 u103 103),(R (R Z1357 u74 74) u92 92),(R (R Z1357 u74 74) u92 92)⟩,⟨(R u108 Z2218 108),(R Z5289 u103 103),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z2978,(R (R Z5988 u68 68) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4025 u8 8),Z7165,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1533 93),(R Z4799 u8 8),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u45 Z2398 45),Z5389,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨(R u108 Z3081 108),(R Z6168 u64 64),(R u108 Z3081 108),(R u108 Z3081 108)⟩⟩,⟨⟨Z930,(R Z4271 u32 32),(R Z7622 u64 64),Z930⟩,⟨(R Z1817 u103 103),(R Z4874 u8 8),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2557 113),(R (R Z5534 u32 32) u103 103),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3326,Z6410,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3644,Z6620,(R u65 Z68 65)⟩,⟨(R Z1144 u88 88),(R Z4516 u32 32),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u56 Z2036 56),Z5194,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u56 Z2797 56),(R Z5742 u32 32),(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z300,Z3866,(R (R Z6817 u64 64) u68 68),Z300⟩,⟨Z1404,Z4702,Z1404,Z1404⟩,⟨(R u108 (R u76 Z2283 76) 108),Z5328,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z2996,(R Z6022 u68 68),Z2996,Z2996⟩⟩,⟨⟨(R Z746 u16 16),(R Z4048 u8 8),(R (R (R Z7352 u64 64) u75 75) u92 92),(R Z746 u16 16)⟩,⟨(R u93 Z1591 93),(R Z4816 u8 8),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u108 (R u80 Z2474 80) 108),(R Z5432 u32 32),(R u108 (R u80 Z2474 80) 108),(R u108 (R u80 Z2474 80) 108)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6220 u74 74),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z979,(R Z4325 u32 32),(R Z7724 u92 92),Z979⟩,⟨(R u108 Z1846 108),(R Z4896 u8 8),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u113 Z2613 113),(R Z5587 u32 32),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3373,(R Z6445 u64 64),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3706,Z6668,(R u65 Z130 65)⟩,⟨(R Z1197 u88 88),(R Z4536 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u45 Z2084 45),Z5216,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z5827 u103 103),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z348 u103 103),(R Z3930 u32 32),(R Z6850 u68 68),(R Z348 u103 103)⟩,⟨(R u29 Z1476 29),(R Z4765 u8 8),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2317 109),(R Z5352 u32 32),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3025,Z6068,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4164,(R Z7513 u92 92),(R u80 (R u76 Z816 76) 80)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z4835 u8 8),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2508 113),(R Z5458 u32 32),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3235 u64 64),(R Z6274 u75 75),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z997,Z4366,(R Z7758 u64 64),Z997⟩,⟨(R u109 Z1905 109),Z5073,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2669,Z5652,Z2669,Z2669⟩,⟨Z3456,(R Z6522 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3521,Z6564,(R u1 Z16 1)⟩,⟨Z1042,(R Z4427 u32 32),Z7804,Z1042⟩,⟨Z1964,(R Z5104 u32 32),Z1964,Z1964⟩,⟨(R u56 Z2737 56),(R (R Z5709 u32 32) u103 103),(R u56 Z2737 56),(R u56 Z2737 56)⟩⟩,⟨⟨Z256,Z3763,Z6704,Z256⟩,⟨Z1317,Z4588,Z1317,Z1317⟩,⟨(R u108 Z2174 108),(R Z5259 u32 32),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z2952,(R Z5958 u68 68),Z2952,Z2952⟩⟩,⟨⟨(R Z480 u12 12),(R (R Z4005 u8 8) u32 32),Z7011,(R Z480 u12 12)⟩,⟨(R u29 Z1505 29),(R Z4786 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2365 109),Z5375,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3051,Z6130,Z3051,Z3051⟩⟩,⟨⟨Z906,(R Z4222 u103 103),(R Z7545 u64 64),Z906⟩,⟨Z1773,(R (R Z4857 u8 8) u32 32),Z1773,Z1773⟩,⟨(R u49 Z2529 49),(R Z5510 u32 32),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3311 u120 120),Z6384,(R Z3311 u120 120),(R Z3311 u120 120)⟩⟩⟩,⟨⟨⟨Z35,Z3593,Z6594,Z35⟩,⟨(R u24 Z1107 24),(R Z4472 u32 32),(R Z7847 u64 64),(R u24 Z1107 24)⟩,⟨Z1994,(R Z5145 u32 32),Z1994,Z1994⟩,⟨(R Z2781 u120 120),(R (R Z5727 u32 32) u103 103),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z288,Z3840,(R (R Z6795 u68 68) u92 92),Z288⟩,⟨Z1363,Z4651,Z1363,Z1363⟩,⟨(R u108 Z2269 108),Z5312,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z2984,(R Z5996 u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4031 u8 8),(R Z7249 u74 74),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1553,(R Z4803 u8 8),Z1553,Z1553⟩,⟨(R u109 Z2424 109),(R Z5396 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3089,(R (R Z6190 u74 74) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z934,Z4277,(R Z7689 u92 92),Z934⟩,⟨Z1822,(R (R Z4878 u8 8) u103 103),Z1822,Z1822⟩,⟨(R u49 Z2578 49),(R Z5539 u32 32),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3333,Z6418,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3651,(R Z6626 u64 64),(R u1 Z89 1)⟩,⟨Z1148,(R (R Z4521 u32 32) u103 103),Z1148,Z1148⟩,⟨(R u56 Z2044 56),Z5203,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2831,(R Z5750 u32 32),Z2831,Z2831⟩⟩,⟨⟨Z317,Z3875,(R (R Z6833 u68 68) u92 92),Z317⟩,⟨(R (R Z1410 u75 75) u92 92),(R Z4751 u8 8),(R (R Z1410 u75 75) u92 92),(R (R Z1410 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2287 76) 108),(R Z5332 u103 103),(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3000,(R (R Z6028 u64 64) u68 68),Z3000,Z3000⟩⟩,⟨⟨(R u80 Z758 80),Z4132,(R Z7371 u75 75),(R u80 Z758 80)⟩,⟨(R u93 Z1595 93),(R Z4820 u8 8),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u108 (R u80 Z2480 80) 108),Z5438,(R u108 (R u80 Z2480 80) 108),(R u108 (R u80 Z2480 80) 108)⟩,⟨(R Z3180 u64 64),(R (R Z6230 u64 64) u74 74),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z983,Z4332,Z7733,Z983⟩,⟨(R u108 Z1852 108),(R Z4903 u8 8),(R u108 Z1852 108),(R u108 Z1852 108)⟩,⟨(R u113 Z2617 113),(R (R Z5600 u32 32) u103 103),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3385,(R Z6495 u92 92),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3715,Z6676,(R Z164 u8 8)⟩,⟨(R u24 Z1202 24),(R Z4545 u32 32),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u109 Z2110 109),Z5223,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z5845,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z3983 u8 8),(R Z6858 u68 68),(R Z352 u103 103)⟩,⟨(R u93 Z1485 93),(R Z4769 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2321 109),Z5357,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3031,Z6082,Z3031,Z3031⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4184,(R Z7520 u92 92),(R u80 (R u76 Z822 76) 80)⟩,⟨Z1730,(R Z4839 u8 8),Z1730,Z1730⟩,⟨(R u113 Z2512 113),(R Z5463 u32 32),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3245,(R Z6286 u75 75),Z3245,Z3245⟩⟩,⟨⟨(R u24 Z1001 24),(R Z4377 u32 32),(R Z7767 u64 64),(R u24 Z1001 24)⟩,⟨Z1930,Z5078,Z1930,Z1930⟩,⟨(R Z2676 u120 120),(R Z5656 u32 32),(R Z2676 u120 120),(R Z2676 u120 120)⟩,⟨Z3463,(R (R Z6530 u64 64) u92 92),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3550,(R Z6568 u64 64),(R u65 Z21 65)⟩,⟨(R u29 Z1057 29),Z4436,Z7810,(R u29 Z1057 29)⟩,⟨Z1971,(R Z5127 u32 32),Z1971,Z1971⟩,⟨(R u56 Z2747 56),(R Z5714 u32 32),(R u56 Z2747 56),(R u56 Z2747 56)⟩⟩,⟨⟨Z266,Z3773,(R Z6711 u64 64),Z266⟩,⟨Z1327,Z4602,Z1327,Z1327⟩,⟨Z2203,(R Z5263 u32 32),Z2203,Z2203⟩,⟨Z2962,(R (R Z5966 u68 68) u75 75),Z2962,Z2962⟩⟩,⟨⟨Z528,(R Z4009 u8 8),Z7029,Z528⟩,⟨(R u29 Z1509 29),(R Z4790 u8 8),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2384 45),Z5380,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3061,Z6140,Z3061,Z3061⟩⟩,⟨⟨Z921,Z4250,(R Z7580 u92 92),Z921⟩,⟨Z1788,(R Z4861 u8 8),Z1788,Z1788⟩,⟨(R u113 Z2549 113),(R Z5524 u103 103),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3316 u120 120),Z6394,(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R Z6600 u64 64),(R u1 Z39 1)⟩,⟨Z1114,Z4488,Z1114,Z1114⟩,⟨Z1999,Z5152,Z1999,Z1999⟩,⟨Z2785,(R Z5732 u32 32),Z2785,Z2785⟩⟩,⟨⟨Z292,Z3848,(R Z6803 u68 68),Z292⟩,⟨Z1369,Z4668,Z1369,Z1369⟩,⟨(R u108 (R u76 Z2275 76) 108),(R Z5316 u32 32),(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z2988,(R Z6006 u68 68),Z2988,Z2988⟩⟩,⟨⟨Z688,(R Z4040 u8 8),(R (R Z7264 u64 64) u74 74),Z688⟩,⟨(R u29 Z1567 29),(R Z4807 u8 8),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),Z5409,(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,⟨(R Z3100 u92 92),(R Z6198 u74 74),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z960,Z4294,(R Z7697 u92 92),Z960⟩,⟨Z1830,(R Z4884 u8 8),Z1830,Z1830⟩,⟨(R u49 Z2589 49),Z5546,(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3351,Z6430,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3671,Z6656,(R u1 Z99 1)⟩,⟨Z1160,(R Z4527 u32 32),Z1160,Z1160⟩,⟨Z2074,Z5208,Z2074,Z2074⟩,⟨(R (R Z2837 u103 103) u120 120),Z5760,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R Z321 u8 8),Z3879,(R Z6840 u68 68),(R Z321 u8 8)⟩,⟨Z1417,(R Z4755 u8 8),Z1417,Z1417⟩,⟨(R u45 Z2303 45),Z5339,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3006,(R Z6036 u74 74),Z3006,Z3006⟩⟩,⟨⟨(R u80 Z806 80),Z4144,(R Z7390 u75 75),(R u80 Z806 80)⟩,⟨Z1659,(R Z4825 u8 8),Z1659,Z1659⟩,⟨(R u49 Z2494 49),Z5445,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨Z3205,(R Z6244 u75 75),Z3205,Z3205⟩⟩,⟨⟨Z988,(R Z4338 u103 103),Z7738,Z988⟩,⟨(R u108 Z1861 108),Z5061,(R u108 Z1861 108),(R u108 Z1861 108)⟩,⟨(R u56 Z2645 56),(R Z5605 u32 32),(R u56 Z2645 56),(R u56 Z2645 56)⟩,⟨Z3418,(R Z6500 u92 92),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z194,Z3724,Z6682,Z194⟩,⟨(R (R u24 (R Z1222 u8 8) 24) u32 32),(R Z4549 u32 32),(R (R u24 (R Z1222 u8 8) 24) u32 32),(R (R u24 (R Z1222 u8 8) 24) u32 32)⟩,⟨(R u109 Z2122 109),(R Z5227 u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2907 49),Z5879,(R u49 Z2907 49),(R u49 Z2907 49)⟩⟩,⟨⟨(R u80 Z394 80),(R Z3989 u8 8),(R (R Z6862 u64 64) u68 68),(R u80 Z394 80)⟩,⟨(R u93 Z1489 93),(R (R Z4773 u8 8) u32 32),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2325 109),Z5362,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3037,Z6090,Z3037,Z3037⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4194,Z7528,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1737,(R Z4843 u8 8),Z1737,Z1737⟩,⟨(R u113 Z2516 113),Z5474,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3260,Z6350,Z3260,Z3260⟩⟩,⟨⟨Z1005,Z4381,Z7772,Z1005⟩,⟨Z1937,Z5083,Z1937,Z1937⟩,⟨(R Z2680 u120 120),(R Z5661 u32 32),(R Z2680 u120 120),(R Z2680 u120 120)⟩,⟨Z3488,Z6536,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,Z6579,(R u65 Z25 65)⟩,⟨(R u93 Z1077 93),Z4448,(R Z7816 u64 64),(R u93 Z1077 93)⟩,⟨Z1975,Z5136,Z1975,Z1975⟩,⟨Z2754,(R Z5718 u32 32),Z2754,Z2754⟩⟩,⟨⟨Z276,Z3799,(R (R Z6756 u68 68) u74 74),Z276⟩,⟨Z1351,Z4616,Z1351,Z1351⟩,⟨(R Z2210 u44 44),(R Z5269 u103 103),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z2971,(R Z5978 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R Z533 u12 12),(R (R Z4017 u8 8) u103 103),Z7132,(R Z533 u12 12)⟩,⟨(R u93 Z1529 93),(R Z4794 u8 8),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2394 45),Z5384,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R (R Z3077 u44 44) u64 64),Z6156,(R (R Z3077 u44 44) u64 64),(R (R Z3077 u44 44) u64 64)⟩⟩,⟨⟨Z926,Z4264,Z7589,Z926⟩,⟨(R Z1812 u103 103),(R (R Z4868 u8 8) u103 103),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2553 113),Z5530,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3320,(R Z6399 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3637,Z6612,(R u1 Z43 1)⟩,⟨Z1140,Z4508,Z1140,Z1140⟩,⟨Z2031,(R Z5171 u103 103),Z2031,Z2031⟩,⟨(R u56 Z2791 56),(R Z5737 u32 32),(R u56 Z2791 56),(R u56 Z2791 56)⟩⟩,⟨⟨Z296,Z3857,(R Z6809 u68 68),Z296⟩,⟨Z1380,Z4688,Z1380,Z1380⟩,⟨(R u108 Z2279 108),Z5320,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z2992,(R Z6014 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u80 Z712 80),(R Z4044 u8 8),(R (R Z7309 u75 75) u92 92),(R u80 Z712 80)⟩,⟨(R u93 Z1581 93),(R Z4812 u8 8),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u108 (R u80 Z2468 80) 108),Z5417,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6212 u74 74),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z969,Z4314,(R Z7708 u92 92),Z969⟩,⟨(R Z1839 u44 44),(R Z4889 u8 8),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u113 Z2603 113),Z5569,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3357,Z6438,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3680,Z6662,(R u1 Z103 1)⟩,⟨Z1187,(R Z4532 u32 32),Z1187,Z1187⟩,⟨(R (R Z2080 u103 103) u120 120),Z5212,(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z5781,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z334,Z3883,(R Z6845 u68 68),Z334⟩,⟨(R Z1437 u12 12),(R (R Z4760 u8 8) u103 103),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u109 Z2313 109),Z5343,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3012,Z6050,Z3012,Z3012⟩⟩,⟨⟨(R u80 Z811 80),(R Z4148 u32 32),Z7495,(R u80 Z811 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4829 u8 8),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2502 49),(R Z5454 u32 32),(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3209,(R Z6258 u75 75),Z3209,Z3209⟩⟩,⟨⟨Z992,Z4352,Z7745,Z992⟩,⟨(R u45 Z1879 45),Z5068,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z2652,Z5633,Z2652,Z2652⟩,⟨Z3451,(R Z6512 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z218,Z3738,(R Z6688 u64 64),Z218⟩,⟨(R u93 Z1281 93),Z4553,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2145,Z5234,Z2145,Z2145⟩,⟨(R u113 Z2928 113),Z5903,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R Z455 u74 74) u75 75),(R Z3993 u8 8),(R Z6876 u68 68),(R (R Z455 u74 74) u75 75)⟩,⟨(R u93 Z1493 93),(R Z4777 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),(R Z5366 u32 32),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3043,(R Z6100 u64 64),Z3043,Z3043⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4202,Z7533,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1756,(R Z4848 u8 8),Z1756,Z1756⟩,⟨(R u113 Z2520 113),(R Z5483 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3293,Z6362,Z3293,Z3293⟩⟩,⟨⟨Z1009,(R Z4392 u103 103),Z7785,Z1009⟩,⟨(R Z1946 u46 46),Z5090,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2705,Z5671,Z2705,Z2705⟩,⟨Z3495,Z6548,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,Z6558,(R u1 Z7 1)⟩,⟨(R (R Z1039 u68 68) u92 92),Z4424,(R Z7795 u64 64),(R (R Z1039 u68 68) u92 92)⟩,⟨Z1960,Z5099,Z1960,Z1960⟩,⟨Z2731,Z5701,Z2731,Z2731⟩⟩,⟨⟨Z244,Z3760,(R Z6698 u64 64),Z244⟩,⟨(R u93 Z1299 93),Z4572,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5255,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z2946,Z5947,Z2946,Z2946⟩⟩,⟨⟨Z477,(R Z4001 u8 8),Z6946,Z477⟩,⟨(R u93 Z1498 93),(R Z4783 u8 8),(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R Z5372 u32 32),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3048,Z6120,Z3048,Z3048⟩⟩,⟨⟨Z900,(R Z4211 u32 32),Z7542,Z900⟩,⟨Z1763,(R (R Z4853 u8 8) u32 32),Z1763,Z1763⟩,⟨(R u49 Z2525 49),Z5501,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3303,Z6378,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3586,Z6588,(R u65 Z30 65)⟩,⟨(R u24 Z1096 24),Z4467,(R Z7842 u64 64),(R u24 Z1096 24)⟩,⟨Z1989,(R Z5141 u32 32),Z1989,Z1989⟩,⟨Z2778,(R Z5724 u32 32),Z2778,Z2778⟩⟩,⟨⟨Z285,Z3827,(R (R Z6770 u68 68) u75 75),Z285⟩,⟨(R Z1358 u74 74),(R Z4642 u103 103),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R u108 Z2220 108),(R Z5291 u103 103),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z2979,(R Z5990 u68 68),Z2979,Z2979⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4028 u8 8),(R Z7169 u64 64),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1534 93),(R Z4800 u8 8),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),(R Z5390 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3083,(R Z6178 u74 74),Z3083,Z3083⟩⟩,⟨⟨Z931,(R Z4272 u32 32),Z7625,Z931⟩,⟨Z1818,(R Z4875 u8 8),Z1818,Z1818⟩,⟨(R u113 Z2558 113),(R Z5535 u32 32),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3327,Z6412,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3645,Z6622,(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R Z4517 u32 32),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u56 Z2038 56),Z5196,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z2803,(R Z5744 u32 32),Z2803,Z2803⟩⟩,⟨⟨Z314,Z3868,(R (R Z6829 u68 68) u92 92),Z314⟩,⟨(R (R Z1407 u75 75) u92 92),Z4708,(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2284 76) 108),(R Z5329 u32 32),(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z2997,(R Z6024 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R Z747 u16 16),Z4124,(R Z7354 u75 75),(R Z747 u16 16)⟩,⟨(R u93 Z1592 93),(R Z4817 u8 8),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u80 Z2476 80),Z5433,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6222 u74 74),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z980,(R Z4326 u32 32),(R Z7725 u92 92),Z980⟩,⟨Z1847,(R Z4897 u8 8),Z1847,Z1847⟩,⟨(R u113 Z2614 113),Z5595,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3375,(R Z6446 u64 64),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u75 75),Z3707,(R Z6670 u64 64),(R (R Z139 u68 68) u75 75)⟩,⟨(R Z1198 u88 88),(R Z4541 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u45 Z2089 45),Z5219,(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨(R u56 Z2852 56),(R Z5830 u103 103),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z349 u103 103),(R Z3978 u8 8),(R Z6854 u68 68),(R Z349 u103 103)⟩,⟨(R u29 Z1477 29),(R Z4766 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2318 109),Z5353,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3026,Z6070,Z3026,Z3026⟩⟩,⟨⟨(R u80 Z817 80),Z4168,(R Z7514 u92 92),(R u80 Z817 80)⟩,⟨Z1712,(R Z4836 u8 8),Z1712,Z1712⟩,⟨(R u113 Z2509 113),(R Z5459 u32 32),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3237,(R Z6278 u75 75),Z3237,Z3237⟩⟩,⟨⟨Z998,Z4372,Z7761,Z998⟩,⟨(R u109 Z1906 109),Z5074,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2670,(R Z5653 u32 32),Z2670,Z2670⟩,⟨Z3458,(R Z6524 u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3536,(R Z6565 u64 64),(R u1 Z18 1)⟩,⟨(R u29 Z1044 29),(R Z4428 u32 32),Z7806,(R u29 Z1044 29)⟩,⟨Z1966,(R Z5107 u103 103),Z1966,Z1966⟩,⟨(R u56 Z2738 56),(R Z5710 u32 32),(R u56 Z2738 56),(R u56 Z2738 56)⟩⟩,⟨⟨Z257,Z3764,(R Z6706 u64 64),Z257⟩,⟨Z1321,(R Z4592 u103 103),Z1321,Z1321⟩,⟨(R u108 Z2176 108),(R (R Z5260 u32 32) u103 103),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z2958,(R Z5960 u68 68),Z2958,Z2958⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4006 u8 8) u32 32),Z7012,(R Z483 u12 12)⟩,⟨(R u29 Z1506 29),(R Z4787 u8 8),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2381,Z5376,Z2381,Z2381⟩,⟨Z3052,Z6134,Z3052,Z3052⟩⟩,⟨⟨Z907,(R Z4224 u103 103),(R Z7556 u64 64),Z907⟩,⟨Z1782,(R (R Z4858 u8 8) u32 32),Z1782,Z1782⟩,⟨(R u49 Z2530 49),Z5514,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3313,Z6386,Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3595,Z6596,(R u1 Z36 1)⟩,⟨(R u24 Z1108 24),Z4476,(R Z7848 u64 64),(R u24 Z1108 24)⟩,⟨Z1995,(R Z5146 u32 32),Z1995,Z1995⟩,⟨(R Z2782 u120 120),(R (R Z5729 u32 32) u103 103),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z289,Z3842,(R Z6798 u68 68),Z289⟩,⟨Z1364,Z4652,Z1364,Z1364⟩,⟨(R u108 Z2270 108),Z5313,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z2985,(R Z5998 u68 68),Z2985,Z2985⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4032 u8 8),(R (R Z7256 u64 64) u74 74),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1564 29),(R Z4804 u8 8),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2433 u103 103),Z5401,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R u108 Z3090 108),(R (R Z6192 u74 74) u92 92),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z936,Z4280,(R Z7691 u92 92),Z936⟩,⟨Z1824,(R (R Z4880 u8 8) u103 103),Z1824,Z1824⟩,⟨(R u49 Z2579 49),(R Z5540 u32 32),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3335,Z6420,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3654,(R Z6627 u64 64),(R u1 Z90 1)⟩,⟨(R u24 Z1154 24),(R (R Z4522 u32 32) u103 103),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u56 Z2047 56),Z5205,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z5751 u32 32),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z318,Z3876,(R (R Z6834 u68 68) u92 92),Z318⟩,⟨(R (R Z1411 u75 75) u92 92),(R Z4752 u8 8),(R (R Z1411 u75 75) u92 92),(R (R Z1411 u75 75) u92 92)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z5334,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3002,Z6030,Z3002,Z3002⟩⟩,⟨⟨(R u80 Z759 80),Z4133,(R Z7374 u75 75),(R u80 Z759 80)⟩,⟨(R u80 Z1642 80),(R Z4821 u8 8),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u80 Z2481 80),Z5440,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨(R (R Z3181 u46 46) u64 64),(R (R Z6232 u64 64) u74 74),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨Z984,Z4333,Z7735,Z984⟩,⟨(R u108 Z1855 108),Z5057,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2626,(R Z5601 u32 32),Z2626,Z2626⟩,⟨Z3412,(R Z6496 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3716,Z6678,(R Z165 u12 12)⟩,⟨(R u56 (R u24 Z1205 24) 56),(R Z4546 u32 32),(R u56 (R u24 Z1205 24) 56),(R u56 (R u24 Z1205 24) 56)⟩,⟨(R u109 Z2115 109),(R Z5224 u32 32),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R (R u56 Z2861 56) u64 64),Z5852,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u80 Z381 80),(R Z3984 u8 8),(R Z6859 u68 68),(R u80 Z381 80)⟩,⟨(R u93 Z1486 93),(R Z4770 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2322 109),Z5358,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3032,Z6084,Z3032,Z3032⟩⟩,⟨⟨(R u80 Z823 80),Z4190,(R (R Z7521 u64 64) u92 92),(R u80 Z823 80)⟩,⟨Z1734,(R Z4840 u8 8),Z1734,Z1734⟩,⟨(R u113 Z2513 113),Z5464,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3254,(R Z6288 u75 75),Z3254,Z3254⟩⟩,⟨⟨(R u24 Z1002 24),(R Z4378 u32 32),(R Z7768 u64 64),(R u24 Z1002 24)⟩,⟨Z1931,Z5079,Z1931,Z1931⟩,⟨(R Z2677 u120 120),(R Z5657 u32 32),(R Z2677 u120 120),(R Z2677 u120 120)⟩,⟨Z3464,(R (R Z6531 u64 64) u92 92),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3563,Z6570,(R u65 Z22 65)⟩,⟨Z1065,(R Z4440 u103 103),(R Z7811 u64 64),Z1065⟩,⟨Z1972,Z5129,Z1972,Z1972⟩,⟨(R u56 Z2748 56),(R Z5715 u32 32),(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z267,Z3774,(R Z6712 u64 64),Z267⟩,⟨Z1329,Z4604,Z1329,Z1329⟩,⟨Z2204,(R Z5265 u32 32),Z2204,Z2204⟩,⟨Z2965,(R (R Z5968 u68 68) u75 75),Z2965,Z2965⟩⟩,⟨⟨Z529,(R Z4012 u8 8),(R Z7030 u64 64),Z529⟩,⟨(R u29 Z1510 29),(R (R Z4791 u8 8) u103 103),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2385 45),Z5381,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3067,Z6146,Z3067,Z3067⟩⟩,⟨⟨Z922,Z4254,(R Z7582 u92 92),Z922⟩,⟨Z1789,(R Z4863 u8 8),Z1789,Z1789⟩,⟨(R u113 Z2550 113),Z5525,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3317,Z6396,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3632,Z6606,(R u1 Z40 1)⟩,⟨Z1127,Z4492,Z1127,Z1127⟩,⟨Z2001,Z5154,Z2001,Z2001⟩,⟨(R Z2786 u120 120),(R Z5733 u32 32),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z293,Z3852,(R (R Z6805 u64 64) u68 68),Z293⟩,⟨Z1370,Z4671,Z1370,Z1370⟩,⟨(R u108 Z2276 108),Z5317,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z2989,(R Z6008 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R (R Z693 u16 16) u46 46),(R Z4041 u8 8),(R (R Z7271 u64 64) u74 74),(R (R Z693 u16 16) u46 46)⟩,⟨(R u29 Z1568 29),(R Z4808 u8 8),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),Z5410,(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2458 u16 16) u44 44) u46 46) u64 64)⟩,⟨Z3105,(R Z6202 u74 74),Z3105,Z3105⟩⟩,⟨⟨Z962,Z4296,(R Z7699 u92 92),Z962⟩,⟨Z1831,(R Z4886 u8 8),Z1831,Z1831⟩,⟨(R u49 Z2590 49),Z5550,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3352,Z6432,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3672,Z6658,(R u1 Z100 1)⟩,⟨Z1167,(R Z4528 u32 32),Z1167,Z1167⟩,⟨(R (R Z2077 u103 103) u120 120),Z5209,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z5762 u103 103),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R Z323 u8 8),Z3880,(R Z6842 u68 68),(R Z323 u8 8)⟩,⟨Z1422,(R Z4756 u8 8),Z1422,Z1422⟩,⟨(R u45 Z2306 45),Z5340,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3007,(R Z6038 u75 75),Z3007,Z3007⟩⟩,⟨⟨(R u80 (R u76 Z808 76) 80),(R Z4145 u32 32),(R (R Z7396 u64 64) u75 75),(R u80 (R u76 Z808 76) 80)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4826 u8 8),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2497 49),(R Z5446 u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨Z3206,(R (R Z6252 u75 75) u92 92),Z3206,Z3206⟩⟩,⟨⟨Z989,(R Z4340 u103 103),(R Z7740 u64 64),Z989⟩,⟨(R Z1867 u68 68),(R Z5062 u32 32),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R u56 Z2646 56),(R Z5606 u32 32),(R u56 Z2646 56),(R u56 Z2646 56)⟩,⟨Z3422,(R Z6502 u92 92),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3733,Z6683,(R u1 Z195 1)⟩,⟨Z1254,(R Z4550 u32 32),Z1254,Z1254⟩,⟨(R u109 Z2128 109),Z5229,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2916,Z5883,Z2916,Z2916⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R Z3990 u8 8),(R Z6871 u68 68),(R (R Z402 u68 68) u88 88)⟩,⟨(R u93 Z1490 93),(R Z4774 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2326 109),(R Z5363 u32 32),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3038,Z6092,Z3038,Z3038⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4196,Z7529,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1749,(R Z4844 u8 8),Z1749,Z1749⟩,⟨(R u113 Z2517 113),Z5476,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3261,Z6352,Z3261,Z3261⟩⟩,⟨⟨(R u24 Z1006 24),Z4382,Z7773,(R u24 Z1006 24)⟩,⟨Z1940,Z5085,Z1940,Z1940⟩,⟨Z2681,(R Z5662 u32 32),Z2681,Z2681⟩,⟨Z3489,Z6538,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3575,Z6580,(R u65 Z26 65)⟩,⟨(R u93 Z1082 93),Z4452,(R Z7817 u64 64),(R u93 Z1082 93)⟩,⟨Z1976,Z5137,Z1976,Z1976⟩,⟨Z2768,(R Z5719 u32 32),Z2768,Z2768⟩⟩,⟨⟨Z277,Z3800,(R (R Z6758 u68 68) u74 74),Z277⟩,⟨(R (R Z1354 u74 74) u92 92),(R Z4624 u103 103),(R (R Z1354 u74 74) u92 92),(R (R Z1354 u74 74) u92 92)⟩,⟨(R Z2211 u44 44),Z5272,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z2973,(R Z5980 u68 68),Z2973,Z2973⟩⟩,⟨⟨(R Z534 u12 12),(R (R Z4020 u8 8) u103 103),Z7148,(R Z534 u12 12)⟩,⟨(R u93 Z1530 93),(R Z4796 u8 8),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2395 45),Z5385,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R (R Z3078 u44 44) u64 64),Z6158,(R (R Z3078 u44 44) u64 64),(R (R Z3078 u44 44) u64 64)⟩⟩,⟨⟨Z927,Z4265,Z7599,Z927⟩,⟨(R Z1813 u103 103),(R Z4869 u8 8),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2554 113),Z5531,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3321,(R Z6400 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3639,Z6614,(R u1 Z44 1)⟩,⟨Z1141,Z4511,Z1141,Z1141⟩,⟨Z2032,Z5191,Z2032,Z2032⟩,⟨(R u56 Z2793 56),(R Z5738 u32 32),(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z297,Z3859,(R Z6810 u68 68),Z297⟩,⟨Z1382,Z4691,Z1382,Z1382⟩,⟨(R u108 Z2280 108),Z5325,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z2993,(R Z6016 u68 68),Z2993,Z2993⟩⟩,⟨⟨(R Z722 u74 74),(R Z4045 u8 8),(R Z7312 u75 75),(R Z722 u74 74)⟩,⟨(R u93 Z1582 93),(R Z4813 u8 8),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u80 Z2470 80),Z5419,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6214 u74 74),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z970,Z4316,(R Z7710 u92 92),Z970⟩,⟨(R Z1843 u44 44),(R Z4892 u8 8),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u113 Z2604 113),Z5580,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3359,Z6440,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3682,Z6664,(R u1 Z104 1)⟩,⟨Z1193,(R Z4533 u32 32),Z1193,Z1193⟩,⟨(R (R Z2081 u103 103) u120 120),Z5213,(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z5782,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z340,Z3884,(R Z6846 u68 68),Z340⟩,⟨(R (R Z1438 u12 12) u32 32),(R Z4761 u8 8),(R (R Z1438 u12 12) u32 32),(R (R Z1438 u12 12) u32 32)⟩,⟨(R u109 Z2314 109),Z5345,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3018,(R Z6058 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u80 Z812 80),Z4152,Z7496,(R u80 Z812 80)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z4830 u8 8) u103 103),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2505 49),(R Z5455 u32 32),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3211,(R Z6262 u75 75),Z3211,Z3211⟩⟩,⟨⟨(R u24 Z994 24),Z4358,Z7746,(R u24 Z994 24)⟩,⟨(R u45 Z1885 45),Z5070,(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨Z2662,Z5640,Z2662,Z2662⟩,⟨Z3452,(R Z6514 u92 92),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3739,Z6690,(R u65 Z221 65)⟩,⟨(R u93 Z1286 93),Z4556,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2146,(R Z5236 u32 32),Z2146,Z2146⟩,⟨(R u113 Z2933 113),Z5935,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,(R Z3994 u8 8),(R (R Z6877 u64 64) u68 68),Z465⟩,⟨(R u93 Z1494 93),(R Z4778 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),(R Z5367 u32 32),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3044,(R Z6102 u74 74),Z3044,Z3044⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4204,Z7536,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1759,(R (R Z4849 u8 8) u32 32),Z1759,Z1759⟩,⟨(R u113 Z2521 113),(R Z5485 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3294,Z6366,Z3294,Z3294⟩⟩,⟨⟨Z1019,Z4401,(R Z7786 u64 64),Z1019⟩,⟨(R Z1948 u46 46),(R Z5091 u32 32),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u113 Z2708 113),Z5679,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3496,Z6550,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3505,Z6560,(R u1 Z8 1)⟩,⟨(R (R (R Z1040 u68 68) u88 88) u92 92),(R Z4425 u32 32),(R Z7796 u64 64),(R (R (R Z1040 u68 68) u88 88) u92 92)⟩,⟨Z1962,Z5101,Z1962,Z1962⟩,⟨Z2734,Z5707,Z2734,Z2734⟩⟩,⟨⟨Z247,Z3761,(R Z6700 u64 64),Z247⟩,⟨Z1304,Z4580,Z1304,Z1304⟩,⟨(R u108 Z2164 108),Z5256,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z2949,(R Z5951 u64 64),Z2949,Z2949⟩⟩,⟨⟨Z478,(R Z4002 u8 8),Z6951,Z478⟩,⟨(R u93 Z1499 93),(R Z4784 u8 8),(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),Z5373,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3049,(R Z6126 u92 92),Z3049,Z3049⟩⟩,⟨⟨Z901,(R Z4212 u32 32),Z7543,Z901⟩,⟨Z1765,(R (R Z4854 u8 8) u32 32),Z1765,Z1765⟩,⟨(R u49 Z2526 49),Z5507,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3306,Z6380,Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3589,Z6590,(R u65 Z32 65)⟩,⟨(R u24 Z1098 24),(R Z4469 u32 32),Z7844,(R u24 Z1098 24)⟩,⟨Z1990,(R Z5142 u32 32),Z1990,Z1990⟩,⟨Z2779,(R (R Z5725 u32 32) u103 103),Z2779,Z2779⟩⟩,⟨⟨Z286,Z3829,(R (R Z6771 u68 68) u75 75),Z286⟩,⟨(R (R Z1359 u74 74) u92 92),(R Z4644 u103 103),(R (R Z1359 u74 74) u92 92),(R (R Z1359 u74 74) u92 92)⟩,⟨(R u108 Z2223 108),Z5301,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z2982,(R Z5992 u68 68),Z2982,Z2982⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z4029 u8 8),(R Z7207 u74 74),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1535 93),(R Z4801 u8 8),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2420 109),(R Z5391 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨(R u108 Z3084 108),(R Z6180 u74 74),(R u108 Z3084 108),(R u108 Z3084 108)⟩⟩,⟨⟨Z932,Z4273,(R Z7629 u64 64),Z932⟩,⟨Z1819,(R (R Z4876 u8 8) u103 103),Z1819,Z1819⟩,⟨Z2575,(R Z5536 u32 32),Z2575,Z2575⟩,⟨Z3328,Z6414,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u74 74),Z3647,Z6624,(R (R Z87 u68 68) u74 74)⟩,⟨Z1146,(R Z4518 u32 32),Z1146,Z1146⟩,⟨Z2041,(R Z5197 u32 32),Z2041,Z2041⟩,⟨Z2807,(R Z5745 u32 32),Z2807,Z2807⟩⟩,⟨⟨Z315,Z3873,(R (R Z6830 u68 68) u92 92),Z315⟩,⟨(R Z1408 u92 92),Z4724,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u108 Z2285 108),Z5330,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z2998,(R (R Z6026 u64 64) u68 68),Z2998,Z2998⟩⟩,⟨⟨(R Z748 u16 16),Z4128,(R Z7356 u75 75),(R Z748 u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z4818 u8 8) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u108 Z2478 108),Z5434,(R u108 Z2478 108),(R u108 Z2478 108)⟩,⟨Z3158,(R Z6224 u74 74),Z3158,Z3158⟩⟩,⟨⟨Z981,(R Z4328 u32 32),(R (R Z7731 u64 64) u92 92),Z981⟩,⟨(R u108 Z1849 108),(R Z4901 u8 8),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u113 Z2615 113),(R Z5598 u32 32),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3382,(R Z6448 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3708,(R Z6672 u64 64),(R (R Z162 u8 8) u12 12)⟩,⟨(R Z1199 u88 88),(R Z4543 u32 32),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u45 Z2090 45),Z5220,(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u56 (R u24 Z2853 24) 56),(R Z5831 u103 103),(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z350 u103 103),(R Z3979 u8 8),(R (R Z6855 u64 64) u68 68),(R Z350 u103 103)⟩,⟨(R u29 Z1483 29),(R Z4767 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2319 109),Z5354,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3029,Z6078,Z3029,Z3029⟩⟩,⟨⟨(R u80 (R u76 Z820 76) 80),Z4180,(R Z7516 u92 92),(R u80 (R u76 Z820 76) 80)⟩,⟨Z1723,(R Z4837 u8 8),Z1723,Z1723⟩,⟨(R u113 Z2510 113),(R Z5461 u32 32),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3242,(R Z6280 u75 75),Z3242,Z3242⟩⟩,⟨⟨Z999,Z4373,(R Z7762 u64 64),Z999⟩,⟨(R Z1920 u103 103),Z5076,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2674,(R Z5654 u32 32),Z2674,Z2674⟩,⟨Z3460,(R Z6526 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z6566 u64 64),(R u65 Z19 65)⟩,⟨(R u29 Z1050 29),Z4429,(R Z7807 u64 64),(R u29 Z1050 29)⟩,⟨Z1967,Z5114,Z1967,Z1967⟩,⟨(R u56 Z2745 56),(R Z5711 u32 32),(R u56 Z2745 56),(R u56 Z2745 56)⟩⟩,⟨⟨Z264,Z3765,(R Z6708 u64 64),Z264⟩,⟨Z1322,Z4596,Z1322,Z1322⟩,⟨(R Z2187 u74 74),(R Z5261 u32 32),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨Z2959,(R (R Z5962 u68 68) u74 74),Z2959,Z2959⟩⟩,⟨⟨Z524,(R (R Z4007 u8 8) u32 32),(R Z7015 u64 64),Z524⟩,⟨(R u29 Z1507 29),(R (R Z4788 u8 8) u32 32),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨Z2382,Z5377,Z2382,Z2382⟩,⟨Z3054,Z6136,Z3054,Z3054⟩⟩,⟨⟨Z908,Z4228,Z7559,Z908⟩,⟨Z1783,(R Z4859 u8 8),Z1783,Z1783⟩,⟨(R u49 Z2531 49),(R Z5521 u32 32),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3314 u120 120),Z6390,(R Z3314 u120 120),(R Z3314 u120 120)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3596,(R Z6598 u64 64),(R u1 Z37 1)⟩,⟨(R u24 Z1109 24),(R Z4484 u103 103),(R Z7852 u64 64),(R u24 Z1109 24)⟩,⟨Z1996,(R Z5147 u32 32),Z1996,Z1996⟩,⟨(R Z2783 u120 120),(R (R Z5730 u32 32) u103 103),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z290,Z3843,(R Z6800 u68 68),Z290⟩,⟨Z1367,Z4656,Z1367,Z1367⟩,⟨(R u108 Z2271 108),Z5314,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z2986,(R Z5999 u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4037 u8 8),(R Z7257 u74 74),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),(R (R Z4805 u8 8) u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,Z5403,Z2435,Z2435⟩,⟨(R u108 Z3092 108),(R Z6194 u74 74),(R u108 Z3092 108),(R u108 Z3092 108)⟩⟩,⟨⟨Z957,(R Z4284 u103 103),(R Z7693 u92 92),Z957⟩,⟨Z1825,(R (R Z4881 u8 8) u103 103),Z1825,Z1825⟩,⟨(R u49 Z2587 49),(R Z5541 u32 32),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3337,Z6426,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3656,(R Z6628 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1155 24),(R (R Z4524 u32 32) u103 103),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z2069,Z5206,Z2069,Z2069⟩,⟨(R Z2835 u120 120),(R Z5752 u32 32),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z319,Z3877,(R (R (R Z6838 u64 64) u68 68) u92 92),Z319⟩,⟨(R Z1412 u75 75),(R Z4753 u8 8),(R Z1412 u75 75),(R Z1412 u75 75)⟩,⟨(R u108 Z2289 108),Z5335,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3003,Z6032,Z3003,Z3003⟩⟩,⟨⟨(R Z776 u75 75),Z4136,(R (R Z7376 u64 64) u75 75),(R Z776 u75 75)⟩,⟨(R u80 Z1648 80),(R Z4823 u8 8),(R u80 Z1648 80),(R u80 Z1648 80)⟩,⟨(R u49 Z2490 49),Z5441,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z6238 u75 75),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨Z985,Z4334,Z7736,Z985⟩,⟨Z1856,Z5058,Z1856,Z1856⟩,⟨Z2628,(R Z5602 u32 32),Z2628,Z2628⟩,⟨Z3413,(R Z6498 u92 92),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3718,Z6680,(R (R Z166 u8 8) u12 12)⟩,⟨(R u56 (R u24 Z1208 24) 56),(R Z4547 u32 32),(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨(R u109 Z2116 109),Z5225,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2893,Z5866,Z2893,Z2893⟩⟩,⟨⟨Z383,(R Z3986 u8 8),(R Z6860 u68 68),Z383⟩,⟨(R u93 Z1487 93),(R Z4771 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2323 109),Z5360,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3034,Z6086,Z3034,Z3034⟩⟩,⟨⟨(R u80 Z827 80),Z4192,Z7523,(R u80 Z827 80)⟩,⟨Z1735,(R (R Z4841 u8 8) u103 103),Z1735,Z1735⟩,⟨(R u113 Z2514 113),(R Z5465 u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3258,(R (R Z6290 u64 64) u75 75),Z3258,Z3258⟩⟩,⟨⟨Z1003,(R Z4379 u32 32),Z7770,Z1003⟩,⟨Z1934,(R Z5080 u103 103),Z1934,Z1934⟩,⟨Z2678,(R Z5658 u32 32),Z2678,Z2678⟩,⟨Z3465,(R (R Z6532 u64 64) u92 92),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3564,Z6572,(R u65 Z23 65)⟩,⟨(R u93 Z1070 93),Z4444,Z7812,(R u93 Z1070 93)⟩,⟨Z1973,(R Z5130 u103 103),Z1973,Z1973⟩,⟨(R u56 Z2749 56),(R Z5716 u32 32),(R u56 Z2749 56),(R u56 Z2749 56)⟩⟩,⟨⟨(R Z268 u8 8),Z3793,(R (R Z6754 u68 68) u74 74),(R Z268 u8 8)⟩,⟨Z1330,Z4612,Z1330,Z1330⟩,⟨Z2205,(R Z5266 u32 32),Z2205,Z2205⟩,⟨Z2968,(R Z5974 u68 68),Z2968,Z2968⟩⟩,⟨⟨Z530,(R Z4013 u8 8),Z7087,Z530⟩,⟨(R u93 Z1527 93),(R Z4792 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2386 45),(R Z5382 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R (R Z3073 u44 44) u64 64),Z6150,(R (R Z3073 u44 44) u64 64),(R (R Z3073 u44 44) u64 64)⟩⟩,⟨⟨Z923,Z4256,(R Z7583 u92 92),Z923⟩,⟨Z1791,(R Z4866 u8 8),Z1791,Z1791⟩,⟨(R u113 Z2551 113),Z5526,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3318,(R Z6397 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,Z6608,(R u1 Z41 1)⟩,⟨Z1128,Z4496,Z1128,Z1128⟩,⟨Z2002,Z5162,Z2002,Z2002⟩,⟨Z2787,(R Z5735 u32 32),Z2787,Z2787⟩⟩,⟨⟨Z294,Z3854,(R (R Z6807 u68 68) u92 92),Z294⟩,⟨Z1376,Z4676,Z1376,Z1376⟩,⟨(R u108 (R u76 Z2277 76) 108),Z5318,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z2990,(R Z6010 u68 68),Z2990,Z2990⟩⟩,⟨⟨(R (R Z694 u16 16) u46 46),(R Z4042 u8 8),(R Z7285 u74 74),(R (R Z694 u16 16) u46 46)⟩,⟨(R u29 Z1569 29),(R Z4810 u8 8),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R (R (R Z2459 u16 16) u46 46) u64 64),Z5411,(R (R (R Z2459 u16 16) u46 46) u64 64),(R (R (R Z2459 u16 16) u46 46) u64 64)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6204 u74 74),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z967,Z4306,(R (R Z7704 u64 64) u92 92),Z967⟩,⟨Z1834,(R Z4887 u8 8),Z1834,Z1834⟩,⟨(R u49 Z2591 49),(R Z5561 u103 103),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3353,Z6434,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3675,Z6659,(R u1 Z101 1)⟩,⟨Z1174,(R Z4529 u32 32),Z1174,Z1174⟩,⟨(R Z2078 u103 103),Z5210,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R Z2839 u103 103),(R Z5765 u103 103),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z329,Z3881,(R Z6843 u68 68),Z329⟩,⟨Z1428,(R (R Z4757 u8 8) u32 32),Z1428,Z1428⟩,⟨(R u45 Z2309 45),(R Z5341 u32 32),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3008,Z6046,Z3008,Z3008⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),(R Z4146 u32 32),(R Z7490 u92 92),(R u80 (R u76 Z809 76) 80)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4827 u8 8) u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2498 49),Z5448,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3207,(R Z6254 u75 75),Z3207,Z3207⟩⟩,⟨⟨(R u24 Z990 24),Z4346,Z7742,(R u24 Z990 24)⟩,⟨Z1871,Z5064,Z1871,Z1871⟩,⟨(R u56 Z2647 56),(R Z5607 u32 32),(R u56 Z2647 56),(R u56 Z2647 56)⟩,⟨Z3424,(R Z6504 u92 92),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3735,Z6684,(R u1 Z201 1)⟩,⟨(R u29 Z1255 29),(R Z4551 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2133,Z5232,Z2133,Z2133⟩,⟨(R u113 Z2921 113),(R Z5890 u75 75),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u1 Z408 1),(R Z3991 u8 8),(R Z6872 u68 68),(R u1 Z408 1)⟩,⟨(R u93 Z1491 93),(R Z4775 u8 8),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2328 109),(R Z5364 u32 32),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3041,Z6094,Z3041,Z3041⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4197,(R Z7530 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1751,(R Z4846 u8 8),Z1751,Z1751⟩,⟨(R u113 Z2518 113),Z5478,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3263,(R Z6358 u92 92),Z3263,Z3263⟩⟩,⟨⟨(R u24 Z1007 24),Z4383,Z7774,(R u24 Z1007 24)⟩,⟨Z1943,Z5086,Z1943,Z1943⟩,⟨(R u49 Z2682 49),(R Z5664 u103 103),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3491,Z6540,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3581,Z6582,(R u65 Z27 65)⟩,⟨(R u93 Z1083 93),Z4460,Z7835,(R u93 Z1083 93)⟩,⟨Z1983,(R Z5138 u32 32),Z1983,Z1983⟩,⟨Z2769,(R Z5720 u32 32),Z2769,Z2769⟩⟩,⟨⟨Z281,Z3801,(R (R Z6766 u68 68) u75 75),Z281⟩,⟨(R Z1355 u92 92),(R Z4628 u103 103),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R Z2212 u44 44),Z5276,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2975,(R (R Z5986 u68 68) u92 92),Z2975,Z2975⟩⟩,⟨⟨(R Z536 u12 12),(R Z4022 u8 8),(R Z7151 u64 64),(R Z536 u12 12)⟩,⟨(R u93 Z1531 93),(R Z4797 u8 8),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2396 45),Z5387,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3079,Z6162,Z3079,Z3079⟩⟩,⟨⟨Z928,(R Z4269 u32 32),Z7607,Z928⟩,⟨(R Z1814 u103 103),(R Z4871 u8 8),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2555 113),(R Z5532 u32 32),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3323,(R Z6406 u92 92),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3641,Z6616,(R u1 Z45 1)⟩,⟨(R Z1142 u88 88),Z4512,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u56 Z2033 56),Z5192,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u56 Z2795 56),(R Z5740 u32 32),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z298,Z3860,(R Z6812 u68 68),Z298⟩,⟨Z1383,Z4692,Z1383,Z1383⟩,⟨(R u108 (R u76 Z2281 76) 108),Z5326,(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z2994,(R Z6018 u68 68),Z2994,Z2994⟩⟩,⟨⟨Z724,(R Z4046 u8 8),(R Z7323 u75 75),Z724⟩,⟨(R u93 Z1583 93),(R Z4814 u8 8),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u108 Z2472 108),(R Z5420 u32 32),(R u108 Z2472 108),(R u108 Z2472 108)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R Z6216 u74 74),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z971,Z4318,(R (R Z7711 u64 64) u92 92),Z971⟩,⟨(R Z1844 u44 44),(R Z4893 u8 8),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2605 113),Z5585,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3370,Z6442,Z3370,Z3370⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z6666,(R u65 Z126 65)⟩,⟨(R Z1195 u88 88),(R Z4534 u32 32),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R Z2082 u120 120),(R Z5214 u103 103),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u56 Z2846 56),Z5786,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z343,Z3885,(R (R Z6847 u64 64) u68 68),Z343⟩,⟨(R u29 Z1468 29),(R Z4762 u8 8),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2315 109),Z5347,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3021,Z6062,Z3021,Z3021⟩⟩,⟨⟨(R u80 (R u76 Z814 76) 80),Z4156,(R Z7500 u64 64),(R u80 (R u76 Z814 76) 80)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z4831 u8 8),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2506 113),(R (R Z5456 u32 32) u103 103),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3232 u64 64),(R Z6270 u75 75),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u24 Z995 24),Z4362,(R Z7747 u64 64),(R u24 Z995 24)⟩,⟨(R u45 Z1886 45),Z5071,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨Z2663,Z5644,Z2663,Z2663⟩,⟨Z3454,(R Z6518 u92 92),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3756,Z6692,(R u65 Z226 65)⟩,⟨(R u93 Z1287 93),(R Z4560 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2156,(R Z5247 u32 32),Z2156,Z2156⟩,⟨(R u113 Z2934 113),Z5939,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,(R Z3995 u8 8),(R (R Z6880 u64 64) u68 68),Z466⟩,⟨(R u93 Z1495 93),(R Z4779 u8 8),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),(R Z5368 u32 32),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3045,(R Z6106 u75 75),Z3045,Z3045⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4206,(R Z7538 u64 64),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1760,(R (R Z4850 u8 8) u32 32),Z1760,Z1760⟩,⟨Z2522,Z5496,Z2522,Z2522⟩,⟨Z3296,Z6368,Z3296,Z3296⟩⟩,⟨⟨(R (R (R Z1036 u68 68) u88 88) u92 92),Z4404,Z7789,(R (R (R Z1036 u68 68) u88 88) u92 92)⟩,⟨(R Z1950 u46 46),Z5092,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u113 Z2713 113),(R Z5685 u103 103),(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3498,Z6552,Z3498,Z3498⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41802 ok41802)
