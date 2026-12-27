import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s22571 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3416479) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 882790748511567884) (lf 1368103) (lf 1368103)) (node (lf 96718788228421268288241712) (lf 1062927584633487374) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15772246187)) (node (node (lf 110512261243017) (lf 109962706092076) (lf 110512261243017) (lf 110512261243017)) (node (lf 24741897609229) (lf 1130537658029604902) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832738501) (lf 9076545771971115532324) (lf 14832738501) (lf 14832738501)) (lf 9298262528114529304756)) (node (node (lf 99516071190661) (lf 6420223628153316507676) (lf 99516071190661) (lf 99516071190661)) (node (lf 93091568025198314593337364) (lf 1099009161364930670) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12691792317210438565912) (lf 1071986461069115440) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3162371)) (node (node (lf 5973155865) (lf 116560312827956) (lf 5973155865) (lf 5973155865)) (node (lf 516147) (lf 8707745983091911983112) (lf 516147) (lf 516147)) (lf 17248821469) (lf 3391803))) (node (node (node (lf 1409392645) (lf 95667712540696) (lf 1409392645) (lf 1409392645)) (node (lf 1384489) (lf 1071934784895041550) (lf 1384489) (lf 1384489)) (node (lf 117111478853765) (lf 81369766428692) (lf 117111478853765) (lf 117111478853765)) (lf 8523735087)) (node (node (lf 42334217805837) (lf 105565330604086) (lf 42334217805837) (lf 42334217805837)) (node (lf 1062952877763674252) (lf 134150821412912) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1728595) (lf 9076680879959936892964) (lf 1728595) (lf 1728595)) (lf 1040507)) (node (node (lf 30238650343447) (lf 6420223629252828135454) (lf 30238650343447) (lf 30238650343447)) (node (lf 9002857885867424645268) (lf 639585917098639368) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 2056415) (lf 1071964470836396100) (lf 2056415) (lf 2056415)) (lf 3260681)) (node (node (lf 1269907) (lf 9371900858127027437632) (lf 1269907) (lf 1269907)) (node (lf 1400987) (lf 9445831918823750402056) (lf 1400987) (lf 1400987)) (lf 7047258149) (lf 3457357))) (node (node (node (lf 1105927) (lf 123155772080156) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 882790749182656534) (lf 57727112224777) (lf 57727112224777)) (node (lf 1646665) (lf 738672808166719510) (lf 1646665) (lf 1646665)) (lf 8657952817)) (node (node (lf 3154370575) (lf 1671244) (lf 3154370575) (lf 3154370575)) (node (lf 1071961176664260774) (lf 1071964473856475204) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 117112149942421) (lf 1044926379994775590) (lf 117112149942421) (lf 117112149942421)) (lf 9335178535360133824700)) (node (node (lf 100615582834823) (lf 7527046293573482151976) (lf 100615582834823) (lf 100615582834823)) (node (lf 135802102669463) (lf 675614716802023432) (lf 135802102669463) (lf 135802102669463)) (node (lf 8389369885) (lf 1099008059235991640) (lf 8389369885) (lf 8389369885)) (lf 3522845)) (node (node (lf 999886538786652302) (lf 139654889193596) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953559197) (lf 828739303156154380) (lf 12953559197) (lf 12953559197)) (lf 9003074085041038983332) (lf 3359067))) (node (node (node (lf 1368199) (lf 139648580960286) (lf 1368199) (lf 1368199)) (node (lf 1044936279962468516) (lf 1062939682415673380) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15772262603) (lf 8707908120375079010326) (lf 15772262603) (lf 15772262603)) (lf 2007157)) (node (node (lf 7748434236364146507923) (lf 94568200896536) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1130534363923857512) (lf 1466419) (lf 1466419)) (node (lf 12618104422856248672278) (lf 1044936275599491120) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023841345)) (node (node (lf 1677910037) (lf 112161729380396) (lf 1677910037) (lf 1677910037)) (node (lf 11511025036863824265240) (lf 747672308155727880) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 778327) (lf 3326247)) (node (node (lf 1351717) (lf 1062934733338279944) (lf 1351717) (lf 1351717)) (node (lf 8523341871) (lf 747675606690611214) (lf 8523341871) (lf 8523341871)) (lf 1892519) (lf 3408241)))) (node (node (node (node (lf 1106053) (lf 3539325) (lf 1106053) (lf 1106053)) (node (lf 10847144907794660253702) (lf 1062934733606715404) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 1153027620231151800) (lf 9076870019049658892302) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 8389500973)) (node (node (lf 7379454317793297612932) (lf 138550008840236) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 1153059504457252902) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306960629957) (lf 1044925280483147812) (lf 130306960629957) (lf 130306960629957)) (lf 13798732086116386390102)) (node (node (lf 117108525670533) (lf 7527046286976412385308) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702322573461) (lf 1153059509289091182) (lf 134702322573461) (lf 134702322573461)) (node (lf 778333) (lf 1108016358136594480) (lf 778333) (lf 778333)) (lf 3260675)) (node (node (lf 101715094462601) (lf 7896107283534492270646) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564861) (lf 1062924286098604040) (lf 1564861) (lf 1564861)) (lf 1594336947366314084) (lf 3375425))) (node (node (node (lf 4630683653) (lf 116558433779736) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241189) (lf 1130494775867523092) (lf 57727112241189) (lf 57727112241189)) (node (lf 954875284611965060) (lf 8560172037099036901396) (lf 954875284611965060) (lf 954875284611965060)) (lf 140203773452463)) (node (node (lf 112710479093899) (lf 139650191573046) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189316623) (lf 140754333728816) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916691) (lf 1071946878650351652) (lf 14295916691) (lf 14295916691)) (lf 2056427)) (node (node (lf 47832447049751) (lf 98966650126366) (lf 47832447049751) (lf 47832447049751)) (node (lf 65424767508519) (lf 8707502788712033533960) (lf 65424767508519) (lf 65424767508519)) (node (lf 1728667) (lf 8781695121958818873412) (lf 1728667) (lf 1728667)) (lf 3195149)) (node (node (lf 85837127663780156267462668) (lf 138551351017536) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 738667307924226060) (lf 1548349) (lf 1548349)) (lf 7852564517) (lf 3457359))) (node (node (node (lf 1543626759) (lf 92369580261406) (lf 1543626759) (lf 1543626759)) (node (lf 57728185999369) (lf 1062934734277804054) (lf 57728185999369) (lf 57728185999369)) (node (lf 57730333745161) (lf 82469278056470) (lf 57730333745161) (lf 57730333745161)) (lf 8657903665)) (node (node (lf 86871016292486) (lf 139652204838996) (lf 86871016292486) (lf 86871016292486)) (node (lf 8781505959233624260750) (lf 1153029267149291588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 134704470204565) (lf 828753596807315494) (lf 134704470204565) (lf 134704470204565)) (lf 115457138711704186634616894)) (node (node (lf 118208171532435) (lf 7896026211044618059816) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651925158) (lf 9076473698983914684424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1153056753127964760) (lf 15101304989) (lf 15101304989)) (lf 3244321)) (node (node (lf 2080612377) (lf 738675560167014408) (lf 2080612377) (lf 2080612377)) (node (lf 16980091061) (lf 1062926485121859596) (lf 16980091061) (lf 16980091061)) (lf 7047274535) (lf 3375457))) (node (node (node (lf 40134926082057) (lf 100066832859176) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044936279962452104) (lf 91269867372582) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928551710789) (lf 9445795897723312766998) (lf 59928551710789) (lf 59928551710789)) (lf 13724904574675183108148)) (node (node (lf 46732801187861) (lf 100065759117336) (lf 46732801187861) (lf 46732801187861)) (node (lf 16308936883) (lf 1130538761970434152) (lf 16308936883) (lf 16308936883)) (node (lf 16577716439) (lf 1062957271447273520) (lf 16577716439) (lf 16577716439)) (lf 8658067553)) (node (node (lf 3825410071) (lf 7084369475098456277038) (lf 3825410071) (lf 3825410071)) (node (lf 101717107974297) (lf 8707610875103090622472) (lf 101717107974297) (lf 101717107974297)) (lf 778271) (lf 3457327)) (node (node (lf 10773348923201055662084) (lf 1098963530357309448) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 12953575583) (lf 8781397854696597929998) (lf 12953575583) (lf 12953575583)) (lf 128108474212521) (lf 3277173)))) (node (node (node (node (lf 1204359) (lf 3441023) (lf 1204359) (lf 1204359)) (node (lf 100616656707719) (lf 1153059502712422412) (lf 100616656707719) (lf 100616656707719)) (node (lf 1613893) (lf 738671705970737172) (lf 1613893) (lf 1613893)) (lf 139104127393965)) (node (node (lf 9597722763) (lf 1425454) (lf 9597722763) (lf 9597722763)) (node (lf 90673421184014633310388236) (lf 10402594864) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 183624750678030) (lf 1107975676205858852) (lf 183624750678030) (lf 183624750678030)) (lf 140204310323415)) (node (node (lf 7822122132367603810436) (lf 100066027552796) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 134702591025317) (lf 1153059509691744372) (lf 134702591025317) (lf 134702591025317)) (node (lf 680011) (lf 1153056753127964720) (lf 680011) (lf 680011)) (lf 3416479)) (node (node (lf 101165338640532) (lf 138550679928886) (lf 101165338640532) (lf 101165338640532)) (node (lf 2056381) (lf 8707908112678497615880) (lf 2056381) (lf 2056381)) (lf 1925351) (lf 3547567))) (node (node (node (lf 11074084997) (lf 139648178307096) (lf 11074084997) (lf 11074084997)) (node (lf 31338833174537) (lf 1044920335634071572) (lf 31338833174537) (lf 31338833174537)) (node (lf 15503909065) (lf 1153002877057957908) (lf 15503909065) (lf 15503909065)) (lf 139654017663150)) (node (node (lf 774704907278172292) (lf 117660629778496) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91277957943850287122169894) (lf 1062950677531951160) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1744981) (lf 9003056033251550101540) (lf 1744981) (lf 1744981)) (lf 114852675792889672658288700)) (node (node (lf 84023517546404981246148614) (lf 116558836432926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65424633159703) (lf 666607514862911496) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810525) (lf 9076861041537218084932) (lf 1810525) (lf 1810525)) (lf 3244303)) (node (node (lf 990878240020267148) (lf 139651667968076) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4094074925) (lf 747674507178983436) (lf 4094074925) (lf 4094074925)) (lf 15638241477) (lf 3359063))) (node (node (node (lf 10134560903) (lf 100066161770526) (lf 10134560903) (lf 10134560903)) (node (lf 101716168335497) (lf 747687708499165220) (lf 101716168335497) (lf 101716168335497)) (node (lf 1908937) (lf 8781478923887937257494) (lf 1908937) (lf 1908937)) (lf 7986913395)) (node (node (lf 783713206178758790) (lf 2080894) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 35737416622121) (lf 129752774836312) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 8707745999584586399782) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 140204310388959)) (node (node (lf 118209782210711) (lf 116559507521576) (lf 118209782210711) (lf 118209782210711)) (node (lf 9076653868811560468630) (lf 6789140484234552836104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16980353229) (lf 9445795942803289505896) (lf 16980353229) (lf 16980353229)) (lf 3260709)) (node (node (lf 6509813785) (lf 137997836484616) (lf 6509813785) (lf 6509813785)) (node (lf 1564735) (lf 7231799294908138962958) (lf 1564735) (lf 1564735)) (lf 16577798375) (lf 3195235))) (node (node (node (lf 79791760605869319544422404) (lf 116559507521576) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11611234443) (lf 91269867700262) (lf 11611234443) (lf 11611234443)) (node (lf 12249124496039062568972) (lf 9445840933719586553878) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 139104664461525)) (node (node (lf 99516071190675) (lf 105563317338136) (lf 99516071190675) (lf 99516071190675)) (node (lf 1482805) (lf 1130534364192292972) (lf 1482805) (lf 1482805)) (node (lf 53332287348821) (lf 127550328864816) (lf 53332287348821) (lf 53332287348821)) (lf 141304359002305)) (node (node (lf 48932092846103) (lf 9371846805035894243374) (lf 48932092846103) (lf 48932092846103)) (node (lf 106115288703145) (lf 74772696662024) (lf 106115288703145) (lf 106115288703145)) (lf 15101321375) (lf 3359031)) (node (node (lf 125906229469349) (lf 1153006725885853704) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325175) (lf 1152999578522746894) (lf 17114325175) (lf 17114325175)) (lf 1049465172316979368) (lf 3277175)))) (node (node (node (node (lf 872488965) (lf 85772107743256) (lf 872488965) (lf 872488965)) (node (lf 1035927981531660455) (lf 1044920335231418382) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 11953940561512800755716) (lf 7231871355800711905300) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 1135037413930401964)) (node (node (lf 13624270987) (lf 112162266251316) (lf 13624270987) (lf 13624270987)) (node (lf 130303739076749) (lf 129752774836272) (lf 130303739076749) (lf 130303739076749)) (node (lf 15101173961) (lf 8707691955289546227748) (lf 15101173961) (lf 15101173961)) (lf 1144050111280234678)) (node (node (lf 7822230220957885309060) (lf 112160655638556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9002857885867424759972) (lf 630578720528236552) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 2056413) (lf 8707908139066776682552) (lf 2056413) (lf 2056413)) (lf 3383707)) (node (node (lf 237595) (lf 9371864829330008408128) (lf 237595) (lf 237595)) (node (lf 2056383) (lf 8781713103371979554824) (lf 2056383) (lf 2056383)) (lf 1876069) (lf 3260741))) (node (node (node (lf 13221601413) (lf 95667980976156) (lf 13221601413) (lf 13221601413)) (node (lf 26940786647049) (lf 1130534358286712852) (lf 26940786647049) (lf 26940786647049)) (node (lf 14362935430) (lf 9076861015148939018260) (lf 14362935430) (lf 14362935430)) (lf 8657952877)) (node (node (lf 7527046286980775231620) (lf 139650862661696) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 131403384971407) (lf 1044942876092203076) (lf 131403384971407) (lf 131403384971407)) (node (lf 64327135043605) (lf 9445840941416167948324) (lf 64327135043605) (lf 64327135043605)) (lf 141304224653501)) (node (node (lf 118207768879251) (lf 139648580960286) (lf 118207768879251) (lf 118207768879251)) (node (lf 101717107957927) (lf 9076464691784659927048) (lf 101717107957927) (lf 101717107957927)) (node (lf 6510321693) (lf 1071984262045827160) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 1302559) (lf 139652204838996) (lf 1302559) (lf 1302559)) (node (lf 8389107757) (lf 1044912086343614476) (lf 8389107757) (lf 8389107757)) (lf 15906676901) (lf 3178841))) (node (node (node (lf 11208351879) (lf 116558836432926) (lf 11208351879) (lf 11208351879)) (node (lf 128105521160357) (lf 882795697320525860) (lf 128105521160357) (lf 128105521160357)) (node (lf 13490495625) (lf 1062931982679998486) (lf 13490495625) (lf 13490495625)) (lf 16577880275)) (node (node (lf 12013707411) (lf 6420223625954293252120) (lf 12013707411) (lf 12013707411)) (node (lf 3288703017) (lf 140754333728856) (lf 3288703017) (lf 3288703017)) (node (lf 65426915254295) (lf 8707908129171172032550) (lf 65426915254295) (lf 65426915254295)) (lf 9408965512754617893054)) (node (node (lf 7896026202252887867526) (lf 7896017206044386557996) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 31339772813337) (lf 8707601867903835865096) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510338135) (lf 9076870070726705397868) (lf 6510338135) (lf 6510338135)) (lf 3211559)) (node (node (lf 6510092317) (lf 85221278679048) (lf 6510092317) (lf 6510092317)) (node (lf 8523358271) (lf 738668407435853838) (lf 8523358271) (lf 8523358271)) (lf 1958119) (lf 3309929))) (node (node (node (lf 110511187370119) (lf 95669054717996) (lf 110511187370119) (lf 110511187370119)) (node (lf 1053937981860438154) (lf 1062940781927301158) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 15906480331) (lf 747687704002871332) (lf 15906480331) (lf 15906480331)) (lf 1135041812513980628)) (node (node (lf 117110136283283) (lf 117657945423896) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 1108015261108060268) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348761) (lf 135247849783344) (lf 53332287348761) (lf 53332287348761)) (lf 141304291885248)) (node (node (lf 31337759285257) (lf 139649654702126) (lf 31337759285257) (lf 31337759285257)) (node (lf 864792845495992488) (lf 1107960283043069960) (lf 864792845495992488) (lf 864792845495992488)) (lf 1843297) (lf 3211577)) (node (node (lf 1026919682631073957) (lf 738675560435449868) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 9371810785588483047582) (lf 8707745986390446866446) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15906726091) (lf 3187075))))) (node (node (node (node (node (lf 155655) (lf 3441021) (lf 155655) (lf 155655)) (node (lf 30239724216359) (lf 85221547114508) (lf 30239724216359) (lf 30239724216359)) (node (lf 141300197744825) (lf 1071934784022446094) (lf 141300197744825) (lf 141300197744825)) (lf 1941613)) (node (node (lf 756688309476966532) (lf 112161729380396) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 26941055082509) (lf 1107976778201088038) (lf 26941055082509) (lf 26941055082509)) (node (lf 15906480325) (lf 828752495148138532) (lf 15906480325) (lf 15906480325)) (lf 1135041811574325428)) (node (node (lf 117108257235077) (lf 6715371533333206204444) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740197) (lf 1130537662861443182) (lf 101716973740197) (lf 101716973740197)) (node (lf 12691760790363645214744) (lf 1099008059235991600) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3195139)) (node (node (lf 48932092846089) (lf 139650057355316) (lf 48932092846089) (lf 48932092846089)) (node (lf 516139) (lf 8781532959386884407304) (lf 516139) (lf 516139)) (lf 140752589668572) (lf 3473723))) (node (node (node (lf 2483134469) (lf 98966247473176) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663461) (lf 1130534357884059662) (lf 26940786663461) (lf 26940786663461)) (node (lf 125908377247941) (lf 7231952420594004721684) (lf 125908377247941) (lf 125908377247941)) (lf 909359)) (node (node (lf 9887652997285959254020) (lf 116560447045686) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 8707709974640019669132) (lf 138005084799024) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5839167571) (lf 9445615761434799013924) (lf 5839167571) (lf 5839167571)) (lf 2072827)) (node (node (lf 47830836387863) (lf 7084306415907579953182) (lf 47830836387863) (lf 47830836387863)) (node (lf 1499191) (lf 7231763262812585050120) (lf 1499191) (lf 1499191)) (node (lf 1826971) (lf 1107993268392230980) (lf 1826971) (lf 1826971)) (lf 3293449)) (node (node (lf 1269899) (lf 8265105220901695832128) (lf 1269899) (lf 1269899)) (node (lf 2056363) (lf 675616913140924428) (lf 2056363) (lf 2056363)) (lf 7315693637) (lf 3490125))) (node (node (node (lf 1006706695) (lf 1277980) (lf 1006706695) (lf 1006706695)) (node (lf 31339370061833) (lf 85222218203158) (lf 31339370061833) (lf 31339370061833)) (node (lf 57730333745221) (lf 747680007421476886) (lf 57730333745221) (lf 57730333745221)) (lf 8657936489)) (node (node (lf 9961448981879698046982) (lf 138552156323916) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 1071952929991475342) (lf 1130534361507938372) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 134704470319253) (lf 1062940778772693030) (lf 134704470319253) (lf 134704470319253)) (lf 2089087)) (node (node (lf 118207768879239) (lf 9297933724652820332584) (lf 118207768879239) (lf 118207768879239)) (node (lf 100617327796375) (lf 8707538817509052563464) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 1108015258624950360) (lf 15101305045) (lf 15101305045)) (lf 3359007)) (node (node (lf 999903581552459926) (lf 10402881584) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 16980123837) (lf 8560117989505461846028) (lf 16980123837) (lf 16980123837)) (lf 1892455) (lf 3473755))) (node (node (node (lf 1122313) (lf 94569274638376) (lf 1122313) (lf 1122313)) (node (lf 1044928033423917192) (lf 1071946881670430756) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 9076843001849941131286) (lf 13758980235) (lf 13758980235)) (lf 64329148440629)) (node (node (lf 1220629) (lf 95667712540696) (lf 1220629) (lf 1220629)) (node (lf 3691421747) (lf 1099005862830047336) (lf 3691421747) (lf 3691421747)) (node (lf 16577650899) (lf 1062950674377408560) (lf 16577650899) (lf 16577650899)) (lf 8658083937)) (node (node (lf 13745439023113) (lf 7896161321232462676012) (lf 13745439023113) (lf 13745439023113)) (node (lf 11511056563710617518104) (lf 6789149491433807593480) (lf 11511056563710617518104) (lf 11511056563710617518104)) (lf 8523604055) (lf 3375405)) (node (node (lf 29140078370853) (lf 1130533257969762312) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341855) (lf 7231871352502177021966) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 3457393)))) (node (node (node (node (lf 1138821) (lf 3359103) (lf 1138821) (lf 1138821)) (node (lf 10847144912192706764806) (lf 1071941932861472780) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 140750441922748) (lf 675621311187435540) (lf 140750441922748) (lf 140750441922748)) (lf 7315497005)) (node (node (lf 900812294652502150) (lf 139649520484396) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 59926403915789) (lf 101165472088112) (lf 59926403915789) (lf 59926403915789)) (node (lf 121509793800333) (lf 1062939679261065252) (lf 121509793800333) (lf 121509793800333)) (lf 13798700558169410289718)) (node (node (lf 117110136348821) (lf 7895981168451274506268) (lf 117110136348821) (lf 117110136348821)) (node (lf 103916265447589) (lf 1108019656671526939) (lf 103916265447589) (lf 103916265447589)) (node (lf 761939) (lf 1153052355081388080) (lf 761939) (lf 761939)) (lf 3285391)) (node (node (lf 101715094446217) (lf 116560447045686) (lf 101715094446217) (lf 101715094446217)) (node (lf 1548467) (lf 1071931485487562760) (lf 1548467) (lf 1548467)) (lf 1892581) (lf 3408193))) (node (node (node (lf 4630814725) (lf 123155503644696) (lf 4630814725) (lf 4630814725)) (node (lf 31339370061863) (lf 85222083657748) (lf 31339370061863) (lf 31339370061863)) (node (lf 1026932878649892996) (lf 9076680871163843870740) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 139654017663206)) (node (node (lf 95118293049477) (lf 109964048269376) (lf 95118293049477) (lf 95118293049477)) (node (lf 61026184060967) (lf 882806692436803640) (lf 61026184060967) (lf 61026184060967)) (node (lf 16309215443) (lf 1107975676206186532) (lf 16309215443) (lf 16309215443)) (lf 2072701)) (node (node (lf 84022336846697872777953286) (lf 100066161770526) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 65424767508503) (lf 8781289765007005958152) (lf 65424767508503) (lf 65424767508503)) (node (lf 2056395) (lf 9003056050843736145988) (lf 2056395) (lf 2056395)) (lf 3244301)) (node (node (lf 103914386137229) (lf 139650862661696) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575925) (lf 7231862344203410636812) (lf 4362575925) (lf 4362575925)) (lf 6778560549) (lf 3490127))) (node (node (node (lf 2617368583) (lf 94568603549726) (lf 2617368583) (lf 2617368583)) (node (lf 101716168335525) (lf 1071941933532561430) (lf 101716168335525) (lf 101716168335525)) (node (lf 1646789) (lf 1062931982679670806) (lf 1646789) (lf 1646789)) (lf 1657395038999380072)) (node (node (lf 95667109314694) (lf 1753174) (lf 95667109314694) (lf 95667109314694)) (node (lf 26941189365801) (lf 1153059506470518852) (lf 26941189365801) (lf 26941189365801)) (node (lf 1098999269653364932) (lf 8560118003799113007142) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 115457138711704186097745982)) (node (node (lf 118209782145171) (lf 100066832859176) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925142) (lf 9445408580458776805384) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 8781713156148537688168) (lf 14832804045) (lf 14832804045)) (lf 3178789)) (node (node (lf 4362330141) (lf 747682759421771784) (lf 4362330141) (lf 4362330141)) (node (lf 12684992669) (lf 8781713105571002810380) (lf 12684992669) (lf 12684992669)) (lf 7449927719) (lf 3408225))) (node (node (node (lf 9740061028098481635332) (lf 105564391079976) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1400875) (lf 137999849750566) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 9076870023447705403414) (lf 59928551661581) (lf 59928551661581)) (lf 139104664576213)) (node (node (lf 83418980732527781374738436) (lf 7822284261949826400280) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 1153049058358591592) (lf 12282388627) (lf 12282388627)) (node (lf 14967038103) (lf 1071964470836232240) (lf 14967038103) (lf 14967038103)) (lf 8658067521)) (node (node (lf 5972893719) (lf 100067235512366) (lf 5972893719) (lf 5972893719)) (node (lf 106115288719529) (lf 9002758780282980319240) (lf 106115288719529) (lf 106115288719529)) (lf 8523603999) (lf 3244337)) (node (node (lf 10773348927599102173188) (lf 1130537656016338952) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 17114341567) (lf 882783596853985294) (lf 17114341567) (lf 17114341567)) (lf 128108541542600) (lf 3162487)))) (node (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 747682759824424974) (lf 100617059360903) (lf 100617059360903)) (node (lf 46734412161093) (lf 7231862348601457147924) (lf 46734412161093) (lf 46734412161093)) (lf 1135037413930598604)) (node (node (lf 11476770955) (lf 138550143057966) (lf 11476770955) (lf 11476770955)) (node (lf 90673421238059478307651596) (lf 16845045808) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 183625824419854) (lf 7231952429390097743908) (lf 183625824419854) (lf 183625824419854)) (lf 140204310192311)) (node (node (lf 7822230220957885309074) (lf 9297978754052024352796) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 134702591025301) (lf 1153056754939986038) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608356753915930) (lf 8560172056890246201400) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3449251)) (node (node (lf 101165338640520) (lf 139650191573046) (lf 101165338640520) (lf 101165338640520)) (node (lf 1564851) (lf 8781695088973470040072) (lf 1564851) (lf 1564851)) (lf 1990887) (lf 3178821))) (node (node (node (lf 13221568645) (lf 86871887822876) (lf 13221568645) (lf 13221568645)) (node (lf 57728185999399) (lf 1130531059751780372) (lf 57728185999399) (lf 57728185999399)) (node (lf 14430052487) (lf 8707908119275567382548) (lf 14430052487) (lf 14430052487)) (lf 139654017630382)) (node (node (lf 918820095354028164) (lf 123158187999296) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 91277957943850287122169870) (lf 1153059505665212472) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 64327403610181) (lf 9076843009546522525732) (lf 64327403610181) (lf 64327403610181)) (lf 114852675792889672121417788)) (node (node (lf 84023517546408279848181766) (lf 117658348077086) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 93694038668630720082395158) (lf 6789068426640514777096) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 6510321749) (lf 9445795923012080205892) (lf 6510321749) (lf 6510321749)) (lf 3195157)) (node (node (lf 990895282651873428) (lf 9372081008709192351820) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 4094074909) (lf 8560036924712169029644) (lf 4094074909) (lf 4094074909)) (lf 15638241445) (lf 3408215))) (node (node (node (lf 11208302727) (lf 105563719991326) (lf 11208302727) (lf 11208302727)) (node (lf 128105521160359) (lf 1130494776941264932) (lf 128105521160359) (lf 128105521160359)) (node (lf 1646729) (lf 882787996242837526) (lf 1646729) (lf 1646729)) (lf 16577896691)) (node (node (lf 1204243) (lf 139654889193596) (lf 1204243) (lf 1204243)) (node (lf 3288719401) (lf 138004547862616) (lf 3288719401) (lf 3288719401)) (node (lf 9003002017000365523092) (lf 1044926379995103270) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 9445881521099734106334)) (node (node (lf 118209782145159) (lf 138549740404776) (lf 118209782145159) (lf 118209782145159)) (node (lf 1515577) (lf 7231862342004387381256) (lf 1515577) (lf 1515577)) (node (lf 14832738461) (lf 9076870068527682142312) (lf 14832738461) (lf 14832738461)) (lf 3309861)) (node (node (lf 6510092319) (lf 828747552714588168) (lf 6510092319) (lf 6510092319)) (node (lf 4362592311) (lf 675618015336906766) (lf 4362592311) (lf 4362592311)) (lf 1908967) (lf 3178857))) (node (node (node (lf 9740205152083657170950) (lf 1376296) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 15772000427) (lf 137999850078246) (lf 15772000427) (lf 15772000427)) (node (lf 12249124504285601153036) (lf 747687701318516772) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 139104664461493)) (node (node (lf 117108257235091) (lf 9371810764144247308312) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339638579237) (lf 1099008061853302892) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106603593) (lf 129749620555824) (lf 48934106603593) (lf 48934106603593)) (lf 141304358772929)) (node (node (lf 1677893641) (lf 116559910174766) (lf 1677893641) (lf 1677893641)) (node (lf 106115288703129) (lf 1044909887320358920) (lf 106115288703129) (lf 106115288703129)) (lf 17114587351) (lf 3408183)) (node (node (lf 125905424130181) (lf 1153059502443986952) (lf 125905424130181) (lf 125905424130181)) (node (lf 12819226783) (lf 8781478919489890746382) (lf 12819226783) (lf 12819226783)) (lf 128108541313192) (lf 3309943)))) (node (node (node (node (lf 1409359877) (lf 86871619387416) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583082487942) (lf 1130531059349127182) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 11953940565910847266820) (lf 747678907909849108) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1135037413527748780)) (node (node (lf 13624500363) (lf 1474612) (lf 13624500363) (lf 13624500363)) (node (lf 846771849111306380) (lf 138004547862576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1671368) (lf 882795692824231972) (lf 1671368) (lf 1671368)) (lf 1112522164304265398)) (node (node (lf 1237015) (lf 116558702215196) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424759956) (lf 8707493781512778776584) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1810587) (lf 9003074058645175894072) (lf 1810587) (lf 1810587)) (lf 3178761)) (node (node (lf 253979) (lf 7896161332227578953792) (lf 253979) (lf 253979)) (node (lf 1466539) (lf 9003074032256896827400) (lf 1466539) (lf 1466539)) (lf 7315726437) (lf 3293509))) (node (node (node (lf 11074183301) (lf 98966515908636) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128485) (lf 1153059503249293332) (lf 57727649128485) (lf 57727649128485)) (node (lf 15436677254) (lf 9076870022348193775636) (lf 15436677254) (lf 15436677254)) (lf 7449976881)) (node (node (lf 918828892453707908) (lf 1638472) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 131404458746023) (lf 1130531062973005892) (lf 131404458746023) (lf 131404458746023)) (node (lf 102762974726248130400632900) (lf 828753594659766310) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 9445872513900345131228)) (node (node (lf 87421443301511) (lf 9372080983420424912926) (lf 87421443301511) (lf 87421443301511)) (node (lf 105015777091751) (lf 6051207670890045292552) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241820749) (lf 1099005860212703320) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 2080563215) (lf 9372081013107238862932) (lf 2080563215) (lf 2080563215)) (node (lf 8389107741) (lf 1062926485121531916) (lf 8389107741) (lf 8389107741)) (lf 16443547845) (lf 3211609))) (node (node (node (lf 1171591) (lf 123155906297886) (lf 1171591) (lf 1171591)) (node (lf 128104447385737) (lf 90170356072484) (lf 128104447385737) (lf 128104447385737)) (node (lf 15638012041) (lf 1071939182068957206) (lf 15638012041) (lf 15638012041)) (lf 16577880243)) (node (node (lf 14161191059) (lf 7822176175558769311768) (lf 14161191059) (lf 14161191059)) (node (lf 4362477613) (lf 1062977065811017832) (lf 4362477613) (lf 4362477613)) (node (lf 12618104422856315822162) (lf 9003056034351061729318) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 2105473)) (node (node (lf 7896026205551489900678) (lf 7822284272944942678060) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 35737953558553) (lf 9002749773083725561864) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 9445804952201567518828) (lf 794719) (lf 794719)) (lf 3227943)) (node (node (lf 6510092313) (lf 137997836812296) (lf 6510092313) (lf 6510092313)) (node (lf 4228309039) (lf 7231862345302922264590) (lf 4228309039) (lf 4228309039)) (lf 16040911015) (lf 3342697))) (node (node (node (lf 92919001325701) (lf 98967589650476) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 1130533259983028262) (lf 1417261) (lf 1417261)) (node (lf 13758980237) (lf 8560036937906308562980) (lf 13758980237) (lf 13758980237)) (lf 1135041812513980596)) (node (node (lf 86321931657349) (lf 139648178307096) (lf 86321931657349) (lf 86321931657349)) (node (lf 64325255864357) (lf 1108015258960576620) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106505241) (lf 1062977062656868400) (lf 48934106505241) (lf 48934106505241)) (lf 1157564759124213952)) (node (node (lf 48929945329673) (lf 9372080992216517935150) (lf 48929945329673) (lf 48929945329673)) (node (lf 864792845495992472) (lf 828737104132898824) (lf 864792845495992472) (lf 864792845495992472)) (lf 6510321753) (lf 3277113)) (node (node (lf 1026915284316102788) (lf 747682759690207244) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1581121) (lf 8781532962685419290638) (lf 1581121) (lf 1581121)) (lf 15906726059) (lf 3219847))))) (node (node (node (node (node (lf 155659) (lf 3473789) (lf 155659) (lf 155659)) (node (lf 10846928735012546469894) (lf 1044920335097200652) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 141300197728441) (lf 8781695092272004923406) (lf 141300197728441) (lf 141300197728441)) (lf 68726792478797)) (node (node (lf 900803497552822404) (lf 116559775957036) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416805) (lf 1130538757541249062) (lf 59926672416805) (lf 59926672416805)) (node (lf 13758931085) (lf 882795691481890852) (lf 13758931085) (lf 13758931085)) (lf 2023543)) (node (node (lf 117110136316053) (lf 7822176177757792567324) (lf 117110136316053) (lf 117110136316053)) (node (lf 101716973740181) (lf 1108016360619688046) (lf 101716973740181) (lf 101716973740181)) (node (lf 12691792317210438467608) (lf 1108015258624950320) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3219847)) (node (node (lf 84122774184073) (lf 7822284278442500816950) (lf 84122774184073) (lf 84122774184073)) (node (lf 417835) (lf 9076680864566774104072) (lf 417835) (lf 417835)) (lf 843877) (lf 3522875))) (node (node (node (lf 4630618117) (lf 100065759117336) (lf 4630618117) (lf 4630618117)) (node (lf 31338833174565) (lf 1107970730014720014) (lf 31338833174565) (lf 31338833174565)) (node (lf 117111747289221) (lf 828743701202665492) (lf 117111747289221) (lf 117111747289221)) (lf 8523735087)) (node (node (lf 9887797121270128132100) (lf 1490998) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1062952877763625100) (lf 135250333057072) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14430150867) (lf 1044925280483475492) (lf 14430150867) (lf 14430150867)) (lf 2089211)) (node (node (lf 47832447000599) (lf 7527046288075924013086) (lf 47832447000599) (lf 47832447000599)) (node (lf 31339772796951) (lf 639585919782993928) (lf 31339772796951) (lf 31339772796951)) (node (lf 1728715) (lf 1153029265337024580) (lf 1728715) (lf 1728715)) (lf 3326217)) (node (node (lf 1286173) (lf 117660629778496) (lf 1286173) (lf 1286173)) (node (lf 2056347) (lf 675616915825278988) (lf 2056347) (lf 2056347)) (lf 7315693605) (lf 3359055))) (node (node (node (lf 1543577607) (lf 138548935098396) (lf 1543577607) (lf 1543577607)) (node (lf 57728186064937) (lf 1044920335768289302) (lf 57728186064937) (lf 57728186064937)) (node (lf 48933166948361) (lf 9445480645749396258838) (lf 48933166948361) (lf 48933166948361)) (lf 7315726385)) (node (node (lf 96217938911371) (lf 1736788) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 1130537660042870852) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 134705007206597) (lf 1098969576328527910) (lf 134705007206597) (lf 134705007206597)) (lf 115457138711704186634747998)) (node (node (lf 118209782161559) (lf 95668786282536) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642742935) (lf 8781325793804024987656) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101305037) (lf 1108016358136594520) (lf 15101305037) (lf 15101305037)) (lf 3473695)) (node (node (lf 999903581552459918) (lf 698134917183275016) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12685058221) (lf 8560172032700990390284) (lf 12685058221) (lf 12685058221)) (lf 7449944167) (lf 3490139))) (node (node (node (lf 40133852209159) (lf 95668786282536) (lf 40133852209159) (lf 40133852209159)) (node (lf 8560118005452542083208) (lf 1130534359360454692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 128656552321162) (lf 9445777883324803252246) (lf 128656552321162) (lf 128656552321162)) (lf 68727329169461)) (node (node (lf 46731190542357) (lf 98966247473176) (lf 46731190542357) (lf 46731190542357)) (node (lf 12282405043) (lf 1130537662458789992) (lf 12282405043) (lf 12282405043)) (node (lf 14430134423) (lf 107758045659184) (lf 14430134423) (lf 14430134423)) (lf 8658083905)) (node (node (lf 48929945346069) (lf 116559775957036) (lf 48929945346069) (lf 48929945346069)) (node (lf 11511056563710483300376) (lf 747672310840082440) (lf 11511056563710483300376) (lf 11511056563710483300376)) (lf 6376054815) (lf 3391789)) (node (node (lf 55528894341157) (lf 1071941932593037320) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575607) (lf 747675609374965774) (lf 12953575607) (lf 12953575607)) (lf 7047028777) (lf 3482023)))) (node (node (node (node (lf 1204357) (lf 3383707) (lf 1204357) (lf 1204357)) (node (lf 10847144912193109417990) (lf 1130534357749841932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 140750441922744) (lf 675621313871790100) (lf 140750441922744) (lf 140750441922744)) (lf 68726792233005)) (node (node (lf 900812294652502148) (lf 105564793733166) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 90671650296583557193433100) (lf 107762541953072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854107422429315212) (lf 1071946878650023972) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140204310421719)) (node (node (lf 117110136283269) (lf 94568469331996) (lf 117110136283269) (lf 117110136283269)) (node (lf 103916265447573) (lf 1108019659154571380) (lf 103916265447573) (lf 103916265447573)) (node (lf 761931) (lf 1108019656671526960) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 828746454143238280) (lf 117659958689846) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548459) (lf 1107960283043397640) (lf 1548459) (lf 1548459)) (lf 1925349) (lf 3473729))) (node (node (node (lf 9463472261) (lf 1245208) (lf 9463472261) (lf 9463472261)) (node (lf 26940786663433) (lf 137998641790996) (lf 26940786663433) (lf 26940786663433)) (node (lf 1026937276696404100) (lf 1062930883168370708) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1144045712696983726)) (node (node (lf 112710479093893) (lf 112163071557696) (lf 112710479093893) (lf 112710479093893)) (node (lf 61026184060943) (lf 1044936279022436408) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430134419) (lf 1153011673150980132) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658419804)) (node (node (lf 84023517438318590189256710) (lf 105563719991326) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 30239992635415) (lf 9002650693891923230728) (lf 30239992635415) (lf 30239992635415)) (node (lf 1663131) (lf 9076843027138708570180) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 121506572181645) (lf 7822338331533634011208) (lf 121506572181645) (lf 121506572181645)) (node (lf 4362575917) (lf 738667310608580620) (lf 4362575917) (lf 4362575917)) (lf 15906709733) (lf 3391829))) (node (node (node (lf 2617434119) (lf 95668115193886) (lf 2617434119) (lf 2617434119)) (node (lf 92919941079177) (lf 1153006726825377814) (lf 92919941079177) (lf 92919941079177)) (node (lf 15638012101) (lf 1107967979624464406) (lf 15638012101) (lf 15638012101)) (lf 1657395038999380016)) (node (node (lf 95668115988618) (lf 1835104) (lf 95668115988618) (lf 95668115988618)) (node (lf 35737416622125) (lf 127553751547992) (lf 35737416622125) (lf 35737416622125)) (node (lf 990909030104334484) (lf 882796792335859750) (lf 990909030104334484) (lf 990909030104334484)) (lf 115457101795695841518534718)) (node (node (lf 100615985488007) (lf 109962437656616) (lf 100615985488007) (lf 100615985488007)) (node (lf 9076626847213796245654) (lf 6125057697579801018376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980353237) (lf 9003074085033454960744) (lf 16980353237) (lf 16980353237)) (lf 3195173)) (node (node (lf 6509813789) (lf 1130494775062216712) (lf 6509813789) (lf 6509813789)) (node (lf 16980091053) (lf 9076861010750892507148) (lf 16980091053) (lf 16980091053)) (lf 7986798631) (lf 3490145))) (node (node (node (lf 9740205143286557491204) (lf 109962437656616) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 3154485291) (lf 882796796832153638) (lf 3154485291) (lf 3154485291)) (node (lf 12249124504285601153092) (lf 9445804904922567524374) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 139104664576181)) (node (node (lf 83418980840614172431630340) (lf 7896071238244798824472) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16308953267) (lf 1153059508886437992) (lf 16308953267) (lf 16308953267)) (node (lf 16577650839) (lf 1098986069003108400) (lf 16577650839) (lf 16577650839)) (lf 8657838145)) (node (node (lf 31337759301641) (lf 9371810776238875213870) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288719513) (lf 828737101985349640) (lf 106115288719513) (lf 106115288719513)) (lf 15101321431) (lf 3375413)) (node (node (lf 95119098552453) (lf 1107970729612066824) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819292335) (lf 78071231545358) (lf 12819292335) (lf 12819292335)) (lf 128108541542568) (lf 3211639)))) (node (node (node (node (lf 80273610948740) (lf 3506559) (lf 80273610948740) (lf 80273610948740)) (node (lf 127005875364007) (lf 1130494775464869902) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940565911115726917) (lf 738671708655091732) (lf 11953940565911115726917) (lf 11953940565911115726917)) (lf 1135037413930598572)) (node (node (lf 13624254603) (lf 139649654702126) (lf 13624254603) (lf 13624254603)) (node (lf 90673421238059478307602444) (lf 127553751547952) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 1504262754990112782) (lf 828752497295687716) (lf 1504262754990112782) (lf 1504262754990112782)) (lf 1144050111280365782)) (node (node (lf 7822230218758660702340) (lf 105563585773596) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702322458773) (lf 1153059509825962102) (lf 134702322458773) (lf 134702322458773)) (node (lf 1827037) (lf 1044936275599753272) (lf 1827037) (lf 1827037)) (lf 3482023)) (node (node (lf 101165338624136) (lf 109964048269376) (lf 101165338624136) (lf 101165338624136)) (node (lf 1564843) (lf 9003056017858387312648) (lf 1564843) (lf 1564843)) (lf 1990891) (lf 3195205))) (node (node (node (lf 10000375941) (lf 92369446043676) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 1062934734143586324) (lf 57727112241161) (lf 57727112241161)) (node (lf 15503908999) (lf 9003056024455457079316) (lf 15503908999) (lf 15503908999)) (lf 1144045712696983726)) (node (node (lf 918828891447050372) (lf 1572928) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 96218744414351) (lf 107762542116932) (lf 96218744414351) (lf 96218744414351)) (node (lf 48933972254741) (lf 9076861023945032040484) (lf 48933972254741) (lf 48933972254741)) (lf 114852565098911132447113276)) (node (node (lf 87421443301523) (lf 123155906297886) (lf 87421443301523) (lf 87421443301523)) (node (lf 93696104730989123407855654) (lf 666607517547266056) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510321741) (lf 9076870048736472842308) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 990895282651873420) (lf 117661971955796) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8389107765) (lf 882782497342357516) (lf 8389107765) (lf 8389107765)) (lf 16443613413) (lf 3424599))) (node (node (node (lf 1122439) (lf 109961766567966) (lf 1122439) (lf 1122439)) (node (lf 128104447402121) (lf 90170355744804) (lf 128104447402121) (lf 128104447402121)) (node (lf 15638012041) (lf 8707745990788493377558) (lf 15638012041) (lf 15638012041)) (lf 16443662547)) (node (node (lf 1543675923) (lf 85772107743256) (lf 1543675923) (lf 1543675923)) (node (lf 4362477615) (lf 130852286480472) (lf 4362477615) (lf 4362477615)) (node (lf 1098999269653250196) (lf 1062940778773020710) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9445881521099733975230)) (node (node (lf 6715326495144419672198) (lf 139649252048936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558581) (lf 738665111585325064) (lf 35737953558581) (lf 35737953558581)) (node (lf 16980353181) (lf 9445804950002544263272) (lf 16980353181) (lf 16980353181)) (lf 3326245)) (node (node (lf 4362313753) (lf 882790748243132424) (lf 4362313753) (lf 4362313753)) (node (lf 4362592303) (lf 9445408583757311688718) (lf 4362592303) (lf 4362592303)) (lf 15638257831) (lf 3211625))) (node (node (node (lf 9740205152083657170948) (lf 138549740404776) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745452171) (lf 1044926383417786406) (lf 11745452171) (lf 11745452171)) (node (lf 12249124504285601103884) (lf 6789149506826970382372) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 139104664330421)) (node (node (lf 99516339626131) (lf 7822338305145354944536) (lf 99516339626131) (lf 99516339626131)) (node (lf 64325255864371) (lf 1130537662727225452) (lf 64325255864371) (lf 64325255864371)) (node (lf 48934106603545) (lf 130849266401328) (lf 48934106603545) (lf 48934106603545)) (lf 141304224555201)) (node (node (lf 3825410069) (lf 117659421818926) (lf 3825410069) (lf 3825410069)) (node (lf 101716973658265) (lf 1062924286098276360) (lf 101716973658265) (lf 101716973658265)) (lf 14967038111) (lf 3424567)) (node (node (lf 99517413499013) (lf 698136016963354636) (lf 99517413499013) (lf 99517413499013)) (node (lf 17114325167) (lf 882783598196326414) (lf 17114325167) (lf 17114325167)) (lf 128108407095464) (lf 3342711)))) (node (node (node (node (lf 2483101701) (lf 92369177608216) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981128999046) (lf 1062934733740933134) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 11953940565911115702276) (lf 8560036929110215540756) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 1957999)) (node (node (lf 7453250302387237781643) (lf 138550545711156) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1062952877763674276) (lf 130852286480432) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1835212) (lf 8560172045895129923620) (lf 1835212) (lf 1835212)) (lf 1144050110474928310)) (node (node (lf 17044108140563) (lf 138548935098396) (lf 17044108140563) (lf 17044108140563)) (node (lf 9002839869819446395028) (lf 6051171642093026263048) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1827027) (lf 9076861034940148318264) (lf 1827027) (lf 1827027)) (lf 3211529)) (node (node (lf 1286299) (lf 8265096213702441074752) (lf 1286299) (lf 1286299)) (node (lf 1466523) (lf 9076861008551869251592) (lf 1466523) (lf 1466523)) (lf 7852597349) (lf 3342661))) (node (node (node (lf 13221666949) (lf 105563585773596) (lf 13221666949) (lf 13221666949)) (node (lf 31338833158153) (lf 85222217875478) (lf 31338833158153) (lf 31338833158153)) (node (lf 126458200129670) (lf 738672805482364950) (lf 126458200129670) (lf 126458200129670)) (lf 8657952873)) (node (node (lf 1171471) (lf 116561923440716) (lf 1171471) (lf 1171471)) (node (lf 131403384938639) (lf 1062957274601717828) (lf 131403384938639) (lf 131403384938639)) (node (lf 102762974726248130400632852) (lf 882796790993518630) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 9445872513900345000124)) (node (node (lf 100615985504407) (lf 7084324435803647606824) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107859607) (lf 675614714117668872) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369941) (lf 1108013059601662040) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 86441664369572064459407374) (lf 138553498501216) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12953559221) (lf 1107962482066325516) (lf 12953559221) (lf 12953559221)) (lf 16443547813) (lf 3277145))) (node (node (node (lf 11208417415) (lf 1294366) (lf 11208417415) (lf 11208417415)) (node (lf 128105521160329) (lf 1044925283906158628) (lf 128105521160329) (lf 128105521160329)) (node (lf 1663051) (lf 1107967979624792086) (lf 1663051) (lf 1663051)) (lf 16309182643)) (node (node (lf 14161207443) (lf 7527046284777389129752) (lf 14161207443) (lf 14161207443)) (node (lf 4362477609) (lf 1130533264412213352) (lf 4362477609) (lf 4362477609)) (node (lf 12617996333166656897046) (lf 9076861025044543668262) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 8658083965)) (node (node (lf 7896026205551422750854) (lf 7527172396562072010796) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 35737953542185) (lf 9076536749378697986056) (lf 35737953542185) (lf 35737953542185)) (node (lf 8523620447) (lf 9076897092324469669996) (lf 8523620447) (lf 8523620447)) (lf 3260711)) (node (node (lf 1297071879068287000) (lf 1044920334828765192) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8523341879) (lf 738668410120208398) (lf 8523341879) (lf 8523341879)) (lf 2023655) (lf 3285391))) (node (node (node (lf 110511187370117) (lf 100067101294636) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 1071947981182058534) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886871749) (lf 8707610890496253411364) (lf 130305886871749) (lf 130305886871749)) (lf 1135041812513849524)) (node (node (lf 99516339658901) (lf 86871887822876) (lf 99516339658901) (lf 99516339658901)) (node (lf 64324987297813) (lf 1130538762238869612) (lf 64324987297813) (lf 64324987297813)) (node (lf 53332287332377) (lf 1071984262045827120) (lf 53332287332377) (lf 53332287332377)) (lf 141304291655872)) (node (node (lf 3825410057) (lf 100067638165556) (lf 3825410057) (lf 3825410057)) (node (lf 499763) (lf 8560117987306438590472) (lf 499763) (lf 499763)) (lf 12987084341976450695256) (lf 3309881)) (node (node (lf 1026919682362613892) (lf 85221546786828) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 4362543153) (lf 9445615749340171108366) (lf 4362543153) (lf 4362543153)) (lf 16040943819) (lf 3375485))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3506557) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 10847144912193109426215) (lf 1130531059214909452) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 106115624304824) (lf 9076861011850404134926) (lf 106115624304824) (lf 106115624304824)) (lf 8389501005)) (node (node (lf 900812293645844612) (lf 1409068) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538393350157) (lf 1153012774474874918) (lf 33538393350157) (lf 33538393350157)) (node (lf 15906480269) (lf 90165859450916) (lf 15906480269) (lf 15906480269)) (lf 69826975031351)) (node (node (lf 99516339626117) (lf 92369446043676) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 1153052356893474926) (lf 99517816152213) (lf 99517816152213)) (node (lf 12691792317210304249880) (lf 1153051255569743920) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3227907)) (node (node (lf 101715094462613) (lf 105565330604086) (lf 101715094462613) (lf 101715094462613)) (node (lf 94905178124558540946620442) (lf 9445615746041636225032) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 942181) (lf 3350935))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (node (lf 22542605918217) (lf 738675560972320788) (lf 22542605918217) (lf 22542605918217)) (node (lf 1026937276964864197) (lf 8560117993903508357140) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 140203773485231)) (node (node (lf 95118293049483) (lf 138550679928886) (lf 95118293049483) (lf 95118293049483)) (node (lf 1433647) (lf 138005219033136) (lf 1433647) (lf 1433647)) (node (lf 16309199059) (lf 1062939679261392932) (lf 16309199059) (lf 16309199059)) (lf 2056435)) (node (node (lf 30238650327059) (lf 94568603549726) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339772698647) (lf 8559928836122088685576) (lf 31339772698647) (lf 31339772698647)) (node (lf 2056403) (lf 8707908145663846449220) (lf 2056403) (lf 2056403)) (lf 3178765)) (node (node (lf 1946329101) (lf 123158187999296) (lf 1946329101) (lf 1946329101)) (node (lf 9224227824150015983770) (lf 9445408582657800060940) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 7852564549) (lf 3408207))) (node (node (node (lf 2617319431) (lf 139648446742556) (lf 2617319431) (lf 2617319431)) (node (lf 57727649128457) (lf 1130531059885998102) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259970569) (lf 882787994900496406) (lf 57729259970569) (lf 57729259970569)) (lf 8657936433)) (node (node (lf 96217938911367) (lf 138552693194836) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 1107993270875504708) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 121510330671253) (lf 7231952430489609371686) (lf 121510330671253) (lf 121510330671253)) (lf 115457138711704186634747966)) (node (node (lf 100615985488019) (lf 98967321215016) (lf 100615985488019) (lf 100615985488019)) (node (lf 7010591510958326464662) (lf 9002686722688942260232) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16980386013) (lf 1153052355081388120) (lf 16980386013) (lf 16980386013)) (lf 3490079)) (node (node (lf 8191210140077751713934) (lf 698139315229851656) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12685058205) (lf 1044912086343942156) (lf 12685058205) (lf 12685058205)) (lf 7986815079) (lf 3318163))) (node (node (node (lf 40133852209157) (lf 98967321215016) (lf 40133852209157) (lf 40133852209157)) (node (lf 1044936279962468488) (lf 1153059504323035172) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1679437) (lf 9076861016248450646038) (lf 1679437) (lf 1679437)) (lf 13724936101522781798484)) (node (node (lf 46732801155093) (lf 7084369463003828371480) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170899) (lf 1108013062084804712) (lf 12148170899) (lf 12148170899)) (node (lf 135804116164759) (lf 1044942872669356080) (lf 135804116164759) (lf 135804116164759)) (lf 70927023611969)) (node (node (lf 1677910025) (lf 123156845821996) (lf 1677910025) (lf 1677910025)) (node (lf 106115288719541) (lf 8560036922513145774088) (lf 106115288719541) (lf 106115288719541)) (lf 1040479) (lf 3457325)) (node (node (lf 10773132750418941878276) (lf 1130534357481406472) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 12953575599) (lf 8560036925811680657422) (lf 12953575599) (lf 12953575599)) (lf 13282128667113555558440) (lf 3195253)))) (node (node (node (node (lf 1138823) (lf 3408255) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 1107970729880502284) (lf 100617059377319) (lf 100617059377319)) (node (lf 140750441906360) (lf 9445408587055846572052) (lf 140750441906360) (lf 140750441906360)) (lf 139104127590605)) (node (node (lf 1006739467) (lf 112161863598126) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651620) (lf 138001863180336) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 183625824583754) (lf 1098968476816900132) (lf 183625824583754) (lf 183625824583754)) (lf 140204310421687)) (node (node (lf 6641530511650192507012) (lf 7822239228152575868956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101716973625493) (lf 1153055655428358260) (lf 101716973625493) (lf 101716973625493)) (node (lf 778315) (lf 1153055653616320560) (lf 778315) (lf 778315)) (lf 3350935)) (node (node (lf 84122707067016) (lf 123157516910646) (lf 84122707067016) (lf 84122707067016)) (node (lf 1548443) (lf 1152996279988191240) (lf 1548443) (lf 1548443)) (lf 1990885) (lf 3522881))) (node (node (node (lf 10000343173) (lf 138548666662936) (lf 10000343173) (lf 10000343173)) (node (lf 57727649128487) (lf 137998642118676) (lf 57727649128487) (lf 57727649128487)) (node (lf 1026937276964839556) (lf 1107966880113164308) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407344877742)) (node (node (lf 112711552966797) (lf 116561118134336) (lf 112711552966797) (lf 112711552966797)) (node (lf 61026049777679) (lf 1130531062167699512) (lf 61026049777679) (lf 61026049777679)) (node (lf 1089988771796639890) (lf 8707908128071660404772) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 114852675792889672658419772)) (node (node (lf 84023517546408279848181778) (lf 9371810767442782191646) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 34638307581975) (lf 5534689829625983565832) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224371956932425629850) (lf 8781713136357328388164) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3211535)) (node (node (lf 846763051944411276) (lf 9298113888429124780108) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8389140541) (lf 8560027917512914272268) (lf 8389140541) (lf 8389140541)) (lf 16443580645) (lf 3424597))) (node (node (node (lf 9597689991) (lf 98966650126366) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402149) (lf 1153059503383511062) (lf 128104447402149) (lf 128104447402149)) (node (lf 13490495625) (lf 1153003976569258006) (lf 13490495625) (lf 13490495625)) (lf 1990771)) (node (node (lf 95668115988614) (lf 2064508) (lf 95668115988614) (lf 95668115988614)) (node (lf 3288719405) (lf 138004279394392) (lf 3288719405) (lf 3288719405)) (node (lf 1098999269653364884) (lf 8560172046994641551398) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 141304358953199)) (node (node (lf 118208171532423) (lf 9298077839840896450600) (lf 118208171532423) (lf 118208171532423)) (node (lf 9076653869361651826838) (lf 738665108900970504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 9076861061328427384936) (lf 14832803997) (lf 14832803997)) (lf 3227941)) (node (node (lf 4362330137) (lf 85221278351368) (lf 4362330137) (lf 4362330137)) (node (lf 16980091037) (lf 9076870017950147264524) (lf 16980091037) (lf 16980091037)) (lf 16040927463) (lf 3514795))) (node (node (node (lf 9740205152082650513412) (lf 112161460944936) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11745468587) (lf 1130511269750145062) (lf 11745468587) (lf 11745468587)) (node (lf 12249052438445024641036) (lf 9445831926520331796502) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 134706483601589)) (node (node (lf 86321931657363) (lf 8265006119719660945432) (lf 86321931657363) (lf 86321931657363)) (node (lf 1089971177462849682) (lf 1071986464089030764) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1108007568553951382) (lf 1107993268392067120) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 141304359002337)) (node (node (lf 48929945346057) (lf 109962840309806) (lf 48929945346057) (lf 48929945346057)) (node (lf 101717107875993) (lf 882780298319101960) (lf 101717107875993) (lf 101717107875993)) (lf 17114603743) (lf 3424565)) (node (node (lf 125905692598437) (lf 1130538755527983112) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819292319) (lf 1071934784022118414) (lf 12819292319) (lf 12819292319)) (lf 1049465172316979368) (lf 3252619)))) (node (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 819750800968704134) (lf 85221681332238) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 11953868503918762827780) (lf 8560027921910960783380) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1067481769849749676)) (node (node (lf 11476787339) (lf 105565196386356) (lf 11476787339) (lf 11476787339)) (node (lf 130303739125901) (lf 138004279394352) (lf 130303739125901) (lf 130303739125901)) (node (lf 183625824583694) (lf 8560118002699601379364) (lf 183625824583694) (lf 183625824583694)) (lf 1144050111280365750)) (node (node (lf 7822230220957683957892) (lf 7822320292945868685340) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 6936804533563976614036) (lf 630578717843881992) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1810643) (lf 1071957873766629432) (lf 1810643) (lf 1810643)) (lf 3547567)) (node (node (lf 1269787) (lf 112163071557696) (lf 1269787) (lf 1269787)) (node (lf 1564827) (lf 9076842994153359736840) (lf 1564827) (lf 1564827)) (lf 133056612319460) (lf 3227973))) (node (node (node (lf 11074117765) (lf 94568469331996) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061861) (lf 1071941933398343700) (lf 31339370061861) (lf 31339370061861)) (node (lf 15436792008) (lf 9076843000750429503508) (lf 15436792008) (lf 15436792008)) (lf 7449976937)) (node (node (lf 918828892453707914) (lf 138551351017536) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 131403384971431) (lf 138001863344196) (lf 131403384971431) (lf 131403384971431)) (node (lf 64327403610133) (lf 9076897052742051069988) (lf 64327403610133) (lf 64327403610133)) (lf 141304224719085)) (node (node (lf 100615582834835) (lf 138549069316126) (lf 100615582834835) (lf 100615582834835)) (node (lf 93696104730989123407855638) (lf 8707529810309797806088) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389402717) (lf 1062977062656868440) (lf 8389402717) (lf 8389402717)) (lf 3162391)) (node (node (lf 8117414155484147122316) (lf 138552693194836) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4094009373) (lf 76971719917580) (lf 4094009373) (lf 4094009373)) (lf 15906676933) (lf 3490135))) (node (node (node (lf 10134610055) (lf 112160789856286) (lf 10134610055) (lf 10134610055)) (node (lf 101716168319113) (lf 137999715532836) (lf 101716168319113) (lf 101716168319113)) (node (lf 15638012101) (lf 9445615753738217619478) (lf 15638012101) (lf 15638012101)) (lf 16443662515)) (node (node (lf 10134659219) (lf 6198817661073102192664) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605737) (lf 138004682096728) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 1153012772662607910) (lf 1761367) (lf 1761367)) (lf 9445881521099197104318)) (node (node (lf 7896026205551489900690) (lf 7527055302971760164908) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 31339772813353) (lf 8560027915313891016712) (lf 31339772813353) (lf 31339772813353)) (node (lf 1826911) (lf 9445831971600308535400) (lf 1826911) (lf 1826911)) (lf 3162407)) (node (node (lf 6509797401) (lf 1130511267736879112) (lf 6509797401) (lf 6509797401)) (node (lf 4362592287) (lf 6125057700878335901710) (lf 4362592287) (lf 4362592287)) (lf 16577847527) (lf 3260777))) (node (node (node (lf 92919001325703) (lf 139649252048936) (lf 92919001325703) (lf 92919001325703)) (node (lf 15772016811) (lf 1130531060959739942) (lf 15772016811) (lf 15772016811)) (node (lf 13758980293) (lf 7231871364596804927524) (lf 13758980293) (lf 13758980293)) (lf 134705544077493)) (node (node (lf 117108525670547) (lf 116558433779736) (lf 117108525670547) (lf 117108525670547)) (node (lf 29140480991253) (lf 1108015258624950299) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 134148203937840) (lf 53332287348809) (lf 53332287348809)) (lf 141304291885280)) (node (node (lf 5972893717) (lf 123156980039726) (lf 5972893717) (lf 5972893717)) (node (lf 106115288604825) (lf 1098953083654111240) (lf 106115288604825) (lf 106115288604825)) (lf 17114587295) (lf 3178809)) (node (node (lf 810742502202318980) (lf 698139315498287116) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 17114325151) (lf 8560172033800502018062) (lf 17114325151) (lf 17114325151)) (lf 16040960235) (lf 3449251)))) (node (node (node (node (lf 4630585349) (lf 94568200896536) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 1071941932995690510) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 882786895388868628) (lf 117111747322053) (lf 117111747322053)) (lf 1040495)) (node (node (lf 1155085) (lf 139650057355316) (lf 1155085) (lf 1155085)) (node (lf 1062944631225090188) (lf 138004682096688) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1835208) (lf 8707745998485074772004) (lf 1835208) (lf 1835208)) (lf 1024123)) (node (node (lf 30238247673875) (lf 139648446742556) (lf 30238247673875) (lf 30238247673875)) (node (lf 9002857884217955877012) (lf 6124958618387998687240) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1827019) (lf 1062957271447437380) (lf 1827019) (lf 1827019)) (lf 3227913)) (node (node (lf 1302683) (lf 116561118134336) (lf 1302683) (lf 1302683)) (node (lf 2056371) (lf 9076870015751124008968) (lf 2056371) (lf 2056371)) (lf 7047258181) (lf 3391821))) (node (node (node (lf 13221798021) (lf 112160655638556) (lf 13221798021) (lf 13221798021)) (node (lf 57728185999397) (lf 137998776008726) (lf 57728185999397) (lf 57728185999397)) (node (lf 15436791942) (lf 7231862349700968775702) (lf 15436791942) (lf 15436791942)) (lf 7449944113)) (node (node (lf 25840603750411) (lf 123158993305676) (lf 25840603750411) (lf 25840603750411)) (node (lf 855780147877691534) (lf 1130533261996294212) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 134704470319301) (lf 91265371078694) (lf 134704470319301) (lf 134704470319301)) (lf 9445872513899808129212)) (node (node (lf 118208171548823) (lf 7379472340983537303592) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669479) (lf 7231799291609604079624) (lf 135802102669479) (lf 135802102669479)) (node (lf 8389369933) (lf 1071986461069115480) (lf 8389369933) (lf 8389369933)) (lf 3391773)) (node (node (lf 855771350710796430) (lf 139653010145376) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953559213) (lf 7231952416195958210572) (lf 12953559213) (lf 12953559213)) (lf 15369543845) (lf 3293529))) (node (node (node (lf 1237127) (lf 138549069316126) (lf 1237127) (lf 1237127)) (node (lf 828755251310133384) (lf 1130531060825522212) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 630859) (lf 1153003976569585686) (lf 630859) (lf 630859)) (lf 9224480056519836713138)) (node (node (lf 14161436819) (lf 7895981166252251250712) (lf 14161436819) (lf 14161436819)) (node (lf 11215908654132681343016) (lf 1071984265065775208) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 103367511432038939215151126) (lf 9076870032243798425638) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 70927023841377)) (node (node (lf 1253401) (lf 7822320301741961707564) (lf 1253401) (lf 1253401)) (node (lf 35737953542169) (lf 9445471630853560107016) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510338079) (lf 9445840982098098176110) (lf 6510338079) (lf 6510338079)) (lf 3309863)) (node (node (lf 1297089471254331416) (lf 1130531058946473992) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 4228243487) (lf 8560027918612425900046) (lf 4228243487) (lf 4228243487)) (lf 16577781927) (lf 3375473))) (node (node (node (lf 110512261111941) (lf 105564659515436) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941055131661) (lf 1130534359494672422) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713566560397) (lf 9002758795676143108132) (lf 112713566560397) (lf 112713566560397)) (lf 1103514964915290292)) (node (node (lf 117108525703317) (lf 6346436651858344083484) (lf 117108525703317) (lf 117108525703317)) (node (lf 93089501971846011145191444) (lf 1153059509154873452) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 48933972287513) (lf 1153049056546455600) (lf 48933972287513) (lf 48933972287513)) (lf 141304157438144)) (node (node (lf 5972893705) (lf 105565196386356) (lf 5972893705) (lf 5972893705)) (node (lf 499755) (lf 8781478916191355863048) (lf 499755) (lf 499755)) (lf 17248821471) (lf 3359035)) (node (node (lf 1026919682631049348) (lf 137998104920076) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 8657575985) (lf 1044913185855569934) (lf 8657575985) (lf 8657575985)) (lf 16040943787) (lf 3391869))))))
set_option maxRecDepth 524288 in
private def p22571 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eec2834ebb8cb60e9a75cc0d502613ade0dc8e4c89170a9c065447f891611fc2974eb589c614ba3fac17f00011f463c387f48b131fec3e885888fd71fe43f54eb38ba611342d885f09c8f004c05c40758b9a391a039c5f70c2d0006039800100e93ac622685ea9d5f0cfc10e4ead803e106a755c5f70c5d3aa61fe83629d4f194c35b867889d713ac2974e359c6a1e52752c1ab022d3a8e00f8e8e9d431734198820a9d3f16bc33f4e038baa380a74ec2a904113a6e1fb857703853a663ec85e69d2f1a6434d85d708e93a562cd85e69d270aac1044e918c2a165433c4e8f8b4e12cc20d46b98d720e9a746c61f11a13a2e0308de09d1312942774e878ca616ec2cb4e85896a106a741c3311cf13a063ec8071069f1f1c391434d869a0e4c1a74e7f805a3972096c049037604b273ec5af0be11d6e1f58d9e8e63030c3ad87ef0e6139ee006800902a939e62e4804d041539de3ae8e758fba1ce2190c05b08750c76190838b0639370e0308dc29ce704fc2ba84ee9ce303fc2a784ce82b7115c2d885ea82af056c00881569cdf00dc0fb4d8981ae043a341c665123519f6341858f0cf9186e00980a91b11186630d858d0c3139b640287678fca1d9a735c5bf03fd39a6260852e8c5b17dc3164e678ca619ea732c6530b7619ea6bfc3ed068d0ace15986a11afd1f6e3c387da9cc7008c14581e89cc3035c08a4e5f8122032a72ec09101691a76329867e8d331a642c9869c9b1f067c6c7852e9ca703dc7294dd787ce375a72dc0cb04e202441514e59902e1e161c387910f09395e19b877590221fdc3ba4e558bae1b3c34b4e538a9e358a0dac19d0369394604880b29c9f068c0ce80b28fcf1fec3f34e4d81220322725c6cf0c55392613880149c8f0ca41054e4587ce101a3f4c7510fba1fa2721c2e5074d390601e81109c7f176c2cb4e3d82ce0cc4035820b1c7718c438d4e3984a2176c029821a9c6f01bc3a6c74d1c6b1fec38e476b8fde1daa719c6310fa51ebe3fb87ae9aeb1a7c6ba4e318b2e1a9c32c852e9c5f072c4244e2d8b9e17b2715c3d508011abe34f86ae9c53206c0e588268d5b1a7c3564e278d3e0ed43574e258b9e17aa32ac6a70ca9388e395874e8cab19542974e2185f2168401381ea9c3f167c22185e68eaf0d843ab87f90eed387633a86bc9c3704fc2ba81c6817715dc1fb86d6816f02dc00580ba9b0b0fbc6c2466b8ce219ac2cb4e178772183435941c3833e070a286c5f7023111d62b78e1688e311c428684749c3314fc3038d749c2f1a9437986bf87d61b5a207c5510d7d046635186bd0d7e194c2da85968227044c0068118881b00c42de831104ae07f2046c40f07121032045c08d0012022a70ac03d0851384e25680111c2313bc382c5dd08751c0e00387050e05383e2fe84649c1b025423d80b49c13017c7044e0b9ae21f22704c4ed0bba10fa703c3f50db138162d9824f0bdd380e19e8253043938062d081e89bff0d2c27782e5094a045a262c4bf098a14ba6fec2ed074d37ee17283488f7b00f408a47799be21de2385c70b0f7a140a36cc6a50db11dee3ee877a9bf300fc00a4df7894a14ba511c44d1bd51cce3fd8732943f288c50f852e9beb37c43ea4df38b7e00fc215479b8f8e1e6a6f8c7fb0e9937be329869a9bdb11446f5c5d3087537a606c83a68eab00ec18a81148e1f1c3c3aa409d834602723ebc7d71bcf1f743de4de58bb2378e2f082c09b0707b400a47458e2a1d123d4cd830f5137862f0843a9acf15246b34ddf879606ca6eec10901ee00526edc0f3020600526ecc5950cf5375e13782c48367153c0d94dd58a9613326e9c5e1087d37060ce8dc09ba3178410f4dcf8782102a3cbc7970e571fbc3954dcd8786102a6e5c8fb06ee25526dfc19d1b7d1e9640687a48e6b1f7439a4dc98ca619e26e3c6a30d7d37163fd87949b87178410e47b1901a1ec238ac7150f511d9640087648f6f35cc3e547b58f9e1eda389c7130f6936ce0ce8db29b83154c6dfc3c1036936f63cd87c70ea536ee2818db98f2a1fec3dd40af8aa602ba6d9c5551b6536de3ca87fb0fa936d60cf81a3019136ce1e781b49b631f7c3264daf8ede1fdc4014dad84de0b026d5c5d10bd517d62c586968be717cc2c585f49b53164c2ca862a9b4f162c2c6862a9017175c34b47df901620343ef47e38e2a1f8a3f0c3b70fc136966b887fc9b470efc2034da186ee101a6cfc3731ad1367605681b49b3709bc1504d99817a0b226cbc4630a5d36561c682c09b271a8c1e686110d811cfe400873e9b231c4420041c5818e07126c7c0dd0385363625184de8fff182414947e18a821824359478b85ca1c6613783c5074d1c466b9878a8a131a7c1dc86090c9a1f7c3f087190e221e943ff86b30a1235b26c5c3c701fa358a6c4c1b503620f1c08a4d87820a06526c2c19f027a070a319c5bb085918c63fc8756819f18c42c88632819b033400780ce8f1f205c20087178e2e1e3a6bfcd7f0d95360e3f288129b0301dc0a081929aff204c3b4c7e50ed135f608281909af7035c00a4d79833e07126bbc4a5099d35d632686b30fc235ce40087fe8e8720343a14747902a1f3c3a34d71901a202a6b7c38b069135b628684949ad70dc46b4c3bd080d02be0ce80af1acf0f2c0da4d65910e028446041b3833a03fc0d94d63833a06ca6b0c0810329) (ReplayFast.packedGroup 6 0x984186cf45050d05c63c58d0482570884048804f04ae093412d8d1d19ba353c0b8804d0b920c34193875d0c6239d43e98e1f1a6237e4069812a800f319c6a18d05000e301c229832504421c1c12b824d04b6347466e8d4f009a0c34193875d0ef61e2e1fe8f428e0f027c6828cb5053e0a0c443440d8b5607a46de841a864b013c04f8d05010e00cc0188d31196a0a7c1418881088637b46a742878c7e356213fc5d50b66087410d81fd0f1607ea003c453000d00862df81fc800f341404f8c671a86001c02a8085006200bc65a829f18720a0c0b2881e800f341405e809f18ce350c0038c39005e062c68e83fd0376103442a8853011a1b6c01080eb877e101c1ca82a08043341463381bb07fa214c0758cb5017a2bdc57d8021050e09fc1928d9f03ee39ac12d8d310886353a192c3d107ce0f941f5884d10a2218415683251cb21b1a206c1bf03823c441f48575115622cc27b88b081d702f404f81e105060a7c010c87f1e3e212a003c15f1a0a023c633804901aa008473c81a7000e32d414180a381461cac383400798ce03546a1840d1aba12dc00380ea9ea700cc7a8c459010d3d3e2df81fa9e9b01440c480829e9700c40fb47619e1a35623a8c0550ec11cd639a875092930d4c1a6832712913c1e07e83c70aa6358a3b9c02b083607ac2588f06866f172411a820885ef1c7438d8df10c6207ac0f4820904160ec417b826d07b61c243b98336882f00a420b4f49919623347a3c4f111893d1615e85db043d1fee15e87fa9e8705c41b14f3786da101a2fdc3a7052f0a5c2fd8f369e8313e4465427784ee165a79fc4d90d153cf6264842e9e7716443094f398bfe3cde04982789c2f175c70b47978b46023c0128289014a1e5c20c4f3581aa04b2799c4b502ca140a20bc4b5082d3cc61f883a68f2b1e543c84f2f8bb210fa796c54309993cae1fb85771af13ca62cf85e69e4f03e40704f258b4e106a791cc8709b232422f8c5d10be13c861e08d629e3f0fa40df4f1d9bce141278dc2e701c13c6612a8053010d1ffe3ff8c9718ea08bc6414f178aa606c2788c57103813ba626486329d9f015421c4ec980aa1fe271ec577038d3896231809c925324ac1ab89289c3b012c15485c9041138662d685ea9c2f36a434a4d9d9b4e3892406c5711af120062a481b08fff1ffc644822b18f51ffe119824518e51fee2ed821a800f1cd4003443d8bc210f23fcc5d308790a9602482a48fef011471e47f1809e10ea3f7c22d1d9d1f9634f8e1880eb011c03a47e187721ffa3eec0431dd11f3e0238ec88f9b1a7c70b47c78d4638723e2c5531b391ad634f86b4835306640d441bd833606f20e2c3f303891b1e35086c68d9b1a8436646c98d421b22362c6a10d891f0e34f87e08d631a7c35846b38d3e1aca365c6a10d951e462218f108e831e443a047818f9e1e023d5c7cf0f991e8e3e787aa8f0f1f3c3d147258f0e1c92386c7c70e191efe3e387be8f431f943d0476f8fee1dba384c8010e111e7e400879e8f0720343c14771901a1dc23e0c7dd0fe11d263f787488e531fec39447018ff21c02289c7c30a251e0e3e085128f031f1428943878f060e1a384c781070d001e38480068e0f1c1c00347018e02001a386c70d000d3a4635b85b51d213b160ce8ec49e2b176421b4e638b4a398a70dc19f1c35103e351840e9c4308fc7104da387ce368a35fc6a50d7d38162ea8e049acf06746b340e18342038232fc6a70cbd1b4e35286d28dab1a9436a46d78d4a1b5a0d7c19d035d06c60ce81b0836f06740db46bd8d461af235dc6a30d7507060cf81c0838f067c0e341bf833e06fa360c6a30d813b562ee8ed49c07017470140bb8d4a02ea6e8c0611ba1364e2a88d929e2712142154f0182a2083c0664e33826a00523abc4431e011cee2e48e3304150a960dd83fd02660d8c3ab873a853f0a7c1c682a49cf3038c0c84e77809a04c473b8e789df7110c77d4f1180523bea787c0551e1b176421d4f0b80aa3782784c5f70c251e2e1f6878a9e0f0bc408a425180a6094475748d78376235a186c23306193bc619c83a68d13175c77845878b0e1a22782c1a7120d3c0e2fb85969e0300a470f8db71df538ce71985e69dff002c0654efd841e397a30dc5530c351eb640087ac9d4f16ec75386b70962399417880ec9df7167c7424ef98bbe0cfc6f740dd81ba12ba77bc0611ba539a606d852e898f131c7344ef5855e0822779c59d0bcd0c362e4830c9de31b3c34a4ea98b6a3a9a391c7230f8e1df47544eef803605ec0384eed867e370a775c33d1b853ba62e48ec89dcf02542974ee580b610fa757c5df1d5d3b8e2fb8e4a9dc317e42974edf8bee1adc30947db8fb61c9276ece3500e104c606a8165026102260c580889db738ec0354eb589d23ad276cc5d31daf110421d4ed580be13b421e46678c0a199a769c05508751d5e3e3877c80eb08c4194875700e91cb63fc872c811300bc044477f901a1dfc1c347398e721f743904ed18ba6056a767c2a900023b3671d82049d9717fc3174ec9845a3a72763c6530d293ade2ca862e8fa300bc042412b9d6e04aa3b0c5d308aa10ea26ac68b0fa21d82268c4d10a2e1352762c54f03613b0e2c6862e9d830e6c15f4ebf871a0afa75ec3e5068e0e2c20347378ff21cda186c32704150c161868305074d1e563ca84b50ff6)) (q (ReplayFast.packedGroup 6 0x1ddc5e681e904f61c7c3a48c6705f230e410f8035001e02e40eec1a503760ff40ee4d5984aa16bc716476b8b5e09fe1298e2c843f034c6a78afd15f2087c2d58d58843f0bc40038b9d003e301c0218d0502be09542ed80d31a9e0d0c036871f0e921c746f88dc515fa2be420d84190962119c6a18e85187200d413f8cb5047207a413d821f1c8e045a1a1c5af05bf11042f542b7800e2e7400f84b11b7a106a10fcd0503ca319c0af8c07034a06ec16d81dc83cb057c0698d4f000e2e746038d0504aa176c0218afd15f201747018d1d04860d0c10e821f049e0a9c15d82b7196a0074035871d0e3e37146f8876b1e3235742d781e705e20be461c80d71a860ff416f81e505062f347658d31088a106c2588ea5074e195e32b82ee9d9700d42648015085e02a408b41e7800e2e74121801d008601ac38e8df103d6079c2d582831a620d167b28bcc8687001c5ce8d0501a6353c7018d1d0486057c60382550bb60d0c1a28eb1996a1c8e2d98f80868b001c5ce8043003a01ac38e8df103d616642d58eb11a610d0e1a1834504aa176c57e8af90e460e9c15b8eca8e4704dc0038b9d1a0a034c6a78e031a3a090c0af8c0700861c8c7b18d31003e01ac38e8dc51ef53e061278e2c9ef7001c5ce801f04aa350c222841b0b3216ac716824f19693d8e1c682f101a6353c7018d1d00ba2bf457c85b11ec632d417d82f91aba30e401e84c91ef51c8e1c682f1026e034c6a78e031a3a01740038b9d180e34140218afd15f212c43918d310b623d8c65a82f9187200f47bdcea5002a389421747238646001c5ce8e031a3a090c0af801f0e4601aa752c0351d493c7602e833d04391d5601d85bd062a07f2069c007173a34141238c0704aa176c02180611dae3dec698801f00de1c7438d8dc51be21cdc21f84d71a863bec7478c391aba3c743aa80d301ae319c0b7812c8eab167c0038b9d003e106c25882470eaa32d47bb8773006a2f3278ecc07000e2e74682824700c209542ed8ed700863dec698801f00de167c38e8dc5087e135c6a1841908ce3c747bfc57909393c760af8007173a010c123806f1e3a1c827bdcf7b1a093df601c84289ef701840b8c44b02e13de620f849e9eef16843bb4f758b7e00fc2174f73812a383a13cc279074d17fe2ff82789ee3007c03840db81b612ba281c255000e2e7421f862f09ae16542c68d430306140c258867e9edf16542c6867e9edb17142f34e999d320c3600c804300dd095618682551a9d3dae1258eea9ed300fc21647358e6a07aa74cc34f1d313d9e2258f429ecb16c422b8f429ec700fc13f4f59807a3ba27a1c0391e253a4e23987a10a250c366b5830c9ab332d401b827f849e09fa455c5b111551c9e2e58e92861b34146ac8007173a301c18686311eb233740308dec861b3d0c68e8f5d000e2e74682804310aa1c6c393806f00d60c345e6808f1ec622cc61c4f63861a2f342208007173a3d7c7b0cdbd1a613d7e7ae85b1007a3d6c2158cb508ce0a0c052430d888222cc61c8035061a001c6de8b9c9ebb001c5ce8017003a006c65a8c391eb709642d98f57861e07f27a1c007173a341442a8d591eae2f347a18017003a007c65a8d310b66350c0c18f5b0e3600042208f129eb7001c5ce86311eb23374511c06114453d662e587ce9e330bec78c4f57800e2e7400c8f4388a23d0a7aac007173a01ac7a6c1831a853d0e0038b9d1a0a010c42a8d591e6a319c6f5816d00c201ac66e871b0b9618c43e74f3580be37aa6b5c5d31ad53bf62e580191df93c662d481ea9e1705fc0384eff85ca0d2a3bcc4410be50d863bc83608e6b1cd4076440d8882103277ec2af00de39e671d82089b7b11146a14d6b88a20c82459c007173a22c60bd8d429157113421548818bc2086a42ac007173a215465a82391a0921560038b9d10aa33741168d0490ab08840038b9d1a0a091c6a785b30f1717542f6477b9dfe02123bbc023050607a23b0c5bd03f91c1e2ea8e7c89d71454277448b8b1610ea1b2c3e71ad5028e04782830046012406a81a701450a960d38836800f001c0288d431a0a0a9400b8033006200bc0168d31196a30e45e684b50506122c14183650476110c206448b9a0a110422a840d0476353a152c00700a2350c68282a50442021c7a684551a3a09146a742a588a6014415283659bd6353a152c051010a06240c28c39010e0a9466e8afd15f2178c2e482610eae34c42df8df3085a152c23b8ecf064b139427542a580a21784192412b85f238843bc8364800f34146338007179a00b40958c07009201541528d4f08aa3c643fc8085010e337426b815f044209741548d1d064e08143ae8e75037604ca152c055054a170c192c45308750a9615284d708a63b3a152c05518ce04ac6038049000e2f340168d0509163374154822f04121d7473a8453010a057c192815f1a0a08bc0c58d1d064e0a92245c4531e150c9679a8c38861b34c42d88f128257013c0038bcd005a04ac143c453010d09566ac863f1a0904ae2298d43000e2f340278d050256347412e8d4f02e318fc3b0412b809e00b4633812b044202440b887770c620a1c1868d4f04aa3374026848b04090c361a9804f1a0a178c1308efd06190a1e0278d0506460c9c66e8f191e8a0a1c6a74171844205c41918325064e353c12a8cdc864b0d4c0278d050bc6) (q (ReplayFast.packedGroup 6 0x1764069805b1dae044c42a85e70b92337415e824b0a063472196c32d1a611fee42a800700de2e723f7c01d1c6e3dda3bcc1e10226034c12a80070bb2016c21f8779179a024413482631e8a0af43ee833b01a215d40e147dd9e8a0af40a880d08f9f21540038b9d008a01c40b78d428ef3353c12a85d901a6016c76b8007173a00740f0811310aa34147bb826904c61d4c7a2834f067a01bc0228c668bdf001c7a68b9c8b0b060c00041139a0a17bc0038b9d04aa034c0768cdd008e21540898cb5003a01bc38e8df1065e16145e687771eee16ac6ac8d4e8b0b1614069805b1cbd16162f78007173a095406980ed19ba011c42a8113196a0074037871b0c621c746f88dc5065e0a9c19b82091a0a353c2c28777089a07a45e68d431a6209ec048827f083230e42338773806a02d23b6c56f0da917be069825508820cbe02d8f0c82270954089832f0a271104786432f865e30e43aa8d5d000e2e7412a80d301da337402381131e1a144c6a7859d0b9221546a185e70faa3714751844b1a61144e01d8855000e2e742268f5b1a62350c68e801f03060d1676e8e8e865f034c15d8d31065e35ac6a7432f800e2e7412a80d301da33740238855065b350c17cc01b1dde38d477d42bb8226095415bc44b1e1909f625c8f2483cb1c54289411380b6034a076c0590ff5034e0038b9d01a633740768113044e0aec01d8cb48227044c1a28007173a301c02182b71a62007c037871b0c6203b40698cdd03ca32d401d8f5b05f107960038b9d056e34c400f8345180e010c037871d1b8a044c07681e51a863a3c2f7818718ce057c1a98df101c6034c66e8af715f607a40f583b11a0a09f43f7832d065e1dfc3b683008ed70d3c3ec821f8b92179a0f2c0d319ba001c5ce8c0700860d1415b8d31003e01bc38d8631043e044c1a28007173a301c02182b71a62007c037871d1be2371407680d319ba16142e48d4f03ca32d46828777179a00d439180111bd91ca62ca867e822734741a28007173a301c02182b71a62007c037871b0c62034c66e8d05055238740898d4e8e3f0f0420345ef868a001c5ce8c0700860adc698801f00de1c6c31880d319ba161410f4345800e2e747b082b781da00f415d82b71a850d0e3bf876305250aee07680d319ba001c5ce8227046208d465a8d1d1eb6353a15bc2b7179a0aec7b28d4e8577001c5ce84490576001c3fa8b9c8577034c66e8007173a301c38d863105760be66a787dd1a090aee1a282b781da00f40698cdd180e001c5ce82b71a9e08d42e482bb1dd235742ce8d4308923a6215dc44105750b7e2c98eb68577034c66e8007173a301c15b8d4f0b9208d4186871b0c621f3c68242b78b6203b412a85cf007a113421684c1056e147c6f5843700be13ba15bc0ed0b6200f4226842d1a8609542e78c07000e2e74047801900862bf457c84c70bde37ac21b822100be15cc63380cf02de0a9c0358d050e3a1c6c39486311ebe044c68e427f80361114742421f9d3a3412076c0ed1a09044e0698cdd000e2e741188c070086087a076cc39000e2e740768d1d02f2034c66e82310036301c02182a9022601ac6a7871b0c62087e102832718ce079e2288f3481db30e40768d4f022634120eec5bf1ed1044e0698cdd000e2e7411a801b180e010c70e875f069e22c403540ed9166034c66e8007173a03b465a82270036301c021806b01a633740038b9d01da32d411382550b9e006c60380430e3a1c6c6e28df10c62341474e81e70b0a35743bb85af179a350c16f8007173a006c7428f671a6103b668288b3180e034c66e8007173a08b412c85b30036010c035871d0e3637143188e9d0b0a350c07680d518ce017c6f58441089a3a1469840ed8e66001c5ce801b180e010c381808f179a00dc0fe82f1062203b425b8d5c81a7001c5ce8c070086095468280d31a9e044c68e8f5d1c06094c3b58c671aba077461c816303ce0d0c65a41e7847216a417e806b0e9a07aa0eec0d31a9e044c68e8d05000e2e740f28cb5047207720f2c03b1eb507760698d4f022634741298f5d000e2e74603804303ba1d4c1a7877900dd077612a80d31a9e044c68e876b1aba16a47018c671eba001c5ce81e902ce034c6a781131a3a094c0f28d0504aa0b3c46c82bb01a6353c0898d1d1c06319c12981e5180e06fc46b411383ca034c6a78007173a301c68280430486087c65a801d1eaa1c7438f8dc50e921dcc633816d04fe079c69882f105f216ac61c82b703ba044a3b9c007173a05f402e80d31a9e001c5ce8d050486087c65a801d180e010c7aa871d1be23c646ae85af1b8a079412a85db03ce0bc417c8c3901ae17ac2208773179a1ddc2d58d5988ae34c23b9cecb006a34c4391c5ab0ee513262ba8d78843f034c6a7872304a907960698d4f180e34140af81e51a62087c68e827f196a115c702427f8b62079c17c82fb18723574264803d08ae10b210fc5b104fe09520f2c15f01a6353c0038b9d180e34140218255003e07946ae821f1a3a356465a823900d61c746e28d43088a3a3a6acc253068716cc716421f800e2e7400f825504863d5438e8df11e323ac20f2c15f01a6353c6038d0504aa1dac68e8d59049e32d40f38007173a007c60380431a0a057c12a85db01a6353c1a1806d0e3a37140f28df11ab2093c65a85ab0832119c3b58d1d0486) (ReplayFast.packedGroup 6 0x2af40ce851b0a522b442668417096a11444af80a1122d255e50f895715b5287e11c83630ea60d3c223830d00de18fc50e804715de3f2415e8a7892af08e41b18753069e3b641868d6b14391e5e00b803f006600f453089e1146a08e43cb890992122b42492c04502c601aa484c17b00020aec2248a1d1ad62b6a3cbca0904721c746f88f771da22b6a05fc0bf1bda191450240bf817e37b42ec843b0882112c3cb8db50c8a28623cbc7970c8a2ae246ec1a3033e0af4068479788d61e5a395c39d0a523abc0fc865e817f0e841cb80bf1b6a0b1205fcfc5071e0e841508fcd0c7602fa072c04502c63ae205fcfc30a5a146c5058a63017e03944f28033091a2b0423589410476088c53e40e5817e282c296819d0a3608e447f80e5146e00f42468ac108d62502072c1a7141502fe2d28a0b002e0884731874f0ea61cac1a7879b017e00cc01e89e5146e088429685230a3614a40d1819f02e60aec0688a1e817f282c00b852d033a146c0cf848d158211ac4ab8909124a106420e80bf13ca00bc03d8a3701ca237205fc52d0a46146c2948447014a2b7c05f8d6b143d3f367e2838f07420a8429681a1033a146c0d18df90076123431d8ac1141628dc2358289034e242253eca7d15be175410d4fc39f9a3f0c5044fcd85060a245304a1394260ab41548a7c942714b4291851b0a52284c7e5c2ab143d3f260d1819f01a1294652882230472272a528ca51045a27227e3cfc7047608bc5284fc794ba088c53a4fc58342068c00a4fc3850a27e27e0c85d0392210a3e3c54d07921f1a0fcc31103f13efe2db85b509953ef63548fbb8bfa14ba7dcc54f01320244297839103693ede6d980351f253e560ec81db1031053e0a4814f002919ce18a8f948cdb19b433985969f6b0fbc2ba815103853ece2c9858b0cfd3ec61f7813d037d3ebe2ba813f03813eb62ba813f03853eae1f7814d037d0dfe05681b6852b149428f84ee85230a541bf82909f5320f40e68852842308441a647818d3e1bac3c04fa78bf211927d2c3cf0d791d1e1f187469e6f155479b4f938aaa3e4a7d0c3ad059a3e8263ecb59195e08d463e4f958b7a07fa163c5551f290b0e163839505853e8e07f8ec49e8b0f1c7a247cd8a6a35643e64fa184da0a4a7cfc4a30f051e063c086b29ef71a4c7bd4f9d81fe13327cdc14303251ebe16d860b0f5d3e6637c85829f2f15246c54f9581fa3e4e1e78d62881f0f3c6d98487081d3d7e2a38f5e9f230f9c16043018cca0c027c7c3eb080d3e361f38da09f170f047644f8987861bd42814f8787861bd42054f858de63d8a7c1c3bd06e610227c0c059042d12f625e88029ef705141a54f6987c615ac3654f638ade160a7b0c3eb0de210226b4c3eb1ad13d1607e81ae91b30f9c6cf43b7876e2364332874110123d12394c5b50e52185a7afc6f51b8d3d7629f86b2868709b41a14f5b8cb212ba3a3c74703791d8e3bf8763051d3d562a188e29e9b16f42dc86c09e8b183429f86b49e6f0f3c6e34f259ae23742780c53f0f993bee1e781b29dd3199461c4edd88be11ca3d7c6e507b2187c2b38d42897b1ebc25e4ecb842635fa6e8c5671ba13b261f28f369d6f0ed433286b09d631ed426f4ea586d6101a74cc56907c6374274bc35d05ba1002742c5b708591e063c088068fbf08441a3471188021c44359446d88be11b2325c7df0c95391e2a48e469cbf15bc37785829c8f359c6b18035014e03bc00a4c39876a30e43584e378b7610aa71ac5491ac5387625480e09c0b089c6604dd18c3e1b2a6e7c569018206f26dec5b903f936c61df8c069b5f0ddc03b81929af70fac1df8d698de2102a19ac3bf15f5080e1018334892b117c24a4d5d80b200526acc8070f5615f26a7c3130cf9350e6d886ca8e8b1d1424a4d318ae236121c3c2e304060e1c3b482b095fb1a8434382e315f934761e18afa9a0b177421b4cdd8ace32d622f87a898cf18943654c399b5e0c023d4c6cb0f521252603c3eb0de6102a5e6ce970bae3ada085c10b1ac51e1e3c38814973b1e0440a4afd9cb21b3257dc3e708152be62a48f2095ef1a1c36448e38ada160a46cc3b10a76028407481a891af0ddc04648b18de60fac6e747b58f6a205242ac5dd1da51fee3c388068f9f0a6c13986128efb0f941b38d6883ef00ec0fb47798a9236fa3bbc549036917be02f84388a070f941b6840888ab0fb477882c886c716ac3bb436188aa3b22196cf1905f60d8215dc04300d509563a6800081a700d408b819d035a14ba003c25501a6001c197417180ae35ea089ce370eed001e228811301a609540038b9d02e20104022804718ce33742ed82bd1ba23c0421f41719a9e09542ec80d300b63b5c0038b9d057630e442a8d0502e20cb215dc2550bb2034c02d8ed7000e2e742818bcd00320aec1a787fa8577353c15d8d310b3e22c412a85d901a6016c76b8779196a044c42a87d90efa179c2e48cdd057a092c6e88d051a3a0c8c2f7836305aa238a281cd4f01a6016c682850302e234c2281c779196a00ec069805b0122005406b8c6704aa353c2ec8ed7000e2e7400f859f0f9e1c74390834f1b8a379c3ec85031aba3a8c6a148b381b20bba458cd4f04aa1764069805b1dae21540038b9d02be350c15d8d31003e167c038871d0e420d3c6e28de70fb23a3c6ae85038ef232d418a8d4f04aa)))) (q (q (ReplayFast.packedGroup 6 0x165a036c155002e0e840d0838f03460a6c6fc851305ee0cf45028ab900322b340f68221045a090c2c28a75155a2b9c2ed80ed043a3c7450c8323148a010c0b784d900da1c7438d8dc50e6e3a3c0988ae30eaa28c20f6cacd034606846fc8ab90a3614a400a803b03da133451884b510e11616110822d048629d47578aac867b02fc1c783a10536173c2dc85f70bda093c18ac3a1072e068c0cf862f01920afa17bc155017e0e3c1d0829b0b72068c0d089dd0b9e0ade00a81ed0bd905560aa851302aa005c17b8449056d0bde00b863f13c903461d083970346067c0688de30641065e38e806a82ab065c00b8155056f18fc56a4197817e065c15b81a3034237e418a42b78bee16e429183970bb2165c21f862b0d1a1b5213fc5b705ed065e00b819702aa280c52d82470fde18fc023804315aa29c446e8a16832f27640aac01702aa065c4ea863f056e27920cbc017017e091c0cb8a0104fe18fc3248ac1159217dc3fa871b0fd6176421f8ee30c56135c56386c30b8e161c3834315817e16e42fb81a10a360e7429481a3002a176401d85971dc613340fa865e84ff006412387d50fb237c41a78f77000201bc52c818302de011c5558a411ed629b20cbc017017e0e840d0838f034637e414d81970c7e0adc5054197848e0c5413f8649032d0c560d181a11bf216dc31f8a6305ef120c039427f8b423ddc6fa8706832f091c7bb87ef0c7e1d4c023834f032d055600b8155017d065e17b85d90bba2c120aac197048e09fc38e834f1b8a1f640aa8e1e84ff09fc0cb42f78a4614a40d1843f05ee2a0c2778b05141e1f741868a2485ef382417b8ee3122e292a17bc917149909fe12387f4832f065c4e289d304fe088411789cb1d5e148c294863f13ca176c152cf1d121509fe13f85c70b9227b44e58eaf049627247bb87530f36055213fc0250b3e06840ce85e70eae1f544e38dc51be2106c7478363096227a44e483130076045a0cbc59f0342067412281970bce1d5c3ea87d91b8a37c41a78585138a271c012836308363a3c4e484b113d200ec128c315022d065e12285c30b8a171c128871d032e16142fb89ed0c92392c4f842519b8a05520cbc58513c905562e485c70b8a170c2cf864902aa27944f68ee313e1055600f8ea30832106c23384b102aa2c045868ee3161d05562da8155160a3b7c58941558b6a194c7548b07150e17dc71f4017817e27f46f68a951522005c5458155139e006412484490306000438e834f1b8a37c43ec8197151a167c7478e1f0e0e2a842e185c5154a16d43298f031539065e0d081a3054a00520aacded152a2a4400b819702aa2a2a0cbcded152a2a4405f88bb088625644b04155830206840d18155002a00c452a823f00fe20720aac1a1034601f400a40179f8a05545488ded152a02fc291852911ea065c5348017154a094451e84ef04fe110421e427f89b20bdc13f89cf00fa22ea13fc8f50342068c1208a551bf200ec5468a2b04fe36e479942f791ea24fc3834251954a057c0c489cf08923bac110878b0001005e47a801702be094475789cf04421124000869d0e3a2a346f885b711be108445d419791ea005c0af83531386065c2e489570e6628f40c48187139e28ac224804700020be41a78a8d0fb200fc38382f714a905565488ded152a06840cf870b02aa0c8c19e834114d22a947e2895f0e6623d439d8707008e1f544e78dc512111c2e3858fc492c311042218a8d0b6e0952385ca3d152237b454a80bf0e1629a44abc95712bf112422189cf12b300cc54649578e66172447a85e7127f1f543ec8dc5069e24244e7891782de0002399c229046a295401889ce8e1728f454a8733006600bc1288909151a28ac5528799088612d40b284d90e151cce2f08a9511ea005c51e85230a52273c224816f0e662a3434e890b89de10fa34eceaf0442092c0008a550e3a37146f88e8f083607ac55084b105e216d434e473382de011422488f5002e148c1cb803f007a2954515824101aa3bbc38e834f0e6637c43ec81eb05fa2a843838aa50ca60cfc7538e870d2e17dc36b4909806600bc5468791145523d62cf85a1151a00fc52a48df802e00fc01e8a55145607ac17882fd0d3a2a823c5c34f0fb21c1e2e385e683eb1adc1d0838f1d2219f40fa829a854b00fc01e8a551c4228aa12ac483085502fe1d0838f05423f1405f8a9913fa0a945468033139e2a4412a844108921e2a2d1c74d00d5095601989cf007a28ac548817b007e2954145819d0a4614a412a8221048208f411385a3152a2a2c5348eaf1c06175455284ef147a087426c890b11be258c074836912b1095612a8e628b4700cc4e7803f14aa00f428d85290842133c49f8241044e2a543838a68854b02fc4fe8a991f8a005c296851b0a5210442d1846b091a0a941458a55006200ec4e78a2b15221334222817b04fe12d447a879d135a1c94000806d0442011c0228a69147a374c218814504391e2e6f58a94854b146c2968411091a02fc4fe8a9908d60e3c1d082a112c102fe7e2838f07420a8405f8a090f1627840188fc3005e28d40ce82a48f2f36d450e478b9b6a02fc1c783a105423f143cb8abd002e28244ab8a6100761e2c56d8447048e28d450e804305f22b423c5cabd12ae29843c58ed912111e2e2d98221045a1e2c53c4909946a242438e8dc5146a) (q (ReplayFast.packedGroup 6 0x3e9221ec0610879214601f8e6a908315dc05d878b1b0a175c34d481d87d23eb23fbc5710b051fd60da8fb701691fbe1e481050cea0c6a3f5c20f1afd1f762b18af68f2f0f2c723478d89e236323c5c57707ee1b5239dc13d07de0d1a39ac2c1058a02446ae448987ee38f214cc037053207fa23ec47d091214ba32bc0d90cad0cde02383368e4737146f887228e6700f479e472d963e088c58e472b97b22f841138b208e17048c092892a8e03176431541c98392074442046e785fa07aa34ec009087519ce24186128bef00ac2d581e88bab174c70c45cf8f3a1c9400045c5806e005205cc27b017116160048db48833167c20c452d8896146e2418df2882f17643174315806e0c521ceca5114d2295411389ce867b05140c843158b720a640fd430d805a020a128ce29103102fe2eb862e8117022c186833d157a02fc530802b011611042288ad115b609041288f0b073a28d405f8a610116114456d8241067a2af42d5802b08820e9429681a1033a148c294871d1b8a37c420d81eb09620bc408b80d306290e7605f8a610116114456d824115a20cf455e844105f2094602080430f2d02fe1288009006e02fa128c08b04a2114456d436380f20052128c08b04a20c3622989e084a30cf455e859f0bc6022c22081a1033a068c00f8363002a2b44186804100be0be45248a3502de01c438e8dc508363a8c258825115e50cf6225808b8a36022c02d8a1c82db16a417e87348117146c045805f1491022e2e28abd0a360024045858513c2007400c8a61141216fc789408b8116146c0dd833d00ee05b44f0433d833e206c0b58ad082db171455e84171412023c0458221017a173c53c851b008200241d0838f072e2a6415f82a1055205b443c812715623f0c38d8e6b124a0cf2045c5d513c2046c2e78a790b8a2af40ce8397073a067c20b808b141206ec41981a7146a062c5588347064e21422eac0bd0b9e29e41d08397033e2a6415f822d055206ec49045cf80c2146a2e2c8bb0b0a27842228ad08b0f17343fb416d845a0aa40b683271d9a0aea2c2c0550a3702fc6f68adb082e2af47e2802d13c2144e22388ba882f00e42428e4e86c706840d1806100290cf61878a34862b002405f41278e5a18c410280c3024e1c02186ca79046a2b6a17bc85b0392210215bc8cd11a21b9c45a427f8a820eec35942558ece1e320facd65108503460e5886a8147028c534824714e9028e1168235152901fe0e5884280db21240e58834802f02fc03681550146005c03f8fc4802f02fc036815501460e841c7827f00da06840d181f5017e01b40aa80a3002e0674068825505063f14017807b144e069c40c817714b509560d0819d0346067c4258837002a072403d881e81a309541d083971e1a03441624255817e01b40aa80a3002e0e3c1cb8fc913ea095415682a9141627ec71c840701d909560d0819d0346067c41c884d0392005403d882082ab16dc019845904a9028e036819d1f8a00c401782b7014627e47828a26814701b47e2838f074200c414d82b710c600bc00b80a3050627da051c2b7071e0e840368fc500620a6c01780a3002e06740aa8a0105ee01f445d844314050bde500851b0a5213345018177096a236a0aac28302a90ade0368fc5005e00c40518017047627e451381a70679028e17b8a0500da005c0d081a3062a36d450c830d056e0d8c7e38a5d0bb608dc0518aad1e3a291219ec06d002e0e840d0838f033a068c16c8015106e00c414d430d85ee281403681a103460c3419e4363946200bc00a433d85ee28140368017074206841c7819d03460054018829b14ba0a0c47f431585ee28140368017062a36d41d08397058a220218acadf074206841cb81a314ea0b04155831503ea3f1a18ac1a1033a068c480830d802a00bc0d38a3085ef01b422d85f2856f00c47e242a58342068c0198014814320d443780a110c507d6018801482ab069c47f4131808e3b6c393406d82aa005c0368131140a2b7c4ee81f5054a29d411680470e4e1d646f88fc5007a00ec55c807314b90a960d081a30bc2005401e803b1572297411c83630ea60d3c1528a1901a21104000817f15990a9676b830c83eb055409889dd002e28140368adf074206841c78397034607d406882c514320ab41528df9053629741418878854b005c0aa813113ba0e84036839703ea034416282a5140a286456f8ab9056e378453a42b780863bf42228acc854b0884116888114e907d651880170a46146c294844b099a07d4110822d0486161453a8aad0bc20a920faca050882112c55c8acd02f60064000871d1b8a09f457181a30342005456f8017017e19040fa8aea8263174c1d0838f02620a6c05f85ad0342068c15b427f853606840d18d8283db0e3c1cb8406826301b400b83a1072e36d4162813101db03b416a82cf10fd03b607688788263005c1d08397058a0e3c4488a130baa086c12984068227376430a40ed85b62232052ce23014901b66f6806c80e708e41b1406d817e01b413f8155002e28144ee8ab9003203b40398a5d06c616ac3a9834f0a26044c18680471432237453a407393ba144c2ec85f7062a01cc02188dd143101ce2dc807308ce03b413f8ab900de1c746e284190b4e2b8c0988a31082e2b32098c03b0ce503b62fb8221045a08e41218a7514ba2ab42ed85b90e56) (ReplayFast.packedGroup 6 0x32fc1138b708457090c115822f048a2d8a115c24316ce08ac5be4be197c22d941118b5497c308e41168c78976f0dd40828d6085cf0b9c7934b57839a074c48a4b518a6e14d44614a999e8220b24f8c86b03b220d24e4c9c707ee3b540e1495d878a27c2347c3f10d1e2f8247cc46b12b9021e02a8031010d0c2e18589c891ef1a941728f30846308c447c88f70452090454c48f9846209241198a9891ef2d4411a8c74846308c447b8225047a2a6247bcccb044e2df2118cc9718f608c45ab483d9f2a20f40eb882685af0b5c47c84f111ed2db65b68cbb198209245b04b6d976e2dcc1198b6c976f08d41188ce094f3164c2574a0b80ae016453c42d19f5207640e9883285970b44165493d8af23d22165c88d1c460b2c49e49e5976e0a2c64342cb859621aa4d7c5370a6a14cc4d749b5936a07440ed8852936b206c0e9882689770c6c32984bb141521e66248b7102c6308216bc4f909fa26d2168c2d110f20b5c4324863801e2792168c2cd05a2218a711c2cb10fd38860088009022d2f0e5e181a7184d0e1e1ee82d907621a841c34e198a9a19ac35e4e05927e36944b04e039b4a1aca6fcc2e31b1d37de0a0821306990ce61d38339057d04662aa81189bdf16f433d4abd8ca619ec2c58dee922f153c48b46818b7a1a023bac0ab01f606ba32dc00b1579032600580090191080e32d82ee825f0f74343812f0eea080a6dacf9301de36d47d84df587ca102a6f1c5b50d0136e62a980fb1b711fae09b87ea9bc31e3c3ee4cb58ace187c65a438584da0e126ecc1291601374e1ee812e8d5f15d4744428187620a0417d82f30d5d0e1e310826d070d36e605681b09b6b3edc5004da1875e1aca502c5dd1c61147e28f8a049b1f09b41d887089b1b3e4c7db81149b0702bc24e4d7f9b4e3c221e6c3cd074d35962a58f79091935762dc861298cf004c00880ca9873197425682ee95d70f343088aeb1b252f861768348969b083c1f68dac8c2b004c00680b281cf199429e80e7187104ce37b8334825f158c30a40038266000c0974b13876a2582587c3e91b412c360928b0086970bac1a5420b8b92082a583c3e71d492c16329869694930fc45244afd8ba6165a555c3ef15551fae17587ea8bff12a425382ee87b70ae42ff438587b618842b18afc851b0e14179828c96030f743438e570fb91abe3c288090d5d044e2da811284373ec409e821b0e7507f62d981fc95ef16cc14f430181d20c02579c54101d23ba2577c58b0cf500fe1ee8dd0804300fc010477f84d61dfa041c00d0022020a575c2a1053a00dc3b04a9587922a542044ae387b237424e2c6271389296e5718a5b01690a4e1d68292822300240884ae7858a0b0402c8e4c95c7003c00480b4821b10940868dd4861b0fcc18680c700a206fa56fce7b01092b6e1de8e4495ab09d40548e2495a3107c6ea4ac99cda1aba366c317097607ea30ac6870d99176e252854b083e132a0a6c5910c29051e0a681470029087610e805d057d0ba635382e8843b0b1415f85db04392b1e2a58df695830fdc50b4abd8012032a54aca9510b517fe04b85fe86ff154c1e3837e8cf3194c2fa867893f3258c1e3819d0aa63c1c3e2861b13f2257a3d6c5630d0e1f7427a84a3024a3ac225dc3170b7a0c6a237c79f0f5a11bc28884ba8d6b0ee41498e6d0d69270e17289c2956315d40e34aad87d235e2555c57502a2071a552c5dd0d2d2a861f48d9e953b08fc660421b84360d2a54ccb63169a08fc5b34a9586263e4a546ca8d191238145b94a8d951a08d41208c728f53159c3d44a9182823b2a546cb4f04522d82545c3e908112a1e28f80a70139090e1218247045a332a541c6f7011929f61ee8f2494f30b941a34a758386015c6bc4107878a041c05581ae861b020c186802f035d29c63fe8a6d9ae21f72534ce2d0bda174436c4a63805a021210dc5df00b2086a530c5d10d2d2976028815894b700340ac4a5999ea33c431b8cf294a311042f34a4b8fd219a2524c6930db1291609f81909483177c4e34a3d8ace319a51bc04f00ae063a209c41308e128d628b8525091928c608282e7143d28ae09d8e32944f013c0434a258c1209b41474a1f826a387250ec4a51ce11c660d082e70e3128060638a0094331bfc3c5437f820e0dfa50bcd79012227a2509c5771b09283e04b89e8941719e418d4a0981ea041c00a4a0588c627a2501c58b1d852806062801493fb070c6c7815893f700ec0fd410b8aa60f1c08587c51ac6071430d89f981ea00523b9cd630ee606d24fbc059043927d60da8d63006a3972174c2e9074d27c61d382730b2d27a60e18d7900ae032a4f2c01302b12786243849c93a7107c26849c986060e9a4e3c57707ee1b624e2c6290b2d270e1f783a6935b1d9c7d04963878e042a4b0c6071eb9257e1e38d6292b309bc14e4841903a2102098c22d0261255e0ce8fb885f3110c17c479588861e5230dc00b0c3524fe1f08c668f1b15643c649258b3a1c1a373c5a90dcd24861f88f7a922f12947ce490b80362492484c04b1d391f761ee87dc83f316f40fc49018a7a3ada47fc3c31ec109f62228ea2805300a413e410b8a9e042a47ac5471cbd237e1f4880c91bb364471347c5833a1f120e2c19f0389195e1e081b2853316e414c43098612195a399c5bb0e65236e01f8f4e91030f0c7af485b8aaa))) (q (ReplayFast.packedGroup 6 0x16e42f086a90d4a0c441108029049e092c10f824d0b7216f412c82a70bc207cc0f88179003e2b94523804500de286c38e41798d5214643528527099605e4188c6450c7e18ac5784179803e2abc5728acf02f2173c747417982be39840bc42a784b200a41278abb151e09342dc8645157d096601485bf049b1aa43538b7c843f00a4127824d0d521a9c4ef85e10b2e16e44f1864513a1082635486a30ce62a6a014c029041209344e6821f14de3a9c1108a6b14e61aa429583a50a42146412c8a85140a16e453d4259888e167c00f86a70d46171c38387570faa28a46e2830f066e3a3c25886811501087e0148a6b04123a442ec8a7e8053088412682090b9200a475389d1043e1f4c31882a70faa202c4f5859d13b60c44220844313ae146c12c431193d60c8c2cd89ef0ca2276c6e286a90d4e1464351852706223a442cb89d7099616e425989e30b1226dc302841486230c8c2cd89ef13a20e8c1cc85d90582279c18882ab086225ba2cdc6a70d4a2a92188c9d107460e6435282c113ce0aac4bc868712e90a9e10382a7055639744f3421f8052093410f89d70b7e08242e482210d521a8c1888e950ce6278a188c029049a087c4eb89d104121104322851b13c5087e126802913a208242e482210b3e179c220863f1d72279a014c0290c621f4c3ac8dc504123a9c11083111016087c5478a9304fa2a8a10fcac5043e1124223863f1d450cde2cf84471d590c4635386a30b360c4419b459b8d4e1a8c18885c90b36294428d459b889609662df83a30722146429381dd1e86133c15088508053011c1048221005211242238258866f166c2ce852d15e9096654987271d4500a675386a70d460c441108ea70412096401489250fb20d3c765804704423a9c104825900521c9c19b82a71cba2b0a492cac50442087a014c5c9008e2a3c2cf880b1546179c2cf87d50fb237141a78ead005229842588a2d02be00ec187811501ae059c51f480b8d4e1a8c188425984123a9c11086a90a561a9c1d285210a321a8c2df825910162814553892506222a8a405c7d9069e00040bf8a9286230c446f74635854e397212cc2210412191402387271d2217642968af0841338f473d8ea704b209344ef8abb003e38f45198a77152e0884104875f069e3912104c0470d521a9431a8ae90b9a08241538e9c8c6b1aa435386a50bae202c31a8323054e081271eca331d4e096412689df14ee011c54b822115c21c9c3af834f1c7a2aec765c01f1c8938f653b8047152e2b84393875f069e38f450385bf1ecd2146187885094673a9c12c824d13be28cc55d8ec3888a2b3a75cc6a907460e6435285d91d6f0cbc15f863494673a44753825914ee09344ef8a971d5217644288ae1061e28cc00d817302613aa62df8ea91ece281a754c3a30722027c29682a09d4f2bf4126826695fb16cc51747478ad61d1a517c6a90d4e2bf20bcc18302f228ba4b8c61f12e13a9635486a50e013a8e55b8ad71cf717647484a61888e3dc250dcacf1b8a09f24b4c6a90d4e165a193c391056f0e6435186a5080e1be212bc6a70d4a2982126cea5088221541268ea50882148429384ef1d9d01fe03f88b4849b3a94028824d04ae110415b84431e1a096a15bc441152618fc7878ad684b739ec547425787323a442ec8257049a0e4429085190d461a9420386f90b06096c15b8aa884b71a8c35286f90c9218fc584424d84b62a5c1268a771d4a110412b8ea3064e0aac1548ae1065e286a193ca77155e291c193839f07320d1c22083a31d4e0cbc16089689d4f29dc5578a47064e0e7c1cc834707463aa2751c25b049a29dc12b8aaf1d4a11041d18399073e3b54574834906523a9c7518ea9857e25a654b8aaf07220e644b44ea39d4e096c1268a7704ae2abc75284411daa2ba4194839f07320d2454b83a307223a8c1608969880e0ff44b44ea784b62a5c1268a7705560aa45708ea3143529fe31f8a7e9d4b114c45d4ea388a60cba74ec5d90c693a4635486a70b7e165a72fc6a90d4e397c2cb85c30bb23ca473dc63f158539ae31f8af09cbf16e42de8e5f0b9229ee3228a7a9cbf19147798af49cbb1a940674e5982aa2b0a562c59f0b3a2b1235ec3c30d79395e14281e89c9f0a145d64e4b8b7635da334c60b0c12230a2d3c4b30b4e19a2723c57107d2070a274c4e91a0938f600c8e3c9c8b011c71ec22d00dd1fa63f481ea9c73152c2654111802204424a1c60b128523761d582db0c12237235ec6f50d7935de2a18d768c273efc30986a91dc12c361718b0c9c670efc7644e3187e615dc7958e2d838604d45004e298a72210a711c2db080133061aa8400992f174c21b4be18d4209b472c893e897b240433284bc8c37067430d47eb86de1faa545c3c11515287e0798a1e947b0f8451e46e78a861fda093c0270dcd012602481268f030ebc3c0494982362522121cbe104850c5e18c8f59062d10be2dd842e98eb038c0c640b1801e00240584b7d8bc2165a5b6c39307120c624e1c013001a02d24d2c5550d8107262bc81c885cf12a4173499b833e270a45eca091ac508ae1158b6c8a6b14d429988bc8feb15546d980910fe923b62d8842c90331a1c4d244fd89fa23ac27c899a89fb13f427888ec8cdb3dd418c41c98392206c0eb8832839307240e6881887930f2433686c096c70ca44a54243990e) (q (ReplayFast.packedGroup 6 0x21e0f9825b010e22ec12d82fb03e50c5602a877a85f718fc3228ad715e2110c72c42ad804a08ec1178a5283e7056c0f98e8b14d507ce012820103e6098c12b81f313a208a45498449129907ce12d82ad04020e8c1cc86a5153e0b040f942ad9526110c547825b02aa2a7c31b8a9a84af009452b424f855a285429585210a32149c1548fca849b3a2c131420b87460e6419782c10bc21fc20adc15b04a617ca0adc6a907460e6435285d30416056c2f985eb04ba16b4126824f1176095c2228ad70c762b4a12bcac30c762afa127c9e70c76278a126ca93151e274411ec4451175082e2e98eb6840f00944288a6483e7188c4b840898ba21a52038c02514ce01c40448aed045218d2044c071011228ec110802514ce0e4428c839f0a4e174c73e8b11063e0bf41038acb09a612e44c0407180e22b6203ac753069e059c15d407180e22c542908399073e149c1058acb00ea293c27784d9087a2a241a883311312110c2228aed06c227ca03ac20b00e22c5403a8f3515d901d60128a67159616ac01580750d4e1a8c2e3844304b21d5c70f8b1114761f5418980d7030e371439181f3006a12c46f188ee841701c403a820b0bc2174c576824d00be093c224823d13e5093e038820b0bc2174c1268a8904ae093c4f9424d962a2a242908399073e149c52784ef06a21364198898c841701c458a802514ce1484293820715da168410587070fa618c41268a4f09de3a0c21e8a88849b01c458a820715da009453385a104161c1c3ea8df1049e27cc00e8e0104ae2a2412685b70d65095e0128a67162a2bb42d08707003a1f641a780471e15093e02f8075047b00cc0c480848417081c576844913e601547868155161218dc57f42078d521a9c19b4071917601c45768ad90bba1c1435486a700aa165c4f985b1088a2b2a038c5dd00e23b4c4f940719daa293c03a8ad9004a299c00e8241008a05bc22480710e3618c4127859b15120c8c1054075865a166c58a8075065a081c012823d04d2370a11ecab3004a299c4f9823d151209945b1407595660094533820713e608f456c818304ae2c543fc8b1105f6194403a831515122b2c2d8824c8ff316bc517425784ae0cb610389f311f22bb43fc824d004a299c559801d047a0c8c4a4832d162216ec2898aca9293081c4f98ab303062b6247cc7f9049a2acc0128a67040e27cc11e801d0b5e16c45888acb1e321d4c3cd827d15b11fe61cc839f06923b541a3420780aa081c31ace8b15110cde2d88596840f081c1cc839f04020d1c2cd8a4f04022b640128a6715662aa411b85210a4e2c5427784d90ff209844a44207840200945338ab3155208dc1cc839f040e1d743e08ed5162a0d242e68329066e09844a543378d521a9c3fc85d309ae1a2c3288b110b5e165a103c02514ce08dc76a8b150b9a0ca419b82070c6a2c22044c02514ce02245598237155102265548221004a299c11c822313e6022454448ef95962bfc0128a67074614ac1c8851914220a8c246828b11f113f625284ca8523078c14844f589fa26744d184f511dd25d61d58e9692df0fbc09e83691dfd136e2b184a30a6615f43e487b109b524962b786d290a32a7c11c89e6892b188c24a482b8aee1c9a405c3671bf51ffe2ae893e8fd30f9c6d64755877e3e32393c6f10d7d1a063ff8681046e08ec1118cca8d031a041128a9c8da30f845f046cd9ab20bda35ec6f708151ace57f828515511a5e11c822304762d9a340ccbb04523382339c4f10af918161b68da28bcf0efc58745df9c063da22e7c02507460e4414e45c387d61bc46e645bf85ca1b32204c367081106de1e781b68b7b0fdc7d6447192c2181c40287a108e116e66478c7f045a2d6a2d3c3b51b2224022cece0b0af913261f484c88a5b15c428dc5490b05133e2d28e5688370a142fb441987e63eb220ac5151ac50a0e1418bc8867f15cc297433b86763bc219bc3290556081a18ac5a900561fa42d3408980a60222188c3c115f50bde1dc86090a6e1aca153c4cd1c6e133a150c08d080e0f0c37b421f8da218aa0f9c02b083505e62a386bc804b0094225821e810f18fc4f34029889e3b3a012cafd00523a9457080250c762a5a014c029004a3a943228a9e805318dc012c17900521aa43538afd03e62aec56e83150b72281c1268597152e009453b85c30bb22b8415582a1010e277a150c22d008e39e472241f38d521a9438081f284b73a2c75c42599d1e36dc70f41f383e6096c12685b91d16114c12c425b8052096c5358235010e274212dc029045e091c4e6808788a6021a0f9c25b02f207cc1508e6b0b72093472f42a18b3e05e47b68a9e83e705e401487d51b8a07cc54d831513fe009420c8467054107ce3ea8dc502f200a431f8af1062a28340128ad70f223a3c0f942a18d521a8c6ae425993c6091c54d424f8d4e1a942ef833f0d2d020e0418114843f05e445d420980763d5a0f9cb030eaa28e20f8c1c905ee20aa0bcc44102f207c40f9417982f22bf41048abb15fa00a475488da841305e42248ab71d22176456b85bf0c6e18fc10441f382f2275c220802911b616fc1d183910a5a3d0c150417982f2111c220844313b607c6014808682f300a457e8ec313be11040434029805205e42208e8a82f300a412685b90bc2093c0bc8a9715361aa435286370c562a7a0bcc029049a) (ReplayFast.packedGroup 6 0x25fe4bf89a90cca267a54eca9d122d13ae28b84ea9547226c48088c4953f2314467866511352a7671b8a1c8157029c0554a9b884638e2055c0ab029d197e255865e952b050c54a4659814e19620a4c57507e635e40e1814914012a5e42e81cd1085299e53381cd14e6210a533ca6710b92a5609c801495131ba44674a8790ba2a160e8882c82b7056c4804a819c920e9a1b0c01506c23e6a53fc1d310b929ee0ed882c94ef21542774a6794ce29ce2bc8d8294cf299c537c8b514d707644214a67903a299642188b383ae20b2176c40f0e51022617680888c2f0e9c18488b31016163c30b47358e6a36a445942798022002408a4083805e020a009c01301b209e252fc3f306291966055801481bb196406e4a5b8ab622f252bc3f304de0f2c3ba8415142228045158a871af1105609a80ef0829294e2a2857f0932277a525c05102b9291e1c48a168eeb0f2c3ba47e19cda1f8251fc0ad1b8128ee2ca82ee8c5f369448045958b26165431789c6931b1a9c6fe4933931a048449946358a9218d2239c60708e523de7be8e15100121065008ad490570ee447b42e99b821f1472980a9028e284212dc2e904b51af61f386bc87b70fdc351819f078620ac378884107b63aec3c54a3987e638b434649598a921ddc6b1803507de2564048880c946f189466e436b87ca0dac38f4a298dea2a5236ac5dd14510e3e2b98389071e1b5c7de86d48ce315cc252854d0d461aec6e3867107120e3c36a8fbb0dad28ce2dd8426945310fc7048a1580b612224abc275028d153e1b38ada89930fa42ba8a290991134e6dc80a9015a28ac50a41c78aea053c0e344a98a3a12a40818a011af1105e2e886d509a60fd420b4327828636cc056c0a9015a0052084c5af0b5a202a07bcf930aea129407b8109064e255c2198014864f15d4252854f033a07046bc8327029e0e647734a2d9b820cb47904a29865a070a3e6c55b0f99289650b8dc0943712b40a480f51e35285651b81be94230fcc50081be941b37747624a079d3636cc7c9832d1e5511162248444940b0cc473b49ff8a8e1bd42c147279e560cbc39349fd8dde103a4f9c56d1d1127ae6ed8015084a13324f3c6751b25277e038852e93b710dc21c858b001210aa4ebc42b09f927367d7813f1d1227262ee83208c6b0f2c6b380a71ac602ac31a448b8852109c004848a934b00cc4d1c05501092676127800b08550e7e1cb838f073d1f9616a86230fc926262a483cb1ace0cb46b149818c3e1ea24b8c3f1073d23961de8e428f7b11dc73487bc86b323941ac835b12fd2396472835511e11b062a386c092b315c40a381c2929b0eb471147f5879e1fd217dc3eb0786154417d4239845a08e4640494982fe2dfa4a2c53d06ae1fce1718ee88c971f6430f864a8f7f1efc3f9472d805a013c728879714c50816154804b04090bf617e872c90af194479f472d949607aa026c04d1d4112de456883f0396215a0bdc72d045a08e45eb416582ca05ec59e416d896e009c0b642b387c20aca47ccc7d11f233641138b9091f309041148b6891ef182429b8d748a13188c2844023811e008a477ccd7195a089c5c748bd8a6e356448048ab878a23da444c1ef12b121b62a886c08f1f0f646e882dd0f1d11362268f58882b10540e146178b2a185a0b6c0d502d9214604a847b1c1d11fe0ce8573094a11fc48b480b879e2692383c36d0d311116022816f1d021c1a1a2c01f088a0d12006c00d0012056210fc5d7043d1ffe1ac8b0c8ed70b3c3b547f98dc61ffa3f8c3e5101513f62a184fc8fb31b9457147d588a63c3a17bc6e905ed0a0614582808fa729d44fe433987da0ce2085cf0702150e161d883848ef7218c52d437d878e22f2180c3bb06010a361be828c8ed70ee451247278aee2722185c02506151b562b985d10da90bee37882fb0e4d1c8e25484cc873f1bbc1cf43cd8d460f32052c3f5074d008e01180a503d11c161718dd88dbf062427745b98dbe1f720dbc555036d0e0e36e893e84472ec458b8227175105f62dc817d198a089c5bb417d8472088c5b5417582ea05dc0bf8181166505d60be8b7b02ea2cd20bec17d02e630920b0c38302c2059c0b98c0c82c30e0c59a816116810e0e0bb817f02d62cba149c80510121d9c38b829307061002369c11b16011ace0cd856908be3a4a334c6691106181c444469b94020b1234ac00f001202ca348c3e91f0d0c6e172836906351a361f9880c8c6b0fcc0b842fb85f61b522dbc3c10a921ddc2db8d628ba31a4434685968b6f391c19688de8b4315bc37983eb0da914362b881c489a715cc36941718ae220340b881c2897b144426e439f8ade151c36a82fb0dad0d8e2a48f6286c301f41b143378b3e011c11a876b14c10cb6048803502e10c9e6bc838903690c562a38571079e358c3bb8fb7101a070c048817085f7175c2868dc6855b016c21c40198086006403542ab87c61b746e8425b8d3623dc34a424f88761644232420b9bda002445541f38a7a12f20adc7fd1ae228f2043c67d1cca1332038c071064e021c0ad81f313be082c12d8ae107460e6454b8e8b0582093c448420b8a42149c19085dd1d9e13bc0c4820b062907ce54b8e8b14ee018c012826314be08e41d1839904b60b0457082ab1289021e0ad802503e63a2c043806304c60bec156886c85f7112412d863f15ad))))) (q (q (q (ReplayFast.packedGroup 6 0x16341e4461b85ba0b6443f437d8aa6186c1be48838c0e3b7241fcde51dc908761f9821d037d0ae626b869905720b5c6a442b991d223ea12dc3f3033e096c05d42779dee09dc161425b8f160ae4314825a906f003474d482f94b220bc31d863f1a6d20be69f86451a710af615e8a4113ed09de15f8da91b4e176413b47318e620832412c05f06090436252810c838f0fcc50d837f14022b540e347e184e22a1a371c7b5104907c646586e303e11ba60e6891e8dc7119c7bf41f18dd2224457781f1039a1f8436d8f8307d61b8c7838afe8fc307343ad882f12320b1c3f0482f9e0e07345338847106e0b3c1368afc8fc3230c41f888316121f82371c6e31361207e1b9857915050bee30485de83e32bbc374889104e2299c0f881d1103e20c4167826d0dc62bf20f8ca671efe15e42b982fb03a207c440f8a3b105d2bbe138885c9477370404f87e184da0b3c3f082f6941f157422348e58c120ee458046e98dda09c42bc88cb14ce03b44da82d1058e3c1c30c86ff0cd2341a138c2711121164e2c98aee84e309c444d4681877e284c74d813507ee15dc53a8f2b0d4a067c507865b074e080c51d465d8cba0bba28ac0e31ba908ae3408f4b04550c1636a8f2f138d09c618282710a2a0fdc6cf45158a2a22d225ec4bd091d09c65bd83050aee0fdc0cf86e914ce09c2374c8e50b862df40eb88450dd220da5bec82f0dd2207a472c3bd0aee0fdc352819f1e56132474d8a75141e319c472815896f70c142bb83f7107a29d44fc8f7e91470b3c4514305860a145455088b495931a144b788188f471eac3d18d6d0af92b063438910955f1a1c2ce43058a2a22cc18288b4899313247bf4305877a0fa40cf8f7f11a2210c4b180af13f2154c79081b509920b5c53a88cb0a42282c34c8625060a2aa46a243059e720c12505c3e906ce282c7d54aa98d0e2292264c5531e4213240da4a6b88be123a4f5c55b0af9228e2ae86210c16350a3c7c6231abd1456448889b0a2a29ec1638a6a8c1b14e4554451587f62abc535860d14f63c1c7a28d8b0eea029c28a8a2b1582070405e88c10f1e2342306c3fb155e29ec7838f45013e1832166c2cd1109183646788870c1a2302138c2711d351ed634387dd0f6a1e32411c8c90fba228a3b3c98d095d1d8e0ed882285030ec41ef828086970f7c6e743438a9627aa17ac23517ad0bce3b388050f850a3e09b834a850309b4304869f051e0bcc1408342851f1a7c3b182f515920a3a5a0cb4116b632c411a8c7e96cf0e2c0704b41968208a41208b6a9683336c1138b94966b00f42154879971234dc11a8cd482cb21e40b28c0b02de2cc2087c009021d2b86570852e8f53064c189818e8bf70f8c3d442eb861217ea079c2eb01e638720a7c575029d183e251812486870b3c1a143db87b63caa1e4c60f07912cce7608350836f0f3c2aa8f4d036d1fee22f87fa965f31d40d4421b87de086a58ac6a109462e746e94b1187b23782587c2e306aa3762586c62105aa342a584c09f1e89065e381819681e303c408080148e5315546c58efb1e6e1ca442d454d894a15324d6c56d13fd23a634388e88c1b18344d68f00960709b41668afd8ad62bf24d6c9ad10091fee2b08f9e88e70ebc23987fb12c12c0631085de8f53188422f87a895fb189406082b28f5303043d449a5871a09d43b947cf886e0ab42ec8e8b05850c7e3e7839b063d02960ce83cb014916a629f89a485fb16a417e4af58c120bdc7368af4824b1f740928afc88130ef42044aff8dc6247a507c57707ee283c795427193d209c445588629337090c439424b849636f24abc95713350a361468d8e95fb1a1c7584af78efa22922fec2970bf92bd616c8290903320644c34aed8d0e136a3dbc7b705ed15362a68fbf0ce10d6e1ad88a4875b0eb41d5887a95c70f0c3788afa956f083c13246e98c460b3c3744a5383a2217238fc3dd19691b167c986a3078206741f288e5156e36322cec55d0b3a1b121f0c3e10d4237e2182c3050e3d18062328601074d28de36e8e0490571b6c529478f87c228da374c6e9105511ce29f84728e5b1cb473f464b8dca192a23fc6a508fd1cae372878e82f705ec39549a58dd62b8a193c139064d23961f288e4889f113c4d242818d3e0a02149c3ad0525136e27884da91bb1bac46e469b87e61a6a12cc44304b104ae11f812a82330f3c08c410b833a042a574c3d507b22252441ca6711052b9604e801495c7181c6d04ae184e209cc232414f829e0702223c59d147906de0ff803b006e06da19bc447066d2b6644a80c110c12b5e42e8acf81822242565c6e311a12a0616988948407080c54045ed821217aa218c4310bd90c7e2da831e84cf0ddc133433f8d4a0cfa562c5ad15ed29262b98a488beb163c2fa49a3894a268c4bec033005e13321a6ce8b10aa0d3212fc26712fa097a0f7c1ef04c52ace1d38ab3040613ba553caa719ed10be019842e9587162c79d4abb8a522aca55bc1a11bd11f3e3e7829e9567149c61c83a68ddb1bb445a4aaf8dda1ba44d44a9b8cee2a6a2a8c05f1d110f262a883c88923156c22f8490955314cc48d4aa7984212e46724aa5939239ca4bec5b30bd50296352826f01491b5e1e58d628bfb3dbc40543598bfa0264232415382a60d644c340bf817e1b5a0a9c35912f9052e0a9814b002925f6474835f12f9) (ReplayFast.packedGroup 6 0x74c0fcc0b110b907461e98cc0826f0dbc55b40f3826e03ca0e3c1a303f1040608b81a11cd102c67bf80b102023a6c40e882482030404058805d0af2071c0e88f2a838f071c05885790daa28620e3c0b10daa02c4080805d0af2071a0fcc54b0a5e118c1a141c78f16271c1fb85771d36284c09a81c713d20b7c17782d0838f271c71886290c4e040c33581c6816307e408080b1119615d409f8e890d0a23442ae8faf017a3eb420c83d10d92204c38a84970c4a124444741f9820202c402e857911963ebc0e8c1d101ea1294552805b0196176c2318091022635920e8c4a507e6386c552805b018a0ae207ac4a50aea04fc74485dd033e1a8c56384610cd6176c71c8aa508fa2ac41c4886c81c30b8c1aa86d281633dfc08080b103663e8c07f838b0712287c26940b194de0fa42bc80e1114a210c29c83230202152c02e81d9116a0fa4187841f11360ecc07a851f03f20df405882b30226123404f8a170352147428a40b1943e0fa428f854b033e1a8c1e1840b074e1adc24680b1142e024c0e841f987d2040420f854b0af2274c265851d0542070a07ac05d10860c8c44d8101061e107c0ec88b507d215e41b3837d01ea0dfc37b40f589ae0c8c34c80f506ee07e44688687197221cc0f1888686ff076445a83e90332067c02e86a30786234435083dd0fba203c1d3826b11360b8c1d9870886fb17fc1848dd486cf107c2a589d30952132a187c5390ab20c3c2be87c91ae21f74468430f89ee22ea16bca8110ed0ace191873d0e8235c440487dd05661f0c46942d188c61a8c0cf8d79142e025c35c8d648573376c56842a1830e0a82158c579093d074628e8342838f274c24f41c58ab229aa097c357025d06be1d581ae820304040e28579093a3a6c09a83f70aee29d42de8a070d4a067c2a981c70a3e02b42978dbf1eb628620e2c8c511a20714138815b020207443fa8faf11963ec40e288d109e2157429982158afa1f246b887dd088e25aa0e2c1d10832232c0e284f1042a096e52d88ce842b017443d88990f9a22720e2c10103a201740e241d183a204040e3827111a2056e448815b119d074608088d103a2232c7d78db31f2603bc02d80ac83a3071c278855d0a66111c44841c79b72071c09a88411455071e1f98a11038603bc20a851d16cd07161f9819f0d463e4c2aa8db5079e1dcc13a86168373017444d41af86aa2c420c6ca7d0ff905661aa83d31299040630688c5108604040ec85bd119622d41ed84a309e215640ac805d1ab20632080c843020223140ec819900ba13c44658fb5103a106445082b910fe225c44683e1101e28f20acc0e903e6233a080c1011189042e30f859c8203210c080805d03b2042c40e88cb0ab215f43e487a51ae20ac43ee81591f6202f430f8496831b22743e1887a82b31f246b887cb11d20aca085c2b9112e22dc2ae88bc8203210c08083c31d92210c080881d07be232a080c1d9116903d62bc82a081c30db415040c789e222f202ec0e10a6604047bf805d018e258c41481d110b1031e0808f7f03920176070805d12c638a202ec10101c215ec29985370a6238a41e38d63018e231c1be82f10fc203d41bf8a1100ba282c0e38a5d06ca0f244fd824310e1040607085311b1638a2070c15901c23dfc063c83d12c60bc43f089b50af2042c1be81c706fe155c2bb8011018e3eac4658a110236040427a818d1172228430788ae831b23cc4738aed11d504060ed88290dc620c2078c10100fa0652070c1b905e22bbc0ac81b90af203841fa80f1078e0b1c37f885d1f5a096c79540f185a23a6c1fa8fad104903862bc80e11e0e1272070c15905a20fcc7d681af1b0a0b947d8896f06d22a4409e851d018a385c39d80f1042a0ad4070818d1d8e1a6c018831c835f056415c82d107e63eb446585790dfa1a640e289f1035e186c68842b9908e076445c41c582b20b441f98fad0af2071415c8bb7093d0ae6465867309b907160ac82d107e63eb446585790dfa1f1c49e8408835f2b240ec8ac082b30bc41b387e10dd20ef40ac85771e563a6c0e280c514ca13240858a09035e1df43bd42b191161b3446941598df61ba41b383bd0992232c17887e106ca0c344b1857905ae056437b82b115160ae45c78f7f02e6059c4fc8c3118be017418788ef10e505664b183bd09920b5c17887e106ca0c343518f931f6e36cc07a8a1112ae05643bd805d079227ec4cd46fb86ce2992374c367150d19ce465867311960bdc3fe88071ae21eac37484f110451ba62ac857c8ce7156415988150f5619cc44244dd914e231c57688d286cf2a841b34409914a23447468aae87bf229457688d086cf06e442e42b390fa00fc44541f18252128c2af857d0f921ec426e41b983a622d40dc8a870eb607c40e988b483e307c40dc881f150d0ac61f383670df610220f8c1d303a207c415982b103e22d5c159c2f111fe1bc41b98d1d0fc109b609487b483e307c40e981d104da0ac616388f084db2d5c0f8ca850af20dcc3f782c7039a246c46c889103e20b1c47086e90ff2204440987130ed209b41ef81cd0abe0b3c31082b303760ac43c682010d0a1a1c3f889108dd30b1c37441f185e223640f848e183a223840e682c712191fbe3f78393054123a66b988e90f86229a474c2f7122500e601c8e368df72b6c37d48c385b60b6443543c98b16)) (q (ReplayFast.packedGroup 6 0xa32058c53b0d65017607e81190162270402e81258dea103a058c3c11ad202c208cc9a901fa22e400989fd134d03f609280fd0162270207ec0fd0db6049479b8db3052e0f04351819d1f26140c42d8309074e0fac17880cd15b23cdc6d9829707821a8c0ce8f930a06216c18483a707d60a6432b88d71f66023410c818b02f62552083cdb31df6216c79b85b50aaa06742b78fb31ede19fc08c865510a2249207ec12501fa041a058c8b10161041e32b80cd0ac204bc49d897b1366041c4dd412f9162127207ec0cd01fa2b6424e86f511ae0b5c5f840fd9af603f2092c9a91df603342b0849d11ea24bc4b689a11332041e56c80cf0336188c251853b08be125451081e481fb1bc439440b1802626f202ec9bf0027017453d801280bb004c0ec805d1085004e00988b3078602c407e86ab020e15e409281331169049609283c3016222d42f383bf04e2299c46580fd0d56041c2bc86f70a06031c46841258572004a07ec0131166004c1e180b101fa04bc45a8755066a181446c8124825f073457740fd80260f0c05882f101fa22d43aa83350c0a04961e180b104de041c2bc86f715d60ae410e80bd03720f0c452871f118103f600988b5057206e446783c3016222443fc880f0e7e03f42f385391b26184409283c30162299c06388ca824b179c1df83b305e204f47d8836d0436196c1cd87611cb60a8c027809f165d03f61e180b114ce232c44881c51181031e4488873025e2292009c8430026049406386ab0782041c2bc86bc818f3dfc0578147018e004c1e180fd10fe096c17b88cb0ffa3ed46b8803f1141051e06389b4824b031c00988b5105a2a1c15888cb09f206e444885370786283a085c3570e0903f608388b8818f210c1e180b11bbe031c0098a671196156429b8f470afa1f246b883c30162299c465810705a216e446840c7802624541e180b11bbe03f452b88af14ce232c08388b910a6066c13680c7114103f61e180b11bbe299c46585590a6e041c45c88af111a13c422340c7878602c453388cb1bbe22bc25184f1015e22b41e585590a6e1a7c063857d112e1f243e580fd1e8a1e0c6b9831b013e198423784690d5901761e185791b0602c2009c1b91086233c45a81f10562232c009805d09f20f0c4528687024a142c085405d83ae20b2009c2b111960fa40eb83cf1f6e3e4c6d983c3153229cc02e81b700262c1c1868f7f015207240a38d8d0d8a3c7c06c82b506a2090c34284db10e1004e1e181d714e601741588a99079e36cc0098e531efe02b47d580bd1122189451e88150aba0f0c3d141f183ae2a1a009c3e5079e3e4c6d986a31b1a1b142fe801283af0f0c0588db31f2603bc0eb8657058e3edc0ce81071f1607c41f3826f0e6a0f320f8c3c30162299c4658f470a6a157410a41c987820ba20dcc8d1020f09fc1e1805d0d4a07c41fb81c904e21c640dc8f2b1402041c53741f1837207c213fc1c903720f0c13f8a7301621d8c0e481b9112d09fe41d81d9112d031e2ac83c3018d096e29b83c3104e21fc27c87b713d508461c68e2483af0f0c05780b0839307240eb81b9140e07c653f88b483b70dbc1478659028208420ebc1b903ae076c45a41d787c2075c53981b904fd075e1f083c314ce07241e581b3127a096c46241c994de06e60f883eb0d4a06e453381c90aee075c2a788d90e322ab441b8a00839306e40f881d70af223646c181c883af075c44d41b983ae0f0c0dc41d788123a6c0eb8a671049075e20483e11efe075c1fc8842881307c45718a5308122a1c2ad83c30162299c4658b5111822a5c6ef8f470afa1f2c6b98b13119d10261f080af152d0fe67958553145a3a6a1f0c3c3016220b20f8c5c307c215dc0f88f7f07d6075c512884287c3294c0f8c82d03e209c4178868107c107c641683e1152e21741e18a670cae24f405789af119623147c581f111490f861e180b110420f0c0588b7c87bf030441c43c387862b2a1edcaa911a10f26060889287871bb42e18a88836339bc0fb81b087631a8434f89c086b30d6429742eb87f20baa170c2e1135506fe21c85ef00b606fa1c3ca2b03810dfe288848e84ff23540ec88f0838b18940e28a3c835335cc39f83bb04fe06a4301809f01d50716409871503890df609f818e86871b3c277412f8c420b8c09741c7838e0d0a1b3c6dd11c908ae110822a861f1b9458642fd8dd611ca092c56302490bbe29e87f285c3135c40c42df8aea27320e8c3ab03a10af615e8f8085630f0426440df81be19720fcc4810f79004e0d08012804f009c17e40b183f2073405841d3894e19ea058c1d30162195c42142899b4e07fa058c887118a02c40dc805d03a60a240fc855f056215e424e83c10aa636e46e08d63013e02a40778af5002a2a546d788728563232c063889a8163233c02e81d3051202c47c98db310ba226c07782b105be0ddc47f83770762157c0cd88d111220f8c45186d111820b8417180ad114a05041f287de85bf0ac402e81d3051202c442e889b033615e416f8f8b10e62344448838711490b7e6d986f113c23cda158c1d305120174158889b036e15e416f8f49093a3e4c0778db3086602b216fc3c31f1a21cc0f182d9190d0b467c588a48573073442e428981622a5a141c28313ca0a247274283994e0a0c67942b39a3e30b425c8d4085433ecc40541d3916a) (q (ReplayFast.packedGroup 6 0x61c1a983cf036e031c36d84991b4e1fd43b98093036602d41e881bc838b374440b8717129906f645a83ad11a206f416d8886837b1004792878883670dbc22a833b05962a34437887710ca17ec42441af80ba232c0c981b3064e126a0bdc05d119604240bd81ae807303fc50e8fa3122e00e4054cdb9031e3c5c0548a948373154c0568015042206d20d9cdb31f6e3e4c0778361012a1554351819d064a064a0d8c4851ef906be2e985ec82f7020421840b5938602d40498ab282f315cc1a1413d81de04e40c7413582321e5c057805d119604ce219849a8217004c4c7405d80ba02967cb81188133117c17e405d80ba226a044c5711471017602e80890db60c440448119014a026436d80df021604a637288d082173cdc3018db3013e3bec296898705c224b44d5899f0252159435084a30216265427984df0f661e7c209840f132d042e77d899f1e6e180c6d9809f093202c44cb40998232022436d80a500ba026406fc0df0dd61b744d540df93821b944d440a581121b6c1b1811881330fb42a4819d079e3bec42d8f370b6a19fc4c6826f081e2692044c11900ba02242db83c10cae3e3457c88b101c60294099810b026a026406f892912560bbc49840df8112195c02e83c102323e3409985b7116202940858af901c604d404c867d0a920f8c09e81b101be23140f184d70d3219941ed8cb681330ed44a5809912a104f602e8da306a61c144524135932626e44a28954821724dc4a9899102162702099cf8b0111037e4b289011e4a1ff2052c6570dea22040bc833505d9022608c8089014a04cc35586f9116a14b406f4133814a022408c88b5119e017452f80df90ba229458788d0814b022408c805d09ae031c2b780a501fe377c0d98fa3075204f445a88a5110e0d541e982db0c121c4406f853f09a2121446040df8cc2389c40287e30c9a187455e8e06814b04642b780c70112152402e88cf116a02944628665114a21741e98a5701e5029646283d70aca066c34f86a5033a128c332853d12021ff43c1845d0a5e037c05280f3914a221c1aa88dc8113046402e8d3101e604cc04488b5026a24e44988901028f1ff409bcd710fb104d646288d107ae159448087fd1ae23a34365413387da34c42a48efb01fe06cc7d186f9071a160c28e84cd1ce216ec33d8da915cd022645a80f3023204cc0448db3119d022645a80f311a2233c0798119036e022409a413380ba135c6b3813311a204d61d5887306ba1caa044c05d09ae1fac1b78135015a01dc5488df7011204da09ac05d0fd60f3c35183ed0a92135c0ce89a50ee61ca44c68095095e15fc297413387da2d3470b81da81e70464698885d02320d8c08c8133116a0f5c2b2813d00ba135c44382db0c12051c1c5838d026a03fc0798fa3013e05ec439897504aa0a420bdc3ed041e0dbc6c0868f069235840ca80ad0d121cb4164413587ae2a8c46287fd0b4e1d0c1ae813510e5051e30482db0aca066c2b786a500ba0fb42a484d7033a1ddc0d98d63013e231407784a30cca14f43c086b508ba09ac3b3852e827b046406388ce826b0fb4107836f0d1e0d1c1a4811b0d1236640de4133823215bc352805d07da152426b819d079609bc3cb8d67015e377c6b1898d0022084c25780d31ee636b204cc6650a7a0262097c01312cd03f6009893480bb04647cb805d1135026653886b080bb0264099811900ba051c07f8972813303f4099811900ba34c426b8099025e24043fe897914da25aa099c1af02f604f426b805d01fa046404c8d31026a051c07f82cd026504d636d86e7026906be0bd813d09ae017407e8119013216dc37584b105e21aac33e86650df203b4687417b89ae017407e8119013234c42db813d0d560bc434c82e102f6051c07f867d12fe26844c2895b16160e120bdc05d023234c42db84d701fa02641708699027a1aac17884b10cca19f40768d0c82b70e244fa41478a9215c44008a471ac504f602e81190ae21e5c3ba800f00b60e1a09ac6e1137104ce4c581af137101666d98f9301de02b47db857101520e1c0278059015e06dc24c8efb0b6e34c41bc82630bda121c15040999d3604d41fb8f2b0d4a15242b8819d142e27a47d180990a5e3d6c2ca84ae81fb224408c805d01fa04be36d852c81fb03f408c805d1a62135c099869907b6033c09788a505aa06ba097c8d3025e1e3a099ca07119d03f602e81190b6e22d202ec85d026603f402e88d111221b8409e8ddf1606221a09ec05d01fa04cc46886e10d56056c462413390ba046407e83fb00ba04cc6ef836301da1b6c4488acf0a12221a099c0fd0232152402e83b5026612641b186db11221f94460413387ae066c462889111761bac16a84a309e6169c0f9828101c61b5c4434107802625da07ec11900ba03f4429884d0cae22c442c88610ac60e0c36e862e81fb224408c805d116a22c432b856501fa02bc46888c5110e14f41b340fd876a234451b88c080bb233c02e8890818f1bbc083405d80ba046442e8efb018e03f442d8f370d860bc47d9862d061d03f6350856503360f3c3bb809f07aa0eac36d82d5127e203c40b87171c5603f444380af0bf62302063cf93079e1ddc35183fb05e20674063812f10b63cdc08382ea825f1bbc46840c7879e25c4468405d80ba22d408c88cf0dea3e2446b80c68233004c46640fd8eca) (ReplayFast.packedGroup 6 0x2444341819b07c624041718d5705ea1ff420184050efe2aea12dc25b1239021e2a18d77094a021c4f9425b8cfa26dc0748a9f186900fe4d6837306da06240c586dd00e2096c33e803f131603a43328c34807f1b741d98199062226b41d8837306da0f7417182f50a2e238c2018405157609ac3c28817007d0bd62b682f484b7150c12d8055094a0a94266431b8312046417b8ecf062226b42b6837303162be41b6835302be372c4a389071296254c36e82e315e62154744895086231f5423a430f89d6238a186c2f310e50c2661481a717890a9e01984290a860a9a17bc2f705fb098c04e811885ef0bdc0c481191e22114c51342d390d60b4c44642f7831204642b881c307e6196c78842378c322ec45d48bbb177208a411b42f590aa1b7a037c44100dd056e220815a827b110409e400188820002033c06711750bce2f288ba85df110c45d406580ca22ea176c4fb11750bae27988ba85d3112445d428d9bca0a32109c0d7042507961d181e482f7180c0bd41f18ad207c2051c221014507161ec81c485cf14fc44141ab8dde06aa10ec3fb006d012e025821c83af11440eb42e19452046206ec4e701b90b5e2b18b1485a325a44ae42cd8b622cd2087c011021d096e2a1856d13e612946bb85dd099a10ec004825a85970f2442f42c7892e143c24941c789fe22ea09cc4a50aa23a2409c81c68587180429742b988f62b1a15ac2f30ed50ac62f080610ada10fa150c19310590a661af889a82eb06540ba882c82c3063c0b04297852e05fc0b58b44852f316c0b38b8a83e7188c0f942958a8e04620eec0251be60774148c477158d0a3677b8ee5057d0a064dc8665130509fe1ed88ca80d301a445d415182a22aac4e486ae82c30584416427783ba0c5a139c1cb108909c60e781d5106509b62158e4b0851098e03f885c84b718cc2dd8e87098a1184215418d8dba0632070c0e1119509560e7882c849b072c4d440579d36015c795409b81360e9a122c83f04ed07fe0ff82608487254c4a88665128d08ee3a38e98846f08dc4a1894e846f18243038940845f08bc11b8c8b048a32ba11bc23f046e33ea117cce31a3208ec64c422b87da2cca06fc6a301bd086e10d89d6843b172c77a4129825222d210dc4fd007a35da10cc35b116906be25a81ae842b0f1414f831f053506060c08b2717ce089c5ef418183022c7c1148b1c8303090417a40df8d4a037c0384169842a06040b48c5a842b345c0b58c5084271ccc06c82e70cd9084660e81a7176507f62b58a3683e7187c4bc41f181821d141a541e587422b820efce85085218cc43640bf8ade0e541378273017e1db20edce491155076625284ad0229014e1e3877700a63cac1968e9a83af35ac2448ed500be3c344e341cd999a34841578bf483932e2c5b282af164906360c687c2837b11d45e685a083733b4c0a6c58b029905ee334888102f6182c09741a18342068c2c2805b0029028e1ce81fd014627744e5822f139d06de2db81188367242c39c80e4835f110c6dd8790835712942a386a30ada0e7c338854d0a5e17e41c785d11c321764492401380261e520bdc013117d05e6009850082b7004c282413d8026141a099c01303bd042668a8229199103ce7e0882c81df073c42740c7916a02d60e7885c8163075442140ad8bd2126a04ec5491b1600da02cc9891d35014e2a4895e807301744658faf02b63eb201bc05d119604642b685490b06014c01b85bd0df100de01c803700a6046402e88cb0ada15242c181350df201640568549094a3e8c4be847f153901663ea8a488073114c01bc05d1196046402c8039006e014c2b685490b0604d437c809d015b233c54f885d116a226c1eb80f2813b0cbc5244059806e014c08c805d119615b42a48583026a126405886f913ea0e2c4678a9f10ba22d444d805907ae0d4c49080f2806f01744658119027a014c09a80371b7212640dc80390286064c1a98059919e2a7c42e8887116a226c1eb88dc806f126c228849b00a6046402e88cb0ada15242c186db026a067405886f90c3219f406383f5134a016404e81871002358c162809f006e0e2c1d486cf0cbe27142e08411119e11c4460409d826a04642a489a500a60174465856d0b061be41fa86a5027a063c07d8433002a02b405a809d058902b607d8549134a1a9402e88cb033a02b40d5833880b304d4029805d119602c433e8619153e19a445a805907fa346a063c0ed00b102d602e88cb0ada04d40c780fb033a06ac05a40b18896245a01bc0371c1a139419f409d82f2149404e40ad8d2604cc14a8ae480b319f430c8a9f0cd2340a029cf9300b2062c0bd8db3026a03bc05880ad00ee014c115887281630164049c4530935016602e88cb033a04642b685490d4604d46d98fb71c1a14bc25584a1013e031c77d83cf00b2024c2f181090cfe1b0430184870162192c468405980ba232c08c81351f5e04fc3fa80590325024e08c8db30a920f3c09a805d1196024c36084870ada180c0ce86a31f6e383429784a1013e031c77d80b111a2221c3d788c0816322e442988af115a1a8405840938126046477d8f6f1f663e4c0d78db3026a03bc0db80c7036609341bc41b386de18ac24d80ad00b6018416182cb151a21ca049c1191df60174465819d0ada152435181351b663edc706852f095619fc2c18f93035e)))) (q (q (ReplayFast.packedGroup 6 0x16bc2cc8221163a2ca4596802b08361d4c3cd80ad083a12cc592401d836635ac00182530b6616c42d685e9044200745ed8bf917c6011c11381671e6a2f4200ec1b3008602e400182530b6616c42d6858d044208ac64f8cd1003a347c0bf813100d634bc38d87010d9e18c41248006845706cc021800304a616cc2d885e9044208ac64d801d044e133c0b3874b0c62314c76a8d23199a09262e68908845717a42c5843b000616cc2d882210366010c0bf822700be30fc0dd805f1ad617a424f8f1110b9089e00e85a3099d06ce6b5800304a609742d985b10b5a17a42c68b5317022c8c142863b170637b43808a031e6a015c1058b3f0376249a05cc00304ba16c42d680b9036635ac00185b30b6208841138ca3003a133c3a9834f1a4a2ff40bf82ba844f06cc111c647000506ce6b5800304a616c42d685e91a662fe408c83ff0c8234bc6f68a031e6a143407e8c5515f606ec49640b9970e191c5c0401b815a1072001c5b30bd216c42c685af0b5a097400d8f351892000c5b8801d192e35ac1298cbf008e2a4c6728221093e13f40d98f111262059c2c38aa700d633e438e80b91be20a0c2fb42119d6a3412105c0fd111107f645a82d5112102b623380ac83d32ca411e8c0083c70ddc13c8af883a71b6c2c089de83672fb40dd8c48835b0b9c3c382aa83430ed40fe4197966a131c0aac58b02aa003c21d41799e2a341436c40d581aa08f46948ccf17ee012c0b7ce3b003105b60b28b8917020bbc5c8416582ca347c1748d2682cb144c11e8d368137026c297415386f6054c4a48d1682ab16342118464827b209450a8304825f055c43183e90ae227a2088c1190a8a1fda085c3e704de0efc6eb87e915ce06840648d9b05360c2c125410788ee131a07ec3891d7d03ae16c81e30005035611e82e91789032e5cb82ef170903061df861301d60a7404a86950b89017602e88ca80ff025403f40458a86376c21084cd03a6134200dcc9709ae35ac2ea85d3000610ec79a8009003623b40228b6f16422cf40608b3102ca12d406a81790f721cdc09640c18ba617ac02285d3087600244768b6f0b5600ac7458b611e6a2cf45ba89d1139e003c2c685af16ee12cc060807f01962de405c8eb502be06b408840cb89660cc42e6865110ae1fb46e287e70b12199c20e40c196ea2b1458b828b12c901162e9843b001223b47458f3509ae35ac11e8ce9188e2a3c5f58cbd008a05bc1138dab0b1a16bc676816d183e02e45da8e630e9a006205cc4e309d2174c21d8011001e01fc069882d06ea17ca03fc47b08c9011600e8ce9188e32f467785a5044e0cc42e6804d0eb21d746f887c103d6215c34582f119da193c74f401b8ba610ec0208e8b1e6a35ac2ea8045047a01fc35789f301723d946238beb197a006c67740b993e612c426b829f017204bc001801d0516330c0038c4b044e05bc0358e3b009902e61118bb1177a2e8c026816f04d21d7203fc5d5008a174c21d8009001e3a2c79a80031da208f400e84b109ae33a46238cbd0b4a05bc0608227105a05e448b87bb1be2398c0f480b9176901167458f351ad6273c4e8804509d201fc06081c11e6a2cf46b58b2113a2273c2e9843b001e032c75a8543037603f2065c4650b1a36aa060c4a51c7216bc6d5407f8522082a022cb61167a2c843578b7913e6006e19880fd021603041158106800705545a78003190e032c61e816f0541000e0aa8b4f019630f40228c8702de000c608801b01aa01fc174823d191232147b28d6b0b622ea45ec808f027a17c41108196827b05545a78c8700fe0ba464480031822032c61e8c911e4604f4110825303660cc4639413d82aa2d3c643807f05d2322411e8eb3190901fe2288155169e000c60880cb187a321c0b78c890026112c642400382aa2d3c0658c3d190e05bc1088c8905d2112c642801f0b3e04f419b8c8f18e60c4c1248c911e4611140ad82210f72370c39b8323000620b41b6803700fd09261088c89190e05545a780cb187a05bc174844b190a0cdc639813d191e01141248ef914c2135c1408720849308841664211990e05545a780cb187a05bc12b8a5508a208f41088c850b62113401e8477191e288c2168c730962131c2748c911e4619442e6833102f21efc34540cb990e05545a78249190a08f40658451191109260658c8904923cd2134cde702f1092606584571911032e0aa8b4f190e0bdc642831104921d5c60880cb18e6060e0bf8336819705545a78c870bc6032c64182690306370c41681451ded032e0aa8b4f0196321a124c155169e178c1108a8d04923bac64143118b8e382464842f782aa2d3c643844b05d1032e0c3817f105902460488e4d0292032a0aac45302a90bd62b68ac682ab3b4c3ea8c8d190e174c64482ef190a055431b8c8a85e7020401f42cd9dda2a32140cde702b504f6259827d0f32379c09e426b809a0cc426a425b801210b2108c2e9047a32241668c8483371b9c043418982d631740b38b8c82d705fc0b58b4881d3152402e88e31195037646788c1108623141db8886817708441128bc2810f3a6c05d878b1e5603741ac403f88a60bdc08c85f31d9e0c6c17989ad06e6062c0c480870cfa0c4457c889b04b600fc48f8281137203a461a403f83120c444d683b106e6062c043867d15f2391c1b6825b076a1b7401f88fd1236) (q (ReplayFast.packedGroup 6 0x49408c429185620462136c26d0231086e10d8118851f1a4408c41ab83560462145c9ad023102fe05f8118850b238c08c41bd837a0462029c053023102260448118850723dc08c42819162046213cc635023109ae415811884d3146c08c425f92b2046212ec39f0231095e4ff811884a727cc08c424d8b420462125c315023109263468118845713f408c42279b620462111caf90231087e7238118843b3e1c08c421391be0462105c6e70231081e4408118840b1ddc08c41f18ef204620f6c80d023107ae47a811883d334c408c41e5980e04620f1cf1102310766400811883af15b408c41c58ade04620dac6ef023106ce2b88118835b1bd408c41a58de604620d0c4990231066e2c1811882e715fc08c41718a9204620b4c5450231042e0858ce50a262dc2085c2e905de2dba04dc6e5038902162c5842c810705dc0b98b88804b046429385190a420e942958583105605c401289f501061a9406786a30c32066a041c3990d520e8c35386a5057e0b146d38e3e804b04640b4851902e2358c0da80350a420e9429585270b0620ac35186a5014e021401280830b9e35fc085408382321a9435185210a323e62012c1190a3214842c186a30d4a1be408c85190a420e9429585270b0605c46b181b5006a029c042813502d220ac01283a307321a8c14e8ac30c26020c1b8836b03c6026c21f40838d461a9404180b911822124433887510ee06844324083826a1a9406780b903e6020c103419b83e619a4578417b8fae29420bac83510ea04bc43b4171823214841d2852b0a4e14642c1882b0d461a940a241698232148428c82b70b05051642188cf025e2342060c27f0181045671a8118805700ac20640d987ca35bc764409b9cc204540ec80d909de166c04d405980b23caa099c8c3110d00de08c8145006e04cc1a64037828a064c1b4836d006e34c413141679eaa0462099c36f007d04c61f2836d028a0a3c098412f825e2302098c33d032600bc6ff412f87761b744b087fd0f4a117c30f8567091d04b637785470d4a15c40cf819a824f3e5c10e4051818a2832006c0510019027637a809c818305ec30c8006816f02dc05c83bd0182049c3998b6d0426367c7204127863a10bc0ba40c1816e0ef4060873316da101a060c119016e0c740ba84bf08b20a9a05bcdf3016e0c1c22c8174816f37cc05b8f750232150c01280b9077a049c2b684a513fe079422c8175042607b406084c6824f0ef409380b71b4604647ba85431f0a1df406781f3025a04bc22c8d86825b05a46be882c816f04647ba85431f0a1df405c88db06ca2edc06781f3105a02dc0978168816f04640bd80b71eea150c7c2856d13fe186406781f303ea2f2a093cdf3062d036e26180da8137026c16140b9823222c44688af702323e5c4168127024202e4460845f025a07c4448412d82321de404f83e705c206b44674127836e217205cc11911623a32056c1cf116902162a48399072205c46b1407f85ba0b4a03ac07b011100362a1808513460032039c5f3000617aa035c4b70c0e2114126885e803b162c76940038b1617a476985e91d16000c2f4801c80472cac601823d17f500762c5825e800b0f9c7c284071b3a3652001c00500d60074001825304ba16cc2d685af0bd2162c1108c9708763cd40568011004601cc2d6800504a63352039c2210bd216bc2d685b304ba094c001801d00d6001464b8f35015a162c21d80110046350400e82210b3217a42d785ad0b6609740028f35015a325c129800300d6162c21d801100462e2400f8073083a1e7439282bb02ce3162039c2210bd216bc2d685b304ba094c001801d00d6001464b8f35015a162c21d80110046316400e82210bd216bc2d685b304ba001479a80ad192e094c001806b0b1610ec00880231712007c2d88075194e12c400f858b0876004426b858d0b3201cc0f582f10cc6012c00384e909c62b4c1598bc900fe034a025c5cd04d501262e6865104d5008e045858d0b3208f45ac8b6913c62d0c5cd802b055212cc20e87930f3a18c4024870f00960134047812703d62e640038b1b166e0bc4428821f09c63ad4069801b8a860462002c06b003a000c129825d0b5e17a42cc8221017200ac20d874b0ea61cdc3cd801b047a325c79a80ad09ae107425981c716d62d1c09682a9000a012200dc01d0006088405c841b0e9e1d243a58631050a006c08c85810bd201ac11180711ad6094c12e85b10b5e16342c58599192e10ec79a80ad09fa3c4401181311886290c5d2890900fe173475a8c5c826308840dd81311036059c4ec8b651632013403f8eb5171904c60af8375031e04cc0d28e208173006c08c800300d600746b5825304ba16cc2d885af0bd2163c11080b916aa31e400f8f3518823c440dd858702ce32ac40d813106de395465440b99ad608f45ad84b3192e3cd427e8b3b1e2206ec498401b81720074001825d0b6616bc2cc822104462d7c5d08b8f0056106c25987530f36006a05cc01d0b6617a411e8223195a01ac00185e9003a08f4129822319ae010c6b585ad0b1a088420d8285044e1d2c318863b040a351c3808a031e6a075c1058c5f0242212a035c01d1ad609742d685e903d2007403585e9047a35ac1298be500d6011c00e85e9047a35ac00185b304423cd45ee8bd302ce089a035c01d1ad6000c12e85b30b5a) (ReplayFast.packedGroup 6 0x115c0ca818f0142025c5188262814304ec131409786d202940ae8015033e0fdc0f682bd1ca2025c185821502662a34050823681870414048844b0561024604880131d9d030655080cc812304140c780c10db601c424d8091084a05cc2f7801d803a04e2060c0a5041603041b982628183082c052808d04c50246048810505623b3a048c105056217bc0c7404f809e0242047c1ad049a0302012c391004900de0398036810b1c2c499408380ba210a034cad70301019e0eb8e1080b707040e183f30cb500de0d0804d0562012c11584a50036075c05d846108c611e423d803700b6043c2a884350cd607c40d08e8b02ce02bc10286f907120e3436782c900cb03b403e4037856208ac745843b1bba17742c98253040e362401d803702a20dec132829f026601f2025c22b0cde129400d80f9020a2a6c08681d70342268c039804b017601360268065159a08f455c406585d2144c55a404d93ba276417789d4809711842318597086a0052024c01b01f21c8a013c843025e233a00cc019082201cc0b640198936006402580271d1601940398cd9009208b467d40499d1633640b4808b1a6e11dc0248007009a17bc46584d918c101362e6808b09ae075c29784e518c20cc4026875d1cea1f04072885718663d646a64065803201cc693400b93b6075c034826d0016002421d824f0b16109c262821a80972b7455f85b1145d009e00c8b81172216c42e980270d3a10aa013c5b113c6022c64b8deb001210b423b829c8033022c2f180191702278c5c4802717363d6459b806502d211dc0248e8b000e2da402584d703ae077429788f909ca28145a140658b7628cc215800b0012276c1278118804f278c0458027000e13a402485dd1a0a01a421d800904d901260b484770421009e5c489e30bc6022c328802702d211dc7458b690096135c0eb81dd0a5e23e427280491685012e46585ef09b22d0a013c9e30bc6022c6f98b59091612c474588f9004e2cdc4ed81d700d1006608482e900320194033808503ae2b4c0458e8b19aa012c0418069832e3852025c1d709ae0ba45698069011605a423b852f1d6a13940038c590096058c3288c2d1eb23502042c43d19aa17242f789db055a3c5462c8485180234fc5e482af011e030a041c0831859006617485e3003210f443c843d19aa17bc68289db055a31640038485180201340b78bc880330ba4569808b03ae077465382410032006c252852f08ee0554215800b0012093a00cc48b1d1633540d88bc903ae135c569808b02d211dc2978eb509ca001c62c8331009a1d743af8e75069e039400c8c2d180200f40428320821710e421b858b04b5004621c8437002229e2084c5e302c9032e0bf8073023a075c08f89ef019627b408581690211047e039815f00aa113c3e88177186e0bbc615411d85da232a085c1d700e627bc06589ed0216006c25285510a5e05544ce410b80e6032c70a81771671042623b852f09ca05aa061c0c3023a047c39840c38e1a1c0c3af872f041a048406140d182160344084410b8216034467d412b82da18ec694823d1725042e0688d510c82352a084c1091ab618fc68341098c9218f468040d181a2042431b86451a1504260688d550c7633fa068c6390c8e190c67e40c78d46131435d40bb83a6066a03ec10b19ce33c411e8b7280f70b544324033906a38bc0194077951a08e434b8b5c80db006c4d14037818e0942019c0d1124500b630488ce803b075c54a84e70345004e009807b00ee00b404082a500660074216403382ce129424d847704d500c66698d39055e2ffa016c02d002600c401b808100f6075c1bb808d03221b6c54a84e500e2068c24d4031810201dc786807b03ae062c0c280330a2e12b40cd8015006e087c0d28e8b04c200c40668ad703e6301460182ef17f500de04080771e1a01ec17e81490b7a07f40f98cfd19d60bbc67a4033830a02040eb8a76806302340d2827506ca368c1448f90805f0b3c448402d80260204039401380aa00cc0bd803f09ae057c143807d005a00c401780370026042403680bb192606bc64a4109984630943a882ef184d02ee0ec84d700da370c05d8bbf198e069c11489068177178c0d78bc102123c12036c06d0ea2344a036c5f303b2345425a8bc31235004e01f8287005e0644522802d03b201f401b8031006605ec0af8dc309da1d4400982bf025601b405d823f044a240c4828329096a34f211fccd3096a246a05dc0bb10e2069c25a8bc68257076415f806d03b234b41848ccf06522442036c23f00da04aa15fc2bf047e0b0c1778c2b16c63062161cc2f16c6306a15fcc37183a0ca411288688027076416180131826305c1778c148027004c0d382be85872eb45d782ef1755004e63b8c79002631ea15fc2c3058a327415f8ca0858b0bbc25a8cb30652243a161cca519560afe119832912050aee1fd826282f7006c252805512fa0a1a0adc17b02b500ce01980551ea10ade1ef8832834705a40d18d96856716d46e442b1894a0a82155c0dd113501ce2e9807284e709cc42f42a984a608ac0b383790bba0694582411983ae131202cc059023104b60968118824f049c08c409d813a04620e9c1d3023101d603a8118801b003408c4005800a0462074c0e9023101160228118854f0c3c08c42a19e5a046214ec2f502310a6e7c28118824b))) (q (ReplayFast.packedGroup 6 0x73428981c8803b01f4011807b05a5003e002882c800300040d0800f00e63192007cc5f0002068417782e918ae2d2c0148013089d000624d800108a62d2a000c00f18ca018c000400f88a2126a000cb4b009a2d2c2f181a10896012462f8c5718e2177400782950036058401e817f0076064c5d388c108d631a400084d7004210fa000c8cb086600740008221046a3abc622401d8e3a371413e82b318dd003e142804918e217745a5844b18ae007c62f81a1149a293c77b843f188a003c02085c9046a096417c8c6f181e194c06d803f003a14ba01dc03b188a0a4477b8b4b008e317c17481a10896012462b8c71007a138c62f803516962934527815f01d218540598e51012a2f5475a804300360d1406987a918dd00ee5a5803b009b0ba462f403b9696112c62b83370076317a024c45118ca112c62b84531696317c342804903063112024cef7052213ac0cd4047848e313a010cc6518ae167c00f8061188a08d4010403f9c1e3e9c636863718d100f6229882d007705fc5a5402f833a121410281d9078e041c0fc4023844201fa010c5c9008e29443ed806e803b071476340178366005600282fc8017024c00981a11d9d0016005801d011a0694002801703d23b241df888703e6033c0178014802f005c005801d011a069413f8699000a07cc0678021019a01aa010c00b003a02340d280170d3209fc00281f3019e342402e81b3043e0fa450b8185080e2f3c61d83bf034e221c1678838800b002c00e801707ce101c1c68005107e084a002c00b003a0f9c203838d1b46221c56d8017011a069401180fd058200f401d8169004203246d38081000a07fa01ec3e700160074203838d0582005c04681a51c2e0362011c00b003a368c4438adb002e02340d281ad004500ee0d28699011d008e02e8021041e229442188cf031a2342010cf4b10e603ac44d4015819a0122005c00b04ae008c00a82810536089c00d816905550056011803f0076005c01e82670042013400a81a1055a1f3c0348872802b00ec01e8267002e005401f80230042002c12b805d00ed013601d803d04ce005c00a803f004600840058257036e01340d080778d3209fc03b8174809b005c2f7821e807b005c77b400b802e148c290803f007605cc225800b1e2a120c068401586da02340b9803f06da06547c5877d007a064c06b81170982050400a8ec90722068c225849a807f005c77b803f06da3af470480d8807f005c01f81a50d3201341f3828d0f9e09bc0d0808e809b00fc0d280170d3200ec77b8267035a0174067827f009a07cc5cf8d451a6a337c116823d034205d2026c699019e07cc684403f802e00ec046836d007e0684026870700f20f9c06781f304fe357c6a986491a1101e600b808d06da013410e840b071a0efc1228619019e0342026c3eb03ca06f41c6828c807f023400b803f038a0fac0bc403f86ee00ec1b6830d002e1c1c13f8d2d172e08f469e403b88a201ca00bc01700e6114400bc013002d00761bb803e802f007400b803b0cae112c141403b80760dcc00b828b028a226c0d2822702ce037200ec04d003a063c01d828b06da005c1bb83730552353c6e18079026a089c04885f510e608245a0407983ee05f4439404d80760db41bb8373003a0aa41458a9e803b00ec00b828b030e13b41118090802f00ec1bb802503ae05a40d08079031e050c00b804d00fa1394786852f061a11e4095882e802f009403c818f003a050c0b481d7034206c423b801709ca02ea00ec1d70562109400e4079807605a414d81d706da0ddc1b980250516061c03c8e890206370c2fa8e670456041c051887280f300ec0b48285080a075c0d0837706e600941458d4f00f20c3454f8d3b172a08f4695407982d200f40d88477040a040201dc02300f200ec0c9819501ae009414581d7012e07c409a80fb1c1a1394069409789da0246126814480f300ec0ca828b003603fc14d81448077064c0a1819501ae0094145881d03ae057c51f81a10076040c00e403b8cfa045c01e8035007603247458f0d04ca08c4121830d1a7603545ca402386e62b6c03c875b03e6008a024cad717dd008e6cf839306e60ef401980230d0a012413b81a1016d008e1b98d9f07a20e4c55080cd011a06b43be875b019e0ef401980a5012219e425d831901c6078404b81450342004c13b8022812f02340d686db15b20b2c363880f056e22442a082b50352221a048caa1019a1d6c067806a80f32a84066877d0eb6033c34c81f304fe01ae56b8c0880931d6c0f9804900d61df43ad827e80d70dcc3ad80a503ae04c403586db103a03340678ad717e6217446888a5065608ea035c1e7054d0126024875b019e03041098ad7180901263ad80cf06e602942e381f300921d6c13f8ef70fe101260af84d703ae207409880cd15ae300c5fd8bf305de167c0ad8433044208cc10b8be8806704140488bb700d600cc1b98d8701e201e47a9804905620284719809681430dcc1de85bf012f2a8452540338122041401980a504c6082c37c867508961342019c105012201ac05280a1006501ae0b082f3032100ce061813d020a025c26886770542129c2948049038a07ac061809103422edc052815d006601ac1f882e506d229a407880e5045e076c0fd40e595860b4430c409783d6030c048810503422edc05284590842) (q (ReplayFast.packedGroup 6 0xa8c1818202800b003c00181a50d7e084c05e861d058d000e45a8005118a000c44d8007006620b2003c005118a000c44d89630161000e003800911a20fec0948005118a000c000800b114a003441681d50ffe210c46580f70935003600588a506aa0eac00383fb001204a4468800d07e622440fe8e2b026e1e22006c00f000e002c45283fb001204a44688fad01c2070a005c007000607a41f7882d049602c2003c3fb10ba098c001802904a90016002800707f60014131400983d6000a003c0030052005a002c00f0962000c35182950002067c00281b5010d0016003882d000a232c058800307f60f3c468812904be1eb44524005800e20b405880011182001446887af110d001e00088c10a76000c1fd8029025a07a442188a511a23a3409481990e3e117c05e82d71f5e232a001c8cf000e20b400580030036003400488c4801b000400685bd028900264658001118216a43fe853f0d3e001c416800b001a000446087fb0332210a001c00f000223042d487fd0a7e1a7c003882d00160fec0cd80030df200cc000800d118216f44658843118a06643fd4003800e20b400581e90006000446085a910121c5c37588a5110e056444d40038002001c416800b118216a4404871710061dbc3fe87710dd600340f483fb00223cac74d8843114a226c08d83d306aa0b8c0e8897506020ccc0fe8873118a080404480c500ea000c004849a802309ec000849b000223042d488090e2e20143d088030ede1ff46b8853f0dd60ebc3038007105a002c00681e9013211b43ec8847113e22a41e9835505c625d40d3830100560bfa006c171026a00e2005c02f000f02d400588c503aa001c4b18842800f226c00088c1119e16a4375860706be00340ea88d11086202438b8059000e3cac02b888707aa0b6c1498891013e0142006c001001a2302005c1d51086002c46880011182233c006c1470b51002e46786eb00160e041eb885d00a6226c14c80e68017000446086eb0b52202438b80b5000f0164029888705322532002c3cb040a029c08a803504f20164055814f03e6033c02782968003068400083fb000a00340088021003e00744438013045600c4003800b02260b7c00c860904e5007e00f800700273b3c0094021801e004400286a509061214011810703b21c9c0104023801a221c00083fb000a004400e802d01150076007816904ba06d400e848308ee031a00ec01d03563b3a00ec1ab0027325c007806507ea05e2008c00503d60034443800100220b6c039807d0022003444388cf0c120064742814d0d39004600e8011001a00140098ed300aa113c011858b0b22019c51a81b9036a105a00ececf001e0034002800107f6325c0bc83f502160192008c5ef001a0014000888705b6003c35281691c12017c79a84e51e1a292436c89c7072e0044297847700f900460098ade801b00140d0800107f602bc3938262800b2344007800107f605a4002800f0c3e0074008800107f6068401b882d004a02f41248d79019e0fbc10c809b110e070400689e7007900de00880010fb2204c38a88110e26159c30f81e901ea09fc4658041004a046c05e81e2803b0074010c2bb0001007600e88610022007c47d81cf00010076008803712c6000400e8020806f20b400fc05d01fe00ea008c01f00220004017c2bb024e20b2010c1cf01de212c1af809a803f004405a8000803b02bc1384011803a00041fd80111f6a086446881d50002210c057809b110d0076007801100020fec0b481a103361be44168fad0832004c014813f003e0e241be805b00e6384c08b81df06ea007200fc13f004100460008011003e072c42e401f8002004404180168023232c00081a1005e2ba40f9801f0dca158c36588130e2a003c465856300020fec06f819f02d2123c22e80110a5d007e06788cb119222541758c97087a0ab4767810b003d00be0d083f3037d00963ec861f10261c5416340058df2066a000c001116a00fc0078005105a23440b481a103363a3401286db0086232c7da885d1d32204c38a82c7008a071c462806d006e00bc07940458086232c7da885d0376003c02188cb1f6a217456780bd04ae233c002882d1f8207c41e080af0f8a2b5424388870296182462c4043801e23442b3816903361b6c74681a1000a20b4176804310ba048c74c881110261c4c38a84bc8087068426b83e5037d000600088b511a200fe0d28111002b0a0400280f28003000445a828f002a1b744674015914a003c1ee8213017a0fa410f8005033e05a401280150fa611744c04015801e00941ee80bd02d2260422e84e50a5d001e03680368003001c000803f002901061bf84e0807f00140578262802b02bc0794007801e05a436d819a80030054079885d0002049445a40018342221c0ce86c300e222d40f88001007e233c74688c50772001a01fc00f0571000613f8000807b057c0a940098012011201dc013015100c602582b08007000c0f74029813a03a2011c05514c5005e05a882c801f05cc0d98029002e003c7e083c11bea008a014c1d71195008e00b81d7036607141ed80008043002c0c94017802e0084056882c804306cc42e40078a7a0bea000c001010a003a000c00502ae1a64626800f004206840118c630c92191431f8001000e31ac0d68d7e8047116c0c44021801e032c62e401f8062) (ReplayFast.packedGroup 2 0x88c1000a1b0c00180070db606b40a288cf036e02e4303853f10ba226c1da8e8d0bbd001e00780010006001412b8269004d00164688003002a003c00287a70f3e000c02b821f0426067c0d286bf049a175c14085c307d61a9400088c1119e0b9c04f81f5077e0cd405f8f8f1d56196c63383a70682))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22571 : (runProg 6 (evenMask 217) (s22571,get4 s22571 0) p22571).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z618 := (m.sepC 12 (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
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
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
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
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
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
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [60] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6290 := (m.poolC false [10, 63] [12] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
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
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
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
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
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
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [12] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 54, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h60 h72 h80 h88 h99 h103 h104 h108 h120 h124
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u35 := (R u99 Z1765 99)
  have u40 := (R u104 Z2030 104)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4037 u8 8) u60 60) u72 72) u124 124)
  have u81 := (R (R (R (R Z4038 u8 8) u60 60) u72 72) u124 124)
  have u33 := (R (R (R (R Z4039 u8 8) u60 60) u72 72) u124 124)
  have u97 := (R (R (R (R Z4040 u8 8) u60 60) u72 72) u124 124)
  have u39 := (R (R (R (R (R Z4880 u8 8) u60 60) u72 72) u103 103) u124 124)
  have u56 := (R (R (R (R (R Z4898 u8 8) u60 60) u72 72) u120 120) u124 124)
  have good : Claims4 f s22571 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3875,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z936,Z6062,Z936,Z936⟩,⟨Z1628,(R Z7153 u108 108),Z1628,Z1628⟩,(R u113 Z2726 113)⟩,⟨⟨Z187,(R (R Z4803 u8 8) u72 72),Z187,Z187⟩,⟨Z1101,Z6440,Z1101,Z1101⟩,⟨(R u104 Z1961 104),Z7499,(R u104 Z1961 104),(R u104 Z1961 104)⟩,Z2997⟩,⟨⟨Z499,Z5074,Z499,Z499⟩,⟨Z1330,Z6690,Z1330,Z1330⟩,⟨(R Z2265 u60 60),(R Z7678 u88 88),(R Z2265 u60 60),(R Z2265 u60 60)⟩,Z3317⟩,⟨⟨(R u16 Z584 16),(R (R Z5635 u60 60) u124 124),(R u16 Z584 16),(R u16 Z584 16)⟩,⟨(R u29 Z1473 29),Z6843,(R u29 Z1473 29),(R u29 Z1473 29)⟩,(R u104 Z2475 104),Z3591⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4737 u8 8) u72 72),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z989,Z6155,Z989,Z989⟩,⟨Z1753,(R (R Z7231 u88 88) u108 108),Z1753,Z1753⟩,(R u56 Z2796 56)⟩,⟨⟨Z267,(R (R Z4838 u8 8) u72 72),Z267,Z267⟩,⟨(R Z1145 u88 88),(R Z6482 u88 88),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2083,Z7529,Z2083,Z2083⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z518,Z5194,Z518,Z518⟩,⟨Z1359,(R Z6736 u88 88),Z1359,Z1359⟩,⟨(R u109 Z2320 109),(R Z7750 u108 108),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3355⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z5737,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1496 93),Z6882,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R u49 Z2526 49),Z3675⟩⟩,⟨⟨⟨Z88,(R (R Z4763 u8 8) u72 72),Z88,Z88⟩,⟨Z1005,Z6254,Z1005,Z1005⟩,⟨Z1818,(R Z7313 u108 108),Z1818,Z1818⟩,(R u56 Z2849 56)⟩,⟨⟨(R u39 Z320 39),(R (R (R (R Z4873 u8 8) u60 60) u72 72) u124 124),(R u39 Z320 39),(R u39 Z320 39)⟩,⟨(R Z1196 u88 88),Z6554,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2171,(R Z7572 u88 88),Z2171,Z2171⟩,Z3209⟩,⟨⟨Z546,Z5318,Z546,Z546⟩,⟨Z1396,(R Z6772 u108 108),Z1396,Z1396⟩,⟨(R u45 Z2339 45),(R Z7824 u108 108),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3458⟩,⟨⟨(R Z772 u80 80),(R (R Z5872 u60 60) u124 124),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1529 93),(R Z6985 u108 108),(R u93 Z1529 93),(R u93 Z1529 93)⟩,Z2574,Z3733⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z4783 u8 8) u72 72),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R Z1037 u88 88),Z6382,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u109 Z1905 109),Z7383,(R u109 Z1905 109),(R u109 Z1905 109)⟩,Z2946⟩,⟨⟨Z455,(R (R Z4963 u60 60) u124 124),Z455,Z455⟩,⟨Z1254,Z6660,Z1254,Z1254⟩,⟨(R Z2215 u35 35),(R Z7637 u88 88),(R Z2215 u35 35),(R Z2215 u35 35)⟩,Z3268⟩,⟨⟨(R u16 Z566 16),(R (R Z5478 u60 60) u124 124),(R u16 Z566 16),(R u16 Z566 16)⟩,⟨(R Z1437 u60 60),(R Z6806 u88 88),(R Z1437 u60 60),(R Z1437 u60 60)⟩,(R u45 (R u39 Z2393 39) 45),Z3506⟩,⟨⟨Z883,Z6010,Z883,Z883⟩,⟨(R u29 Z1568 29),(R Z7095 u88 88),(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u113 (R u99 Z2617 99) 113),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3879,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z959 u17 17),Z6082,(R Z959 u17 17),(R Z959 u17 17)⟩,⟨(R Z1655 u80 80),Z7168,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u56 Z2749 56)⟩,⟨⟨Z191,(R (R Z4811 u8 8) u72 72),Z191,Z191⟩,⟨Z1111,Z6448,Z1111,Z1111⟩,⟨Z1967,(R Z7506 u88 88),Z1967,Z1967⟩,(R Z3020 u60 60)⟩,⟨⟨Z503,Z5093,Z503,Z503⟩,⟨Z1343,Z6700,Z1343,Z1343⟩,⟨(R u45 Z2297 45),(R Z7683 u88 88),(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3323⟩,⟨⟨Z599,Z5666,Z599,Z599⟩,⟨(R u93 Z1484 93),(R Z6864 u108 108),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3614⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4744 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z993,Z6184,Z993,Z993⟩,⟨(R Z1760 u97 97),Z7251,(R Z1760 u97 97),(R Z1760 u97 97)⟩,Z2831⟩,⟨⟨Z282,(R (R Z4848 u8 8) u72 72),Z282,Z282⟩,⟨Z1154,(R Z6492 u88 88),Z1154,Z1154⟩,⟨(R u109 Z2116 109),(R Z7548 u108 108),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z531,(R (R Z5244 u60 60) u124 124),Z531,Z531⟩,⟨Z1369,Z6743,Z1369,Z1369⟩,⟨(R u109 Z2324 109),Z7755,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3373⟩,⟨⟨Z696,(R (R Z5750 u60 60) u124 124),Z696,Z696⟩,⟨Z1500,(R Z6947 u88 88),Z1500,Z1500⟩,(R u49 Z2531 49),Z3684⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z4768 u8 8) u72 72),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1009,Z6274,Z1009,Z1009⟩,⟨Z1838,(R (R Z7336 u88 88) u108 108),Z1838,Z1838⟩,(R u56 Z2858 56)⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4888 u8 8) u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1200,Z6566,Z1200,Z1200⟩,⟨Z2182,(R Z7581 u108 108),Z2182,Z2182⟩,Z3234⟩,⟨⟨Z551,Z5357,Z551,Z551⟩,⟨Z1408,Z6777,Z1408,Z1408⟩,⟨(R u109 Z2359 109),(R Z7832 u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,Z3471⟩,⟨⟨(R u16 Z778 16),Z5974,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u93 Z1533 93),(R Z7017 u108 108),(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u49 Z2579 49),Z3758⟩⟩,⟨⟨⟨Z161,(R (R Z4787 u8 8) u72 72),Z161,Z161⟩,⟨(R Z1041 u88 88),(R Z6402 u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1930,Z7391,Z1930,Z1930⟩,(R Z2970 u60 60)⟩,⟨⟨Z478,(R (R Z4999 u60 60) u124 124),Z478,Z478⟩,⟨(R u93 Z1287 93),Z6668,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u99 Z2232 99),(R Z7647 u88 88),(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u56 Z3278 56)⟩,⟨⟨(R u16 Z571 16),Z5521,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1442,Z6813,Z1442,Z1442⟩,(R u45 (R u39 Z2397 39) 45),Z3540⟩,⟨⟨(R Z906 u17 17),Z6018,(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R u93 Z1582 93),Z7103,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2670,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3883,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z970,Z6100,Z970,Z970⟩,⟨Z1712,(R Z7203 u88 88),Z1712,Z1712⟩,Z2780⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z4823 u8 8) u60 60) u72 72) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1118,(R (R Z6466 u88 88) u108 108),Z1118,Z1118⟩,⟨(R (R u39 (R Z1999 u35 35) 39) u40 40),(R Z7510 u88 88),(R (R u39 (R Z1999 u35 35) 39) u40 40),(R (R u39 (R Z1999 u35 35) 39) u40 40)⟩,Z3042⟩,⟨⟨Z507,(R (R Z5135 u60 60) u124 124),Z507,Z507⟩,⟨Z1348,Z6708,Z1348,Z1348⟩,⟨(R u45 Z2306 45),(R Z7687 u88 88),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3331⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5705 u60 60) u124 124),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u93 Z1488 93),Z6869,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u113 Z2511 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4750 u8 8) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z997,Z6210,Z997,Z997⟩,⟨(R u99 Z1799 99),(R Z7277 u108 108),(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R Z2837 u103 103) u120 120)⟩,⟨⟨(R Z294 u72 72),(R (R Z4853 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1170,Z6514,Z1170,Z1170⟩,⟨Z2136,Z7554,Z2136,Z2136⟩,Z3181⟩,⟨⟨Z536,(R (R Z5295 u60 60) u124 124),Z536,Z536⟩,⟨Z1380,(R Z6752 u88 88),Z1380,Z1380⟩,⟨Z2329,Z7761,Z2329,Z2329⟩,Z3385⟩,⟨⟨(R Z719 u80 80),(R (R Z5815 u60 60) u124 124),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u29 Z1505 29),(R Z6959 u88 88),(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u113 Z2551 113),Z3716⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4772 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1023,Z6350,Z1023,Z1023⟩,⟨(R u104 (R u99 Z1850 99) 104),Z7349,(R u104 (R u99 Z1850 99) 104),(R u104 (R u99 Z1850 99) 104)⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z352 u103 103),(R (R (R (R Z4902 u8 8) u60 60) u72 72) u124 124),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1206,(R Z6634 u108 108),Z1206,Z1206⟩,⟨(R Z2186 u108 108),Z7592,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3254⟩,⟨⟨Z557,(R (R Z5400 u60 60) u124 124),Z557,Z557⟩,⟨Z1412,Z6795,Z1412,Z1412⟩,⟨(R u109 Z2363 109),Z7836,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3493⟩,⟨⟨(R u16 Z784 16),(R Z5984 u88 88),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1553,Z7058,Z1553,Z1553⟩,(R u113 Z2603 113),Z3767⟩⟩,⟨⟨⟨Z165,(R (R Z4792 u8 8) u72 72),Z165,Z165⟩,⟨(R u93 Z1076 93),(R Z6422 u108 108),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R Z1947 u40 40),Z7397,(R Z1947 u40 40),(R Z1947 u40 40)⟩,Z2989⟩,⟨⟨Z488,(R (R Z5009 u60 60) u124 124),Z488,Z488⟩,⟨Z1307,Z6676,Z1307,Z1307⟩,⟨Z2243,(R (R Z7667 u88 88) u108 108),Z2243,Z2243⟩,Z3294⟩,⟨⟨Z575,Z5550,Z575,Z575⟩,⟨Z1450,(R (R Z6822 u88 88) u108 108),Z1450,Z1450⟩,(R u109 Z2412 109),Z3572⟩,⟨⟨Z924,Z6026,Z924,Z924⟩,⟨(R u93 Z1592 93),(R Z7117 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R Z2678 u124 124),Z3855⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4733 u8 8) u72 72),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z984 u81 81),Z6146,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨(R Z1735 u33 33),Z7217,(R Z1735 u33 33),(R Z1735 u33 33)⟩,(R Z2784 u120 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4829 u8 8) u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1140,(R Z6474 u88 88),Z1140,Z1140⟩,⟨(R u104 Z2067 104),Z7517,(R u104 Z2067 104),(R u104 Z2067 104)⟩,(R Z3048 u124 124)⟩,⟨⟨Z511,(R (R Z5162 u60 60) u124 124),Z511,Z511⟩,⟨Z1355,(R Z6724 u108 108),Z1355,Z1355⟩,⟨(R u109 Z2316 109),Z7718,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3341⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z5724,(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1492 93),Z6874,(R u93 Z1492 93),(R u93 Z1492 93)⟩,Z2522,Z3637⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4754 u8 8) u72 72),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1001,Z6220,Z1001,Z1001⟩,⟨(R (R u99 (R Z1813 u97 97) 99) u103 103),Z7285,(R (R u99 (R Z1813 u97 97) 99) u103 103),(R (R u99 (R Z1813 u97 97) 99) u103 103)⟩,(R u56 Z2842 56)⟩,⟨⟨Z298,(R (R Z4858 u8 8) u72 72),Z298,Z298⟩,⟨Z1190,Z6546,Z1190,Z1190⟩,⟨Z2156,Z7566,Z2156,Z2156⟩,Z3199⟩,⟨⟨Z542,(R (R Z5311 u60 60) u124 124),Z542,Z542⟩,⟨Z1388,Z6762,Z1388,Z1388⟩,⟨(R u45 Z2333 45),(R Z7819 u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3427⟩,⟨⟨Z724,(R (R Z5851 u60 60) u124 124),Z724,Z724⟩,⟨(R u29 Z1509 29),(R Z6976 u88 88),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2555 113),Z3725⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4777 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1030,Z6362,Z1030,Z1030⟩,⟨(R u104 Z1857 104),(R Z7378 u108 108),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u113 Z2933 113)⟩,⟨⟨(R u65 Z440 65),Z4938,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u56 Z1214 56),(R Z6652 u108 108),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨Z2199,Z7618,Z2199,Z2199⟩,Z3263⟩,⟨⟨Z562,Z5437,Z562,Z562⟩,⟨Z1416,Z6801,Z1416,Z1416⟩,⟨(R u45 Z2383 45),Z7844,(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3500⟩,⟨⟨(R u16 Z793 16),(R Z6002 u108 108),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u29 Z1557 29),(R Z7083 u88 88),(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 (R u99 Z2613 99) 113),Z3799⟩⟩,⟨⟨⟨Z176,(R (R Z4799 u8 8) u72 72),Z176,Z176⟩,⟨(R Z1091 u81 81),Z6430,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u104 Z1953 104),(R Z7494 u108 108),(R u104 Z1953 104),(R u104 Z1953 104)⟩,(R Z2993 u124 124)⟩,⟨⟨Z495,(R (R Z5044 u60 60) u124 124),Z495,Z495⟩,⟨Z1321,Z6682,Z1321,Z1321⟩,⟨Z2249,(R (R Z7671 u88 88) u108 108),Z2249,Z2249⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨Z579,(R (R Z5585 u60 60) u124 124),Z579,Z579⟩,⟨(R Z1461 u124 124),(R Z6827 u88 88),(R Z1461 u124 124),(R Z1461 u124 124)⟩,Z2435,Z3582⟩,⟨⟨(R Z931 u81 81),Z6046,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1604,Z7132,Z1604,Z1604⟩,(R u113 Z2713 113),Z3866⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3876,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z941,(R Z6074 u108 108),Z941,Z941⟩,⟨Z1639,(R Z7154 u108 108),Z1639,Z1639⟩,Z2734⟩,⟨⟨(R Z188 u72 72),(R (R Z4804 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1107,Z6442,Z1107,Z1107⟩,⟨(R u104 Z1962 104),(R Z7501 u88 88),(R u104 Z1962 104),(R u104 Z1962 104)⟩,(R Z2998 u124 124)⟩,⟨⟨Z500,Z5076,Z500,Z500⟩,⟨Z1335,Z6692,Z1335,Z1335⟩,⟨(R Z2266 u60 60),(R Z7679 u88 88),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3319⟩,⟨⟨Z585,(R (R Z5651 u60 60) u124 124),Z585,Z585⟩,⟨(R u29 Z1474 29),Z6844,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R (R Z2484 u80 80) u108 108),Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4738 u8 8) u72 72),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z990,Z6156,Z990,Z990⟩,⟨Z1755,Z7238,Z1755,Z1755⟩,(R u56 (R u39 Z2797 39) 56)⟩,⟨⟨(R Z268 u8 8),(R (R Z4842 u8 8) u72 72),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1146,(R Z6484 u88 88),Z1146,Z1146⟩,⟨(R u45 Z2084 45),Z7530,(R u45 Z2084 45),(R u45 Z2084 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z519,Z5197,Z519,Z519⟩,⟨Z1360,Z6738,Z1360,Z1360⟩,⟨(R u109 Z2321 109),(R Z7752 u108 108),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3357⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z5738,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1497 93),(R Z6920 u88 88),(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R u49 Z2528 49),Z3677⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4765 u8 8) u60 60) u72 72) u124 124),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1006,(R Z6266 u108 108),Z1006,Z1006⟩,⟨Z1832,(R Z7325 u108 108),Z1832,Z1832⟩,(R u56 Z2851 56)⟩,⟨⟨(R Z321 u8 8),(R (R Z4874 u8 8) u72 72),(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1197 u88 88),Z6556,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2172,(R Z7573 u88 88),Z2172,Z2172⟩,Z3211⟩,⟨⟨Z547,Z5325,Z547,Z547⟩,⟨Z1400,Z6774,Z1400,Z1400⟩,⟨(R u109 Z2356 109),(R Z7825 u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3460⟩,⟨⟨(R Z773 u80 80),(R Z5907 u88 88),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1530 93),Z6986,(R u93 Z1530 93),(R u93 Z1530 93)⟩,Z2575,Z3738⟩⟩,⟨⟨⟨Z141,(R (R Z4784 u8 8) u72 72),Z141,Z141⟩,⟨(R Z1038 u88 88),Z6386,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u109 Z1906 109),Z7386,(R u109 Z1906 109),(R u109 Z1906 109)⟩,Z2956⟩,⟨⟨Z459,(R (R Z4976 u60 60) u124 124),Z459,Z459⟩,⟨(R u29 Z1255 29),Z6662,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u99 Z2229 99),(R Z7638 u88 88),(R u99 Z2229 99),(R u99 Z2229 99)⟩,(R u56 Z3272 56)⟩,⟨⟨Z567,Z5488,Z567,Z567⟩,⟨(R Z1438 u60 60),Z6807,(R Z1438 u60 60),(R Z1438 u60 60)⟩,(R u45 Z2394 45),Z3527⟩,⟨⟨Z894,Z6012,Z894,Z894⟩,⟨(R u29 Z1569 29),Z7097,(R u29 Z1569 29),(R u29 Z1569 29)⟩,Z2628,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3880,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z960 u17 17),Z6086,(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R (R Z1656 u80 80) u88 88),(R Z7176 u88 88),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,(R u56 Z2750 56)⟩,⟨⟨(R Z192 u72 72),(R (R Z4812 u8 8) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1114,(R Z6450 u88 88),Z1114,Z1114⟩,⟨Z1968,(R Z7507 u88 88),Z1968,Z1968⟩,(R Z3023 u60 60)⟩,⟨⟨Z504,Z5096,Z504,Z504⟩,⟨Z1344,Z6701,Z1344,Z1344⟩,⟨(R u45 Z2298 45),(R Z7684 u88 88),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3324⟩,⟨⟨Z605,(R (R Z5690 u60 60) u124 124),Z605,Z605⟩,⟨(R u93 Z1485 93),(R Z6865 u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u113 Z2506 113),Z3615⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4746 u8 8) u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z994,(R Z6186 u88 88),Z994,Z994⟩,⟨(R Z1761 u97 97),Z7255,(R Z1761 u97 97),(R Z1761 u97 97)⟩,(R (R Z2834 u103 103) u120 120)⟩,⟨⟨Z290,(R (R Z4849 u8 8) u72 72),Z290,Z290⟩,⟨Z1155,Z6494,Z1155,Z1155⟩,⟨(R u109 Z2121 109),(R Z7550 u108 108),(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3158⟩,⟨⟨Z533,(R (R Z5255 u60 60) u124 124),Z533,Z533⟩,⟨Z1370,Z6744,Z1370,Z1370⟩,⟨(R u109 Z2325 109),Z7756,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3375⟩,⟨⟨Z714,(R (R Z5751 u60 60) u124 124),Z714,Z714⟩,⟨(R u29 Z1501 29),Z6949,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2532 49),Z3686⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4769 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1017,Z6278,Z1017,Z1017⟩,⟨(R u104 (R u99 Z1845 99) 104),(R Z7338 u88 88),(R u104 (R u99 Z1845 99) 104),(R u104 (R u99 Z1845 99) 104)⟩,(R u56 (R Z2861 u40 40) 56)⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R (R (R Z4891 u8 8) u60 60) u72 72) u124 124),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1202,Z6568,Z1202,Z1202⟩,⟨(R Z2183 u108 108),Z7582,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3235⟩,⟨⟨Z554,(R (R Z5360 u60 60) u124 124),Z554,Z554⟩,⟨Z1409,Z6778,Z1409,Z1409⟩,⟨(R u109 Z2360 109),Z7833,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3488⟩,⟨⟨(R u16 Z780 16),Z5978,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u93 Z1534 93),Z7027,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u49 Z2588 49),Z3759⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4788 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1042,(R Z6404 u88 88),Z1042,Z1042⟩,⟨Z1943,Z7393,Z1943,Z1943⟩,Z2978⟩,⟨⟨Z481,Z5005,Z481,Z481⟩,⟨(R u93 Z1292 93),Z6670,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u99 Z2233 99),(R Z7648 u88 88),(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u16 Z572 16),(R (R Z5529 u60 60) u124 124),(R u16 Z572 16),(R u16 Z572 16)⟩,⟨Z1444,Z6815,Z1444,Z1444⟩,(R u45 Z2398 45),Z3547⟩,⟨⟨(R Z907 u17 17),Z6020,(R Z907 u17 17),(R Z907 u17 17)⟩,⟨(R u93 Z1583 93),(R Z7108 u88 88),(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R (R Z2675 u120 120) u124 124),Z3850⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,Z6118,Z979,Z979⟩,⟨Z1723,Z7205,Z1723,Z1723⟩,(R Z2781 u120 120)⟩,⟨⟨(R u65 Z226 65),(R (R Z4824 u8 8) u72 72),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1119,(R (R Z6468 u88 88) u108 108),Z1119,Z1119⟩,⟨(R (R u39 (R Z2000 u35 35) 39) u40 40),Z7512,(R (R u39 (R Z2000 u35 35) 39) u40 40),(R (R u39 (R Z2000 u35 35) 39) u40 40)⟩,Z3044⟩,⟨⟨Z508,Z5136,Z508,Z508⟩,⟨Z1349,Z6710,Z1349,Z1349⟩,⟨(R u45 Z2312 45),Z7691,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3333⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5706 u60 60) u124 124),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u93 Z1489 93),Z6870,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u113 Z2512 113),Z3632⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4751 u8 8) u72 72),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z998,Z6212,Z998,Z998⟩,⟨(R u99 Z1800 99),Z7278,(R u99 Z1800 99),(R u99 Z1800 99)⟩,(R (R Z2838 u103 103) u120 120)⟩,⟨⟨(R Z295 u72 72),(R (R Z4854 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1172,Z6532,Z1172,Z1172⟩,⟨Z2150,Z7555,Z2150,Z2150⟩,Z3182⟩,⟨⟨Z537,(R (R Z5300 u60 60) u124 124),Z537,Z537⟩,⟨Z1381,Z6753,Z1381,Z1381⟩,⟨(R u45 Z2330 45),Z7762,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3413⟩,⟨⟨(R Z720 u80 80),Z5816,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u29 Z1506 29),Z6965,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u113 Z2552 113),Z3718⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4773 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1024,Z6352,Z1024,Z1024⟩,⟨(R u104 (R u99 Z1851 99) 104),(R Z7355 u108 108),(R u104 (R u99 Z1851 99) 104),(R u104 (R u99 Z1851 99) 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z406,(R (R Z4903 u8 8) u72 72),Z406,Z406⟩,⟨(R u56 Z1208 56),(R Z6636 u108 108),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z2187,(R Z7612 u108 108),Z2187,Z2187⟩,Z3258⟩,⟨⟨Z558,(R (R Z5415 u60 60) u124 124),Z558,Z558⟩,⟨Z1413,Z6796,Z1413,Z1413⟩,⟨(R u109 Z2364 109),Z7838,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3495⟩,⟨⟨(R u16 Z787 16),Z5986,(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u29 Z1554 29),(R Z7061 u108 108),(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 (R u99 Z2604 99) 113),Z3793⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R (R Z4796 u8 8) u60 60) u72 72) u124 124),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u93 Z1077 93),(R Z6424 u108 108),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z1948 u40 40),(R Z7489 u88 88),(R Z1948 u40 40),(R Z1948 u40 40)⟩,Z2990⟩,⟨⟨Z489,Z5011,Z489,Z489⟩,⟨Z1309,Z6678,Z1309,Z1309⟩,⟨Z2244,(R (R Z7668 u88 88) u108 108),Z2244,Z2244⟩,Z3300⟩,⟨⟨(R u16 Z576 16),(R (R Z5569 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1451,(R Z6823 u88 88),Z1451,Z1451⟩,(R u109 Z2420 109),Z3574⟩,⟨⟨Z925,Z6028,Z925,Z925⟩,⟨(R u93 Z1593 93),Z7124,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R (R Z2679 u120 120) u124 124),Z3856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4734 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z985 u81 81),Z6148,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨(R Z1736 u33 33),(R Z7220 u108 108),(R Z1736 u33 33),(R Z1736 u33 33)⟩,(R Z2786 u120 120)⟩,⟨⟨(R u65 Z239 65),(R (R (R (R Z4835 u8 8) u60 60) u72 72) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1142 u88 88),(R Z6476 u88 88),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R Z7524 u108 108),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2079 u72 72) u103 103) 104) u120 120)⟩,(R Z3049 u124 124)⟩,⟨⟨Z512,(R (R Z5175 u60 60) u124 124),Z512,Z512⟩,⟨Z1356,Z6726,Z1356,Z1356⟩,⟨(R u109 Z2317 109),Z7724,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3351⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z5732,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1493 93),Z6875,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R u49 Z2523 49),Z3639⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4755 u8 8) u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1002,Z6232,Z1002,Z1002⟩,⟨(R (R u99 (R Z1814 u97 97) 99) u103 103),Z7288,(R (R u99 (R Z1814 u97 97) 99) u103 103),(R (R u99 (R Z1814 u97 97) 99) u103 103)⟩,(R u56 Z2844 56)⟩,⟨⟨(R Z299 u72 72),(R (R (R (R Z4865 u8 8) u60 60) u72 72) u124 124),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨Z1192,Z6548,Z1192,Z1192⟩,⟨Z2157,(R Z7567 u88 88),Z2157,Z2157⟩,Z3205⟩,⟨⟨Z543,Z5312,Z543,Z543⟩,⟨Z1391,Z6765,Z1391,Z1391⟩,⟨(R u45 Z2334 45),(R Z7820 u108 108),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3428⟩,⟨⟨(R u16 Z729 16),Z5852,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u29 Z1510 29),(R Z6977 u88 88),(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u113 Z2556 113),Z3726⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4779 u8 8) u72 72),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨Z1031,(R Z6374 u108 108),Z1031,Z1031⟩,⟨(R u104 Z1863 104),(R Z7379 u108 108),(R u104 Z1863 104),(R u104 Z1863 104)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u65 Z441 65),Z4945,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u56 Z1216 56),Z6654,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R Z2210 u35 35),Z7620,(R Z2210 u35 35),(R Z2210 u35 35)⟩,Z3264⟩,⟨⟨Z563,Z5457,Z563,Z563⟩,⟨Z1419,Z6803,Z1419,Z1419⟩,⟨(R u45 (R u39 Z2384 39) 45),Z7845,(R u45 (R u39 Z2384 39) 45),(R u45 (R u39 Z2384 39) 45)⟩,Z3501⟩,⟨⟨(R u16 Z796 16),(R Z6004 u108 108),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u29 Z1564 29),Z7085,(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u113 Z2614 113),Z3800⟩⟩,⟨⟨⟨Z181,(R (R Z4800 u8 8) u72 72),Z181,Z181⟩,⟨Z1095,Z6432,Z1095,Z1095⟩,⟨(R u104 Z1954 104),Z7495,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R Z2994 u124 124)⟩,⟨⟨Z496,(R (R Z5055 u60 60) u124 124),Z496,Z496⟩,⟨Z1322,Z6683,Z1322,Z1322⟩,⟨Z2251,(R Z7673 u88 88),Z2251,Z2251⟩,(R Z3313 u124 124)⟩,⟨⟨Z580,Z5586,Z580,Z580⟩,⟨(R Z1462 u124 124),(R Z6832 u108 108),(R Z1462 u124 124),(R Z1462 u124 124)⟩,(R u16 Z2448 16),Z3585⟩,⟨⟨(R Z932 u81 81),Z6050,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1606,Z7133,Z1606,Z1606⟩,(R u113 Z2714 113),Z3868⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3877,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z957 u17 17),Z6078,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1645,Z7159,Z1645,Z1645⟩,Z2742⟩,⟨⟨(R Z189 u72 72),(R (R Z4806 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1108,Z6444,Z1108,Z1108⟩,⟨(R u104 Z1963 104),(R Z7502 u88 88),(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z2999⟩,⟨⟨Z501,Z5081,Z501,Z501⟩,⟨Z1336,Z6694,Z1336,Z1336⟩,⟨(R Z2267 u60 60),(R Z7680 u88 88),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3320⟩,⟨⟨Z593,Z5656,Z593,Z593⟩,⟨(R u29 Z1477 29),Z6846,(R u29 Z1477 29),(R u29 Z1477 29)⟩,(R u49 Z2490 49),Z3596⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4739 u8 8) u72 72),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z991,Z6162,Z991,Z991⟩,⟨Z1756,(R Z7241 u108 108),Z1756,Z1756⟩,(R u39 Z2807 39)⟩,⟨⟨(R Z270 u8 8),(R (R (R (R Z4846 u8 8) u60 60) u72 72) u124 124),(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1147 u88 88),(R Z6486 u88 88),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z2110 109),(R Z7546 u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z522,Z5213,Z522,Z522⟩,⟨Z1363,(R Z6741 u108 108),Z1363,Z1363⟩,⟨(R u109 Z2322 109),(R Z7753 u108 108),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩,⟨⟨Z671,(R (R Z5740 u60 60) u124 124),Z671,Z671⟩,⟨(R u93 Z1498 93),(R Z6925 u108 108),(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R u49 Z2529 49),Z3680⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4766 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1007,Z6270,Z1007,Z1007⟩,⟨Z1833,Z7331,Z1833,Z1833⟩,(R u56 Z2853 56)⟩,⟨⟨Z340,(R (R (R (R Z4886 u8 8) u60 60) u72 72) u124 124),Z340,Z340⟩,⟨(R Z1198 u88 88),Z6560,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2179,(R Z7575 u88 88),Z2179,Z2179⟩,Z3232⟩,⟨⟨Z548,(R (R Z5337 u60 60) u124 124),Z548,Z548⟩,⟨Z1403,Z6775,Z1403,Z1403⟩,⟨(R u109 Z2357 109),(R Z7828 u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3464⟩,⟨⟨(R Z774 u80 80),Z5954,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1531 93),Z6995,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2576 49),Z3739⟩⟩,⟨⟨⟨Z150,(R (R Z4785 u8 8) u72 72),Z150,Z150⟩,⟨Z1039,Z6388,Z1039,Z1039⟩,⟨(R (R Z1920 u97 97) u103 103),Z7387,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,Z2965⟩,⟨⟨Z472,(R (R Z4988 u60 60) u124 124),Z472,Z472⟩,⟨(R u93 Z1281 93),Z6664,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u99 Z2230 99),(R (R Z7645 u88 88) u108 108),(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u56 Z3273 56)⟩,⟨⟨Z569,(R (R Z5491 u60 60) u124 124),Z569,Z569⟩,⟨(R Z1439 u60 60),(R Z6811 u108 108),(R Z1439 u60 60),(R Z1439 u60 60)⟩,(R u45 Z2395 45),Z3528⟩,⟨⟨Z901,Z6014,Z901,Z901⟩,⟨(R u93 Z1580 93),(R Z7100 u108 108),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u56 Z2647 56),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3881,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z962 u17 17),Z6088,(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R (R Z1657 u80 80) u88 88),(R Z7181 u108 108),(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,Z2754⟩,⟨⟨(R Z193 u72 72),(R (R Z4815 u8 8) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1116,(R Z6454 u88 88),Z1116,Z1116⟩,⟨Z1975,(R Z7508 u88 88),Z1975,Z1975⟩,Z3037⟩,⟨⟨Z505,(R (R Z5099 u60 60) u124 124),Z505,Z505⟩,⟨Z1345,Z6702,Z1345,Z1345⟩,⟨(R u45 Z2299 45),(R Z7685 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨(R Z612 u80 80),(R (R Z5695 u60 60) u124 124),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u93 Z1486 93),(R Z6867 u108 108),(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u113 Z2507 113),Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4748 u8 8) u60 60) u72 72) u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z995,(R Z6188 u88 88),Z995,Z995⟩,⟨(R Z1762 u97 97),(R Z7273 u108 108),(R Z1762 u97 97),(R Z1762 u97 97)⟩,(R Z2835 u120 120)⟩,⟨⟨Z291,(R (R Z4850 u8 8) u72 72),Z291,Z291⟩,⟨Z1158,Z6510,Z1158,Z1158⟩,⟨(R u109 Z2122 109),(R Z7551 u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3179⟩,⟨⟨Z534,(R (R Z5265 u60 60) u124 124),Z534,Z534⟩,⟨Z1374,Z6745,Z1374,Z1374⟩,⟨(R u109 Z2326 109),Z7757,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨Z715,Z5754,Z715,Z715⟩,⟨(R u29 Z1502 29),(R Z6952 u108 108),(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u113 Z2549 113),Z3708⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z4770 u8 8) u72 72),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1018,Z6290,Z1018,Z1018⟩,⟨(R u99 Z1847 99),(R Z7341 u88 88),(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u56 (R Z2864 u40 40) 56)⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R (R (R Z4895 u8 8) u60 60) u72 72) u124 124),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1203,(R Z6630 u108 108),Z1203,Z1203⟩,⟨(R Z2184 u108 108),(R Z7590 u108 108),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3237⟩,⟨⟨Z555,(R (R Z5379 u60 60) u124 124),Z555,Z555⟩,⟨Z1410,Z6793,Z1410,Z1410⟩,⟨(R u109 Z2361 109),Z7834,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3489⟩,⟨⟨(R u16 Z781 16),Z5980,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u93 Z1535 93),Z7029,(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u49 Z2590 49),Z3762⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4789 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u29 Z1044 29),Z6410,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1945 u40 40),Z7394,(R Z1945 u40 40),(R Z1945 u40 40)⟩,Z2979⟩,⟨⟨Z483,Z5006,Z483,Z483⟩,⟨(R u93 Z1293 93),Z6672,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u99 Z2235 99),(R Z7649 u88 88),(R u99 Z2235 99),(R u99 Z2235 99)⟩,(R u56 Z3284 56)⟩,⟨⟨Z573,Z5541,Z573,Z573⟩,⟨Z1445,(R Z6818 u88 88),Z1445,Z1445⟩,(R u109 Z2409 109),Z3563⟩,⟨⟨Z921,Z6022,Z921,Z921⟩,⟨(R u93 Z1590 93),(R (R Z7111 u88 88) u108 108),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R (R Z2676 u120 120) u124 124),Z3852⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3885,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z980,Z6120,Z980,Z980⟩,⟨(R Z1733 u33 33),(R Z7208 u108 108),(R Z1733 u33 33),(R Z1733 u33 33)⟩,(R Z2782 u120 120)⟩,⟨⟨(R u65 Z227 65),(R (R Z4825 u8 8) u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1121,(R Z6470 u88 88),Z1121,Z1121⟩,⟨(R (R u39 Z2001 39) u40 40),(R Z7515 u108 108),(R (R u39 Z2001 39) u40 40),(R (R u39 Z2001 39) u40 40)⟩,(R Z3046 u124 124)⟩,⟨⟨Z509,(R (R Z5145 u60 60) u124 124),Z509,Z509⟩,⟨Z1353,Z6712,Z1353,Z1353⟩,⟨(R u109 Z2313 109),(R Z7712 u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3335⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5714 u60 60) u124 124),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u93 Z1490 93),Z6871,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u113 Z2515 113),Z3633⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4752 u8 8) u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,Z6214,Z999,Z999⟩,⟨(R u99 Z1811 99),Z7280,(R u99 Z1811 99),(R u99 Z1811 99)⟩,(R Z2839 u103 103)⟩,⟨⟨(R Z296 u72 72),(R (R (R (R Z4856 u8 8) u60 60) u72 72) u124 124),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1186,(R Z6542 u108 108),Z1186,Z1186⟩,⟨Z2151,Z7559,Z2151,Z2151⟩,Z3183⟩,⟨⟨Z539,(R (R Z5304 u60 60) u124 124),Z539,Z539⟩,⟨Z1382,(R Z6757 u108 108),Z1382,Z1382⟩,⟨(R u45 Z2331 45),Z7764,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨(R Z721 u80 80),(R (R Z5840 u60 60) u124 124),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u29 Z1507 29),(R Z6972 u88 88),(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u113 Z2553 113),Z3719⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4774 u8 8) u72 72),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨Z1025,(R Z6354 u88 88),Z1025,Z1025⟩,⟨(R u99 Z1854 99),Z7357,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u113 Z2927 113)⟩,⟨⟨(R u1 Z408 1),(R (R Z4918 u60 60) u124 124),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u56 Z1210 56),(R Z6638 u108 108),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R Z2188 u108 108),(R Z7613 u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3260⟩,⟨⟨Z559,(R (R Z5416 u60 60) u124 124),Z559,Z559⟩,⟨Z1414,(R Z6799 u108 108),Z1414,Z1414⟩,⟨(R u109 Z2365 109),Z7839,(R u109 Z2365 109),(R u109 Z2365 109)⟩,Z3496⟩,⟨⟨(R u16 Z789 16),Z5990,(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R u29 Z1555 29),Z7067,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2605 113),Z3794⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4797 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u93 Z1082 93),Z6426,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1950 u40 40),Z7490,(R Z1950 u40 40),(R Z1950 u40 40)⟩,Z2991⟩,⟨⟨Z491,Z5022,Z491,Z491⟩,⟨Z1311,Z6680,Z1311,Z1311⟩,⟨Z2246,(R (R Z7669 u88 88) u108 108),Z2246,Z2246⟩,Z3306⟩,⟨⟨(R u16 Z577 16),(R (R Z5574 u60 60) u124 124),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1453,(R Z6824 u88 88),Z1453,Z1453⟩,(R u109 Z2421 109),Z3575⟩,⟨⟨Z926,Z6030,Z926,Z926⟩,⟨(R u93 Z1594 93),(R Z7130 u108 108),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2680 u120 120) u124 124),Z3857⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z4735 u8 8) u72 72),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z986 u81 81),Z6150,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1737 u33 33),Z7221,(R Z1737 u33 33),(R Z1737 u33 33)⟩,Z2787⟩,⟨⟨Z244,(R (R Z4836 u8 8) u72 72),Z244,Z244⟩,⟨(R Z1143 u88 88),(R Z6478 u88 88),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),Z7525,(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2080 u72 72) u103 103) 104) u120 120)⟩,(R Z3050 u124 124)⟩,⟨⟨Z513,(R (R Z5190 u60 60) u124 124),Z513,Z513⟩,⟨Z1357,Z6734,Z1357,Z1357⟩,⟨(R u109 Z2318 109),Z7725,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z5733,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1494 93),Z6876,(R u93 Z1494 93),(R u93 Z1494 93)⟩,(R u49 Z2524 49),Z3641⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4757 u8 8) u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1003,(R Z6246 u88 88),Z1003,Z1003⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z7308 u88 88),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,(R u56 Z2845 56)⟩,⟨⟨Z300,(R (R Z4869 u8 8) u72 72),Z300,Z300⟩,⟨Z1193,Z6550,Z1193,Z1193⟩,⟨Z2159,(R Z7568 u88 88),Z2159,Z2159⟩,Z3207⟩,⟨⟨Z544,Z5316,Z544,Z544⟩,⟨Z1394,(R Z6767 u88 88),Z1394,Z1394⟩,⟨(R u45 Z2335 45),(R Z7821 u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3451⟩,⟨⟨Z750,(R (R Z5866 u60 60) u124 124),Z750,Z750⟩,⟨(R u93 Z1527 93),(R Z6980 u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2557 113),Z3729⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z4781 u8 8) u60 60) u72 72) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1035,Z6378,Z1035,Z1035⟩,⟨Z1871,(R Z7381 u108 108),Z1871,Z1871⟩,(R u113 Z2939 113)⟩,⟨⟨(R u65 Z447 65),Z4957,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u56 Z1219 56),Z6656,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R Z2211 u35 35),Z7625,(R Z2211 u35 35),(R Z2211 u35 35)⟩,(R u56 Z3266 56)⟩,⟨⟨Z564,Z5464,Z564,Z564⟩,⟨Z1424,Z6804,Z1424,Z1424⟩,⟨(R u45 Z2385 45),Z7846,(R u45 Z2385 45),(R u45 Z2385 45)⟩,Z3503⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z6006,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u29 Z1566 29),(R Z7088 u108 108),(R u29 Z1566 29),(R u29 Z1566 29)⟩,(R u113 (R u99 Z2615 99) 113),Z3823⟩⟩,⟨⟨⟨Z182,(R (R Z4801 u8 8) u72 72),Z182,Z182⟩,⟨Z1096,Z6434,Z1096,Z1096⟩,⟨Z1956,Z7496,Z1956,Z1956⟩,(R Z2995 u124 124)⟩,⟨⟨Z497,(R (R Z5070 u60 60) u124 124),Z497,Z497⟩,⟨Z1327,Z6684,Z1327,Z1327⟩,⟨Z2255,(R Z7674 u88 88),Z2255,Z2255⟩,(R (R Z3315 u120 120) u124 124)⟩,⟨⟨(R u16 Z582 16),(R (R Z5595 u60 60) u124 124),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u29 Z1469 29),Z6833,(R u29 Z1469 29),(R u29 Z1469 29)⟩,(R Z2456 u40 40),Z3586⟩,⟨⟨(R Z933 u81 81),(R Z6054 u88 88),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u16 Z1623 16),Z7136,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2719 113),Z3873⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3878,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z958 u17 17),Z6080,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨(R (R Z1653 u80 80) u88 88),Z7165,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,(R u56 Z2748 56)⟩,⟨⟨(R Z190 u72 72),(R (R (R (R Z4810 u8 8) u60 60) u72 72) u124 124),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1109,Z6446,Z1109,Z1109⟩,⟨(R u104 Z1966 104),(R (R Z7505 u88 88) u108 108),(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3018⟩,⟨⟨Z502,(R (R Z5085 u60 60) u124 124),Z502,Z502⟩,⟨Z1341,Z6698,Z1341,Z1341⟩,⟨(R Z2268 u60 60),(R Z7681 u88 88),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3321⟩,⟨⟨Z594,(R (R Z5660 u60 60) u124 124),Z594,Z594⟩,⟨(R u29 Z1483 29),Z6847,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u49 Z2492 49),Z3613⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4740 u8 8) u72 72),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z992,Z6178,Z992,Z992⟩,⟨(R Z1759 u97 97),Z7242,(R Z1759 u97 97),(R Z1759 u97 97)⟩,Z2828⟩,⟨⟨Z281,(R (R Z4847 u8 8) u72 72),Z281,Z281⟩,⟨Z1148,(R Z6488 u88 88),Z1148,Z1148⟩,⟨(R u109 Z2115 109),(R Z7547 u108 108),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z524,(R (R Z5219 u60 60) u124 124),Z524,Z524⟩,⟨Z1368,Z6742,Z1368,Z1368⟩,⟨(R u109 Z2323 109),Z7754,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3372⟩,⟨⟨(R u16 Z682 16),(R (R Z5744 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R u93 Z1499 93),Z6931,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R u49 Z2530 49),Z3682⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4767 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1008,Z6272,Z1008,Z1008⟩,⟨Z1834,(R Z7333 u88 88),Z1834,Z1834⟩,(R u56 Z2855 56)⟩,⟨⟨Z343,(R (R Z4887 u8 8) u72 72),Z343,Z343⟩,⟨(R Z1199 u88 88),Z6562,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2180,Z7578,Z2180,Z2180⟩,Z3233⟩,⟨⟨Z550,(R (R Z5349 u60 60) u124 124),Z550,Z550⟩,⟨Z1407,Z6776,Z1407,Z1407⟩,⟨(R u109 Z2358 109),(R Z7829 u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3465⟩,⟨⟨Z776,Z5962,Z776,Z776⟩,⟨(R u93 Z1532 93),(R Z7016 u108 108),(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u49 Z2577 49),Z3756⟩⟩,⟨⟨⟨Z156,(R (R Z4786 u8 8) u72 72),Z156,Z156⟩,⟨(R Z1040 u88 88),Z6400,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1924,Z7390,Z1924,Z1924⟩,(R Z2967 u60 60)⟩,⟨⟨Z475,Z4991,Z475,Z475⟩,⟨(R u93 Z1286 93),Z6666,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2231,(R Z7646 u88 88),Z2231,Z2231⟩,Z3274⟩,⟨⟨(R u16 Z570 16),(R (R Z5500 u60 60) u124 124),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1440,Z6812,Z1440,Z1440⟩,(R u45 (R u39 Z2396 39) 45),Z3531⟩,⟨⟨(R Z904 u17 17),Z6016,(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R u93 Z1581 93),Z7101,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2652 u60 60),Z3843⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3882,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z6094,Z967,Z967⟩,⟨(R (R Z1658 u80 80) u88 88),Z7187,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,Z2777⟩,⟨⟨(R u1 Z195 1),(R (R Z4817 u8 8) u72 72),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1117,(R Z6456 u88 88),Z1117,Z1117⟩,⟨(R (R u39 (R Z1998 u35 35) 39) u40 40),(R Z7509 u88 88),(R (R u39 (R Z1998 u35 35) 39) u40 40),(R (R u39 (R Z1998 u35 35) 39) u40 40)⟩,Z3038⟩,⟨⟨Z506,Z5131,Z506,Z506⟩,⟨Z1347,Z6706,Z1347,Z1347⟩,⟨(R u45 Z2303 45),(R Z7686 u88 88),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3328⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R (R Z5699 u60 60) u124 124),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨(R u93 Z1487 93),(R Z6868 u108 108),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u113 Z2508 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4749 u8 8) u72 72),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z996,(R Z6208 u108 108),Z996,Z996⟩,⟨(R Z1763 u97 97),(R Z7276 u108 108),(R Z1763 u97 97),(R Z1763 u97 97)⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨Z293,(R (R Z4852 u8 8) u72 72),Z293,Z293⟩,⟨Z1167,Z6512,Z1167,Z1167⟩,⟨(R Z2133 u97 97),Z7552,(R Z2133 u97 97),(R Z2133 u97 97)⟩,Z3180⟩,⟨⟨Z535,Z5267,Z535,Z535⟩,⟨Z1377,Z6748,Z1377,Z1377⟩,⟨(R u109 Z2328 109),Z7759,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3384⟩,⟨⟨(R Z718 u80 80),Z5800,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u29 Z1504 29),Z6953,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u113 Z2550 113),Z3710⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4771 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1019,Z6292,Z1019,Z1019⟩,⟨(R u99 Z1848 99),(R Z7342 u88 88),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2893⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R (R (R Z4901 u8 8) u60 60) u72 72) u124 124),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨(R u56 Z1205 56),(R Z6632 u108 108),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R Z2185 u108 108),Z7591,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3242⟩,⟨⟨Z556,Z5388,Z556,Z556⟩,⟨Z1411,(R Z6794 u88 88),Z1411,Z1411⟩,⟨(R u109 Z2362 109),Z7835,(R u109 Z2362 109),(R u109 Z2362 109)⟩,Z3491⟩,⟨⟨(R u16 Z783 16),(R Z5982 u88 88),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u93 Z1536 93),Z7032,(R u93 Z1536 93),(R u93 Z1536 93)⟩,(R u113 Z2602 113),Z3763⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4790 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u93 Z1070 93),Z6412,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R Z1946 u40 40),Z7396,(R Z1946 u40 40),(R Z1946 u40 40)⟩,Z2982⟩,⟨⟨Z486,Z5007,Z486,Z486⟩,⟨(R Z1304 u81 81),Z6674,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2238 u108 108),(R Z7650 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3293⟩,⟨⟨Z574,(R (R Z5548 u60 60) u124 124),Z574,Z574⟩,⟨Z1447,(R Z6819 u88 88),Z1447,Z1447⟩,(R u109 Z2411 109),Z3566⟩,⟨⟨Z922,Z6024,Z922,Z922⟩,⟨(R u93 Z1591 93),(R Z7114 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R Z2677 u120 120),Z3854⟩⟩⟩,⟨⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨(R Z983 u81 81),(R Z6142 u108 108),(R Z983 u81 81),(R Z983 u81 81)⟩,⟨(R Z1734 u33 33),Z7209,(R Z1734 u33 33),(R Z1734 u33 33)⟩,(R Z2783 u120 120)⟩,⟨⟨(R u65 Z232 65),(R (R Z4827 u8 8) u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1131,(R Z6472 u88 88),Z1131,Z1131⟩,⟨(R (R u39 (R Z2002 u35 35) 39) u40 40),Z7516,(R (R u39 (R Z2002 u35 35) 39) u40 40),(R (R u39 (R Z2002 u35 35) 39) u40 40)⟩,(R Z3047 u124 124)⟩,⟨⟨Z510,Z5150,Z510,Z510⟩,⟨Z1354,(R Z6719 u88 88),Z1354,Z1354⟩,⟨(R u109 Z2314 109),(R Z7714 u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3339⟩,⟨⟨Z618,(R (R Z5722 u60 60) u124 124),Z618,Z618⟩,⟨(R u93 Z1491 93),Z6872,(R u93 Z1491 93),(R u93 Z1491 93)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3635⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4753 u8 8) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1000,Z6218,Z1000,Z1000⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u103 103),Z7281,(R (R u99 (R Z1812 u97 97) 99) u103 103),(R (R u99 (R Z1812 u97 97) 99) u103 103)⟩,(R u56 Z2841 56)⟩,⟨⟨(R Z297 u72 72),(R (R Z4857 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1187,(R Z6544 u108 108),Z1187,Z1187⟩,⟨Z2152,Z7564,Z2152,Z2152⟩,Z3195⟩,⟨⟨Z541,(R (R Z5310 u60 60) u124 124),Z541,Z541⟩,⟨Z1383,Z6759,Z1383,Z1383⟩,⟨(R u45 Z2332 45),(R Z7818 u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3422⟩,⟨⟨Z722,(R (R Z5850 u60 60) u124 124),Z722,Z722⟩,⟨(R u29 Z1508 29),(R (R Z6975 u88 88) u108 108),(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u113 Z2554 113),Z3722⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4775 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1029,(R Z6356 u88 88),Z1029,Z1029⟩,⟨(R u104 Z1856 104),Z7361,(R u104 Z1856 104),(R u104 Z1856 104)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z434 65),Z4921,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1212,(R Z6640 u108 108),Z1212,Z1212⟩,⟨Z2189,(R Z7617 u108 108),Z2189,Z2189⟩,Z3261⟩,⟨⟨Z561,Z5422,Z561,Z561⟩,⟨Z1415,Z6800,Z1415,Z1415⟩,⟨Z2382,Z7841,Z2382,Z2382⟩,Z3498⟩,⟨⟨(R u16 Z790 16),Z5992,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u29 Z1556 29),Z7082,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2612 113),Z3797⟩⟩,⟨⟨⟨Z175,(R (R Z4798 u8 8) u72 72),Z175,Z175⟩,⟨(R u93 Z1083 93),Z6428,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u104 Z1951 104),Z7491,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z2992⟩,⟨⟨Z492,(R (R Z5039 u60 60) u124 124),Z492,Z492⟩,⟨Z1315,Z6681,Z1315,Z1315⟩,⟨Z2247,(R (R Z7670 u88 88) u108 108),Z2247,Z2247⟩,(R (R Z3311 u120 120) u124 124)⟩,⟨⟨(R u16 Z578 16),(R (R Z5578 u60 60) u124 124),(R u16 Z578 16),(R u16 Z578 16)⟩,⟨Z1456,(R Z6826 u88 88),Z1456,Z1456⟩,(R u109 Z2424 109),Z3581⟩,⟨⟨(R Z930 u81 81),Z6034,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u93 Z1595 93),Z7131,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2708 113),Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4736 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z988 u81 81),Z6154,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1749,(R Z7228 u88 88),Z1749,Z1749⟩,(R u56 (R u39 Z2795 39) 56)⟩,⟨⟨Z247,(R (R Z4837 u8 8) u72 72),Z247,Z247⟩,⟨(R Z1144 u88 88),(R Z6480 u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),Z7526,(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120),(R (R u104 (R (R Z2081 u72 72) u103 103) 104) u120 120)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z515,(R (R Z5191 u60 60) u124 124),Z515,Z515⟩,⟨Z1358,Z6735,Z1358,Z1358⟩,⟨(R u109 Z2319 109),(R Z7749 u108 108),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3353⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5735 u60 60) u124 124),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1495 93),Z6879,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R u49 Z2525 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4759 u8 8) u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1004,(R Z6248 u88 88),Z1004,Z1004⟩,⟨(R (R u99 (R Z1817 u97 97) 99) u103 103),Z7310,(R (R u99 (R Z1817 u97 97) 99) u103 103),(R (R u99 (R Z1817 u97 97) 99) u103 103)⟩,(R u56 Z2847 56)⟩,⟨⟨Z314,(R (R Z4871 u8 8) u72 72),Z314,Z314⟩,⟨(R Z1195 u88 88),Z6552,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2170,(R (R Z7571 u88 88) u108 108),Z2170,Z2170⟩,Z3208⟩,⟨⟨Z545,Z5317,Z545,Z545⟩,⟨Z1395,Z6769,Z1395,Z1395⟩,⟨(R u45 Z2337 45),(R Z7823 u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3452⟩,⟨⟨(R Z771 u80 80),(R (R Z5867 u60 60) u124 124),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1528 93),Z6982,(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2558 113),Z3730⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),(R (R Z4782 u8 8) u72 72),(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R Z1036 u88 88),Z6380,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u45 (R u39 Z1873 39) 45),(R Z7382 u108 108),(R u45 (R u39 Z1873 39) 45),(R u45 (R u39 Z1873 39) 45)⟩,Z2942⟩,⟨⟨(R u65 Z452 65),Z4960,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1222 u8 8),Z6658,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2212,Z7628,Z2212,Z2212⟩,Z3267⟩,⟨⟨Z565,Z5466,Z565,Z565⟩,⟨Z1425,Z6805,Z1425,Z1425⟩,⟨(R u45 Z2386 45),Z7851,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3505⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z6008,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u29 Z1567 29),Z7089,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u113 Z2616 113),Z3826⟩⟩,⟨⟨⟨Z183,(R (R Z4802 u8 8) u72 72),Z183,Z183⟩,⟨Z1098,Z6436,Z1098,Z1098⟩,⟨Z1957,Z7498,Z1957,Z1957⟩,(R Z2996 u124 124)⟩,⟨⟨Z498,Z5073,Z498,Z498⟩,⟨Z1328,Z6688,Z1328,Z1328⟩,⟨Z2257,(R Z7677 u88 88),Z2257,Z2257⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u16 Z583 16),(R (R Z5605 u60 60) u124 124),(R u16 Z583 16),(R u16 Z583 16)⟩,⟨(R u29 Z1470 29),Z6835,(R u29 Z1470 29),(R u29 Z1470 29)⟩,(R u104 Z2469 104),Z3589⟩,⟨⟨(R Z934 u81 81),(R Z6056 u88 88),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u16 Z1626 16),(R Z7152 u108 108),(R u16 Z1626 16),(R u16 Z1626 16)⟩,(R u113 Z2720 113),Z3874⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22571 ok22571)
