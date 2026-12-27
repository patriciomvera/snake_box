import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s38857 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359031) (lf 57349) (lf 57349)) (node (lf 1302559) (lf 7895981168451274506268) (lf 1302559) (lf 1302559)) (node (lf 17114325175) (lf 9371909865326282195008) (lf 17114325175) (lf 17114325175)) (lf 16040927463)) (node (node (lf 909820592747806859) (lf 3277173) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 130304812916909) (lf 8855220868584682405918) (lf 130304812916909) (lf 130304812916909)) (node (lf 59928551710733) (lf 101164465455116) (lf 59928551710733) (lf 59928551710733)) (lf 17114718383)) (node (node (lf 26939175837705) (lf 7822194185559232315408) (lf 26939175837705) (lf 26939175837705)) (node (lf 1080969475564863632) (lf 139650862661696) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 132506252353681) (lf 107762206408726) (lf 132506252353681) (lf 132506252353681)) (lf 69826975260759)) (node (node (lf 17044108140563) (lf 7084324427007554584600) (lf 17044108140563) (lf 17044108140563)) (node (lf 9076653868811560468630) (lf 105564793733166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8523604055) (lf 101166210285606) (lf 8523604055) (lf 8523604055)) (lf 3195139))) (node (node (node (lf 2483200005) (lf 3506497) (lf 2483200005) (lf 2483200005)) (node (lf 1315106070263537668) (lf 7084369465202851627036) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1153027620231151800) (lf 131955623329876) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449976939)) (node (node (lf 112711552835723) (lf 3506559) (lf 112711552835723) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 8855301933377975222302) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960629957) (lf 8707800028486463782924) (lf 130306960629957) (lf 130306960629957)) (lf 111225898279995991730552880)) (node (node (lf 792713258540826760) (lf 9371756716550672252944) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 31339638464533) (lf 7822203208151649861676) (lf 31339638464533) (lf 31339638464533)) (node (lf 1531287650685304852) (lf 101166881374256) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 16577781943)) (node (node (lf 100615985504407) (lf 7822239225953552613400) (lf 100615985504407) (lf 100615985504407)) (node (lf 12416622745) (lf 9371765743541136310324) (lf 12416622745) (lf 12416622745)) (node (lf 193520556818512) (lf 114361021104176) (lf 193520556818512) (lf 193520556818512)) (lf 3244303))) (node (node (node (lf 1543626759) (lf 3424599) (lf 1543626759) (lf 1543626759)) (node (lf 100067236438150) (lf 7896161312436369653788) (lf 100067236438150) (lf 100067236438150)) (node (lf 125358554259588) (lf 78074452492296) (lf 125358554259588) (lf 125358554259588)) (lf 132507057823917)) (node (node (lf 7527046286980976582788) (lf 6420169578360718196752) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 8781505959783715651750) (lf 139648580960286) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730767) (lf 9445525677347623534606) (lf 16040730767) (lf 16040730767)) (lf 141303419314353)) (node (node (lf 46731190509587) (lf 8855391997673941401616) (lf 46731190509587) (lf 46731190509587)) (node (lf 9002857885867424759972) (lf 7822284272944942678060) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116164807) (lf 127556503011396) (lf 135804116164807) (lf 135804116164807)) (lf 140753999134952)) (node (node (lf 7896026205551489900678) (lf 9371909843336049639448) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 104466222563498) (lf 131953475846196) (lf 104466222563498) (lf 104466222563498)) (node (lf 1892581) (lf 108864805060676) (lf 1892581) (lf 1892581)) (lf 3473693))) (node (node (node (lf 1677860873) (lf 3342691) (lf 1677860873) (lf 1677860873)) (node (lf 1417261) (lf 131951999451166) (lf 1417261) (lf 1417261)) (node (lf 7047094281) (lf 108860778528776) (lf 7047094281) (lf 7047094281)) (lf 13503584176538450182190)) (node (node (lf 11745239183) (lf 8855148803294062952464) (lf 11745239183) (lf 11745239183)) (node (lf 11216124826914795126800) (lf 112162266251316) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5436448785) (lf 127553281785876) (lf 5436448785) (lf 5436448785)) (lf 1108019665060905138)) (node (node (lf 99516339658901) (lf 6420178589958019465240) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 139649520484396) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1810635) (lf 140753058660456) (lf 1810635) (lf 1810635)) (lf 1153061708313116862)) (node (node (lf 101165338640532) (lf 94568469331996) (lf 101165338640532) (lf 101165338640532)) (node (lf 4362592311) (lf 9371900852629469298742) (lf 4362592311) (lf 4362592311)) (node (lf 15638241477) (lf 130855843250256) (lf 15638241477) (lf 15638241477)) (lf 3309863)))) (node (node (node (node (lf 1106053) (lf 3211577) (lf 1106053) (lf 1106053)) (node (lf 1288081174635470862) (lf 6715398554930970476572) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 9371810785588483047582) (lf 139650862661696) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 16040911047)) (node (node (lf 42333143932939) (lf 3252619) (lf 42333143932939) (lf 42333143932939)) (node (lf 8707709976289488486564) (lf 7527082316872943042590) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 59928551661581) (lf 134149814779916) (lf 59928551661581) (lf 59928551661581)) (lf 70926084202605)) (node (node (lf 10035389073414974177288) (lf 6715398548333900709904) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 7717953587) (lf 123159530176596) (lf 7717953587) (lf 7717953587)) (node (lf 12470512451469814947858) (lf 130851950936086) (lf 12470512451469814947858) (lf 12470512451469814947858)) (lf 69826975031351)) (node (node (lf 47832447000599) (lf 9371720692151699734552) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 112161863598126) (lf 35737953558553) (lf 35737953558553)) (node (lf 1843423) (lf 9445669805729839185958) (lf 1843423) (lf 1843423)) (lf 3293443))) (node (node (node (lf 10000343173) (lf 3457353) (lf 10000343173) (lf 10000343173)) (node (lf 125906229436549) (lf 100066027552796) (lf 125906229436549) (lf 125906229436549)) (node (lf 1613893) (lf 139652339056726) (lf 1613893) (lf 1613893)) (lf 16040943819)) (node (node (lf 95118293082253) (lf 6346364587667236257808) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524510351) (lf 7896125284738862252062) (lf 97318524510351) (lf 97318524510351)) (node (lf 8117504253868195217548) (lf 140746884644876) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 141303419363561)) (node (node (lf 936845489248239752) (lf 8855256889685120040976) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 93089501971846011145191444) (lf 9371729710346070769708) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1098999269653364932) (lf 1441840) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 140204310192311)) (node (node (lf 118209782161559) (lf 9371765728147973521432) (lf 118209782161559) (lf 118209782161559)) (node (lf 499763) (lf 8855301945472603127860) (lf 499763) (lf 499763)) (node (lf 141302345474257) (lf 129754184122416) (lf 141302345474257) (lf 141302345474257)) (lf 3457297))) (node (node (node (lf 9597689991) (lf 3391835) (lf 9597689991) (lf 9597689991)) (node (lf 1035927981531652230) (lf 117658213859356) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15503909063) (lf 96766150443016) (lf 15503909063) (lf 15503909063)) (lf 1080994218402152620)) (node (node (lf 25840603766799) (lf 7526974222785304559632) (lf 25840603766799) (lf 25840603766799)) (node (lf 8781505959233624260750) (lf 112161729380396) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14966907023) (lf 114358739402766) (lf 14966907023) (lf 14966907023)) (lf 9445818464107210014896)) (node (node (lf 29139004465157) (lf 123154966773776) (lf 29139004465157) (lf 29139004465157)) (node (lf 9002857885867424645268) (lf 9371810775139363586092) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804116066455) (lf 1704016) (lf 135804116066455) (lf 135804116066455)) (lf 140753999036600)) (node (node (lf 31337759301653) (lf 86871887822876) (lf 31337759301653) (lf 31337759301653)) (node (lf 4362575901) (lf 7822284278442500816950) (lf 4362575901) (lf 4362575901)) (node (lf 1990887) (lf 130855037943876) (lf 1990887) (lf 1990887)) (lf 3408159))) (node (node (node (lf 684626317392527492) (lf 3195245) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926672416781) (lf 6641602572536254922782) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 129751499767816) (lf 1663051) (lf 1663051)) (lf 140203907735783)) (node (node (lf 96217938911367) (lf 95667175669776) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783057) (lf 1474612) (lf 106114751783057) (lf 106114751783057)) (node (lf 7584096337) (lf 9002947938064399990804) (lf 7584096337) (lf 7584096337)) (lf 1675403390463148084)) (node (node (lf 117110136316053) (lf 8855148807692109463576) (lf 117110136316053) (lf 117110136316053)) (node (lf 135802102669479) (lf 9371756733043346669614) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060556353738) (lf 140753998184566) (lf 122060556353738) (lf 122060556353738)) (lf 70927023743041)) (node (node (lf 1286173) (lf 112160655638556) (lf 1286173) (lf 1286173)) (node (lf 4228309039) (lf 139650191573046) (lf 4228309039) (lf 4228309039)) (node (lf 15906676901) (lf 134156257230956) (lf 15906676901) (lf 15906676901)) (lf 3375405)))) (node (node (node (node (lf 1204359) (lf 3473723) (lf 1204359) (lf 1204359)) (node (lf 122058542669974) (lf 7895990175650529263644) (lf 122058542669974) (lf 122058542669974)) (node (lf 96718788228421268288241712) (lf 9371900864724097204300) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 15503777959)) (node (node (lf 24740957888517) (lf 3187075) (lf 24740957888517) (lf 24740957888517)) (node (lf 8707709976289488437388) (lf 9371756724247253647390) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12249124497688531337228) (lf 6789149493632830849036) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 62129722695761)) (node (node (lf 79724190736521) (lf 8855220860888101011472) (lf 79724190736521) (lf 79724190736521)) (node (lf 16308936883) (lf 1753174) (lf 16308936883) (lf 16308936883)) (node (lf 16309215443) (lf 114360215797796) (lf 16309215443) (lf 16309215443)) (lf 13798732086115580952630)) (node (node (lf 47832447049751) (lf 95667712540696) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 116559910174766) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114587351) (lf 140748629475366) (lf 17114587351) (lf 17114587351)) (lf 3482023))) (node (node (node (lf 11074117765) (lf 3457357) (lf 11074117765) (lf 11074117765)) (node (lf 125356406513796) (lf 7896071240443822080028) (lf 125356406513796) (lf 125356406513796)) (node (lf 55530505150469) (lf 5239505895649074839560) (lf 55530505150469) (lf 55530505150469)) (lf 62129722466349)) (node (node (lf 112710479093893) (lf 7526956208386795044880) (lf 112710479093893) (lf 112710479093893)) (node (lf 131403519221927) (lf 8855392005370522796062) (lf 131403519221927) (lf 131403519221927)) (node (lf 8707854109071898083468) (lf 140747018862606) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419363505)) (node (node (lf 12013707411) (lf 7822284257551779889168) (lf 12013707411) (lf 12013707411)) (node (lf 99517816152213) (lf 98967589650476) (lf 99517816152213) (lf 99517816152213)) (node (lf 9003002017000365523092) (lf 134152230699056) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 16577896633)) (node (node (lf 100615985488007) (lf 9371810764144247308312) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 112162266251316) (lf 417835) (lf 417835)) (node (lf 1153045214564942032) (lf 140749300564016) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3211543))) (node (node (node (lf 10134610055) (lf 3408225) (lf 10134610055) (lf 10134610055)) (node (lf 7181017131) (lf 139648446742556) (lf 7181017131) (lf 7181017131)) (node (lf 7047012421) (lf 1114120) (lf 7047012421) (lf 7047012421)) (lf 1957999)) (node (node (lf 87420906365067) (lf 86871082516496) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695688749) (lf 1409068) (lf 62125695688749) (lf 62125695688749)) (node (lf 999913480043151502) (lf 135249460641806) (lf 999913480043151502) (lf 999913480043151502)) (lf 9445818463007429755056)) (node (node (lf 83418980840614172431630340) (lf 5829873772398985314328) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 65424767508531) (lf 7896161321232462676012) (lf 65424767508531) (lf 65424767508531)) (node (lf 1108003719927611542) (lf 140751448047696) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 14093889002893308969022)) (node (node (lf 1261038683667218440) (lf 6715326497336932417564) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 12953559221) (lf 9371810780636921724982) (lf 12953559221) (lf 12953559221)) (node (lf 7315726437) (lf 114362497499206) (lf 7315726437) (lf 7315726437)) (lf 3522847))) (node (node (node (lf 83572548509830) (lf 3244399) (lf 83572548509830) (lf 83572548509830)) (node (lf 97318390292645) (lf 7822194193255813709854) (lf 97318390292645) (lf 97318390292645)) (node (lf 1679563) (lf 78074720927756) (lf 1679563) (lf 1679563)) (lf 140203907735727)) (node (node (lf 6420178585566483398790) (lf 112159850332176) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 132504104607917) (lf 131953610063926) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101206733) (lf 108861718052886) (lf 15101206733) (lf 15101206733)) (lf 16443662517)) (node (node (lf 117110136283269) (lf 98966247473176) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 7896026214343152943150) (lf 135801968418967) (lf 135801968418967)) (node (lf 14832804045) (lf 107763145932836) (lf 14832804045) (lf 14832804045)) (lf 17249067233)) (node (node (lf 156134677913612) (lf 131951865233436) (lf 156134677913612) (lf 156134677913612)) (node (lf 8523341871) (lf 112163071557696) (lf 8523341871) (lf 8523341871)) (node (lf 9003074085041038983332) (lf 140753863966836) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3522861)))) (node (node (node (node (lf 2483101701) (lf 3375425) (lf 2483101701) (lf 2483101701)) (node (lf 55528894341157) (lf 7084360458003596869660) (lf 55528894341157) (lf 55528894341157)) (node (lf 11806492703664571351088) (lf 9372026965513663807564) (lf 11806492703664571351088) (lf 11806492703664571351088)) (lf 16175145191)) (node (node (lf 95117487743115) (lf 3383707) (lf 95117487743115) (lf 95117487743115)) (node (lf 61026184060967) (lf 100066161770526) (lf 61026184060967) (lf 61026184060967)) (node (lf 130306155323589) (lf 107761535320076) (lf 130306155323589) (lf 130306155323589)) (lf 62129722499121)) (node (node (lf 97316510998665) (lf 7084360451406527102992) (lf 97316510998665) (lf 97316510998665)) (node (lf 1482805) (lf 139654083887216) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 114360350015526) (lf 1744981) (lf 1744981)) (lf 17114783975)) (node (node (lf 87421443301523) (lf 7896017195049270280216) (lf 87421443301523) (lf 87421443301523)) (node (lf 12953526455) (lf 131953073193006) (lf 12953526455) (lf 12953526455)) (node (lf 17114587295) (lf 107763951239216) (lf 17114587295) (lf 17114587295)) (lf 3178761))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 1324114369164140550) (lf 7896125283639350624284) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 125908377182341) (lf 76974940848136) (lf 125908377182341) (lf 125908377182341)) (lf 132507057873101)) (node (node (lf 7526974222789667537028) (lf 9371630615761105649680) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218744414351) (lf 117658348077086) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988999) (lf 9445480641351349747726) (lf 14966988999) (lf 14966988999)) (lf 141303419347153)) (node (node (lf 14161436819) (lf 7822338300747308433424) (lf 14161436819) (lf 14161436819)) (node (lf 134702591025317) (lf 7896026213243641315372) (lf 134702591025317) (lf 134702591025317)) (node (lf 65426780905495) (lf 1507384) (lf 65426780905495) (lf 65426780905495)) (lf 17248985321)) (node (node (lf 6715326495144419672198) (lf 116558433779736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1548459) (lf 8855401024664405458996) (lf 1548459) (lf 1548459)) (node (lf 876647) (lf 114361557975096) (lf 876647) (lf 876647)) (lf 3424537))) (node (node (node (lf 13355901063) (lf 3514795) (lf 13355901063) (lf 13355901063)) (node (lf 15772000427) (lf 100066161770526) (lf 15772000427) (lf 15772000427)) (node (lf 7047012361) (lf 7674638242969750470664) (lf 7047012361) (lf 7047012361)) (lf 69826438291503)) (node (node (lf 96216999387271) (lf 6715326490739862650896) (lf 96216999387271) (lf 96216999387271)) (node (lf 35737416605713) (lf 123156980039726) (lf 35737416605713) (lf 35737416605713)) (node (lf 1071978770662473870) (lf 96766955749396) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 16443662515)) (node (node (lf 99516339626131) (lf 7084252369413516525592) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 117659287601196) (lf 30239992635415) (lf 30239992635415)) (node (lf 680011) (lf 1998964) (lf 680011) (lf 680011)) (lf 141304358953199)) (node (node (lf 101715094462601) (lf 7895918118056491204636) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685058205) (lf 112162400469046) (lf 12685058205) (lf 12685058205)) (node (lf 7852564517) (lf 134153707094086) (lf 7852564517) (lf 7852564517)) (lf 3260709))) (node (node (node (lf 9597722763) (lf 3375473) (lf 9597722763) (lf 9597722763)) (node (lf 130303739125925) (lf 9371720695450234617886) (lf 130303739125925) (lf 130303739125925)) (node (lf 1663115) (lf 81373255860236) (lf 1663115) (lf 1663115)) (lf 16040943791)) (node (node (lf 44531361898509) (lf 6420241635954756255760) (lf 44531361898509) (lf 44531361898509)) (node (lf 1080969475564880044) (lf 116561118134336) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 15101206673) (lf 140747555733526) (lf 15101206673) (lf 15101206673)) (lf 16443416757)) (node (node (lf 7822230218758660702340) (lf 139648178307096) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 7527136368864564609070) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 129753378816036) (lf 1826911) (lf 1826911)) (lf 17248952513)) (node (node (lf 120956816359564) (lf 6641602571436743295004) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953575583) (lf 116561118134336) (lf 12953575583) (lf 12953575583)) (lf 7449927719) (lf 3178801))))) (node (node (node (node (node (lf 155655) (lf 3424567) (lf 155655) (lf 155655)) (node (lf 1288063580368977934) (lf 8855211860285916020764) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12819226783) (lf 123158187999296) (lf 12819226783) (lf 12819226783)) (lf 16577798375)) (node (node (lf 1155085) (lf 3162487) (lf 1155085) (lf 1155085)) (node (lf 130304812884133) (lf 95668115193886) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 114358605185036) (lf 59928820162629) (lf 59928820162629)) (lf 9372026984762366017710)) (node (node (lf 44531361882121) (lf 8855211853688846254096) (lf 44531361882121) (lf 44531361882121)) (node (lf 1466419) (lf 123158993305676) (lf 1466419) (lf 1466419)) (node (lf 1080987069898653840) (lf 108861718052886) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 69826975260727)) (node (node (lf 30238650343447) (lf 7822194189957278826520) (lf 30238650343447) (lf 30238650343447)) (node (lf 1515577) (lf 9371810776238875213870) (lf 1515577) (lf 1515577)) (node (lf 6376054815) (lf 107763280150566) (lf 6376054815) (lf 6376054815)) (lf 3219847))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 7527091322972686172188) (lf 99517413499013) (lf 99517413499013)) (node (lf 1153027620231151792) (lf 139652204838996) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7449960523)) (node (node (lf 86321394720901) (lf 3539327) (lf 86321394720901) (lf 86321394720901)) (node (lf 91277957943850287122169894) (lf 105563719991326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121509793800333) (lf 9445669791436188024844) (lf 121509793800333) (lf 121509793800333)) (lf 111225898279994892218925104)) (node (node (lf 936828446616682632) (lf 7084369458605781860368) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64325255864357) (lf 7895990184446622285868) (lf 64325255864357) (lf 64325255864357)) (node (lf 117112149942421) (lf 107763951239216) (lf 117112149942421) (lf 117112149942421)) (lf 16577650871)) (node (node (lf 118208171548823) (lf 7896026202248525037592) (lf 118208171548823) (lf 118208171548823)) (node (lf 12953526425) (lf 7527136372163099492404) (lf 12953526425) (lf 12953526425)) (node (lf 193522637217886) (lf 8707800048277673082928) (lf 193522637217886) (lf 193522637217886)) (lf 3326223))) (node (node (node (lf 2617368583) (lf 3490135) (lf 2617368583) (lf 2617368583)) (node (lf 126456052433063) (lf 8855392004271011168284) (lf 126456052433063) (lf 126456052433063)) (node (lf 1026937276964839556) (lf 81372987424776) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 132507057627309)) (node (node (lf 1171471) (lf 6641530507245635469328) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 95669054717996) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16040681671) (lf 101164599672846) (lf 16040681671) (lf 16040681671)) (lf 132506789224625)) (node (node (lf 29139004497941) (lf 116557896908816) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 7896071249239915102252) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 118211661586583) (lf 140750642741316) (lf 118211661586583) (lf 118211661586583)) (lf 1153056760913526968)) (node (node (lf 7896026205551422750854) (lf 131951596797976) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1548349) (lf 9372026952319524274228) (lf 1548349) (lf 1548349)) (node (lf 1925349) (lf 114362363281476) (lf 1925349) (lf 1925349)) (lf 3490077))) (node (node (node (lf 9739988966106397196292) (lf 3178857) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055131661) (lf 1294366) (lf 26941055131661) (lf 26941055131661)) (node (lf 1477237857751449668) (lf 114358336749576) (lf 1477237857751449668) (lf 1477237857751449668)) (lf 140203907735787)) (node (node (lf 96217938911371) (lf 86871082516496) (lf 96217938911371) (lf 96217938911371)) (node (lf 106114751783085) (lf 116560312827956) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192781) (lf 140747421515796) (lf 62128917192781) (lf 62128917192781)) (lf 2007157)) (node (node (lf 117108525703317) (lf 6715326495137909162008) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730988573316399126) (lf 7527082325669036064814) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827027) (lf 140753327095916) (lf 1827027) (lf 1827027)) (lf 1148553160883421374)) (node (node (lf 828746454143238280) (lf 95667980976156) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362592303) (lf 117659958689846) (lf 4362592303) (lf 4362592303)) (node (lf 15638241445) (lf 134154378182736) (lf 15638241445) (lf 15638241445)) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3277113) (lf 1138821) (lf 1138821)) (node (lf 10551960982613777367054) (lf 7084333436405832597532) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1581121) (lf 7896161338824648720460) (lf 1581121) (lf 1581121)) (lf 16040911015)) (node (node (lf 24740957921293) (lf 3277175) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707655931444491223180) (lf 7896017198347805163550) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12249124497688531386436) (lf 140746884644876) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 62129856946257)) (node (node (lf 10035389090457605750796) (lf 7084333429808762830864) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 11289920813158069854226) (lf 131955623329876) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 14430150867) (lf 140747555733526) (lf 14430150867) (lf 14430150867)) (lf 13798732086116386390102)) (node (node (lf 30238650327059) (lf 7084333434206809341976) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 9371864819434403758126) (lf 35737953542169) (lf 35737953542169)) (node (lf 17114603743) (lf 129753513033766) (lf 17114603743) (lf 17114603743)) (lf 3326211))) (node (node (node (lf 11074084997) (lf 3244363) (lf 11074084997) (lf 11074084997)) (node (lf 98967590576260) (lf 9371765730346996776988) (lf 98967590576260) (lf 98967590576260)) (node (lf 5704884293) (lf 131956428636256) (lf 5704884293) (lf 5704884293)) (lf 16040943787)) (node (node (lf 112710479126669) (lf 6641512492847125954576) (lf 112710479126669) (lf 112710479126669)) (node (lf 131403519221931) (lf 8855355976573503766558) (lf 131403519221931) (lf 131403519221931)) (node (lf 8707800064226900869260) (lf 96766553096206) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192074449)) (node (node (lf 1543675923) (lf 100065222246416) (lf 1543675923) (lf 1543675923)) (node (lf 93091568025198314593337380) (lf 6715425585324827770924) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 990909030104334484) (lf 127555160834096) (lf 990909030104334484) (lf 990909030104334484)) (lf 9372058511608756486326)) (node (node (lf 100615985488019) (lf 7527136356769936703512) (lf 100615985488019) (lf 100615985488019)) (node (lf 499755) (lf 105565196386356) (lf 499755) (lf 499755)) (node (lf 1153045214564942032) (lf 130853695766576) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3522833))) (node (node (node (lf 10134560903) (lf 3490139) (lf 10134560903) (lf 10134560903)) (node (lf 1400875) (lf 9371909845535072895004) (lf 1400875) (lf 1400875)) (node (lf 14430036103) (lf 101164197019656) (lf 14430036103) (lf 14430036103)) (lf 1080994218401956012)) (node (node (lf 25840603750411) (lf 8855139796094808195088) (lf 25840603750411) (lf 25840603750411)) (node (lf 1450033) (lf 116559775957036) (lf 1450033) (lf 1450033)) (node (lf 16040648847) (lf 9445669792535699652622) (lf 16040648847) (lf 16040648847)) (lf 8892402629997261095088)) (node (node (lf 46731190509573) (lf 131951059927056) (lf 46731190509573) (lf 46731190509573)) (node (lf 1499191) (lf 8855355984270085161004) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951430) (lf 127557308317776) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 140753864818872)) (node (node (lf 31337759301641) (lf 6346391615862070296604) (lf 31337759301641) (lf 31337759301641)) (node (lf 4094074925) (lf 7896071254737473241142) (lf 4094074925) (lf 4094074925)) (node (lf 1990891) (lf 134153572876356) (lf 1990891) (lf 1990891)) (lf 3440927))) (node (node (node (lf 684626317392527492) (lf 3244397) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 59926403915789) (lf 6715389548831227346974) (lf 59926403915789) (lf 59926403915789)) (node (lf 7181279307) (lf 134149546344456) (lf 7181279307) (lf 7181279307)) (lf 16175194343)) (node (node (lf 10671480967) (lf 98965710602256) (lf 10671480967) (lf 10671480967)) (node (lf 132504104607919) (lf 139650057355316) (lf 132504104607919) (lf 132504104607919)) (node (lf 6510223377) (lf 140747421515796) (lf 6510223377) (lf 6510223377)) (lf 13724904574675183108148)) (node (node (lf 99516339626117) (lf 86871619387416) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802102669463) (lf 7084369475098456277038) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305045) (lf 91270471270436) (lf 15101305045) (lf 15101305045)) (lf 70927023611969)) (node (node (lf 1279055281468375052) (lf 116558702215196) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4228309023) (lf 7822338327135587500096) (lf 4228309023) (lf 4228309023)) (node (lf 16443547845) (lf 140753327095916) (lf 16443547845) (lf 16443547845)) (lf 3391789)))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 1204363) (lf 1204363)) (node (lf 122058542669966) (lf 95667980976156) (lf 122058542669966) (lf 122058542669966)) (node (lf 11806492703664705601592) (lf 117661435084876) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 9076870068535266164902)) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 1433647) (lf 7084369466302363254814) (lf 1433647) (lf 1433647)) (node (lf 114912724082829) (lf 7305703363693911605260) (lf 114912724082829) (lf 114912724082829)) (lf 62129722695729)) (node (node (lf 97316511015053) (lf 95667175669776) (lf 97316511015053) (lf 97316511015053)) (node (lf 12282388627) (lf 139652339056726) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 1343524) (lf 14430134419) (lf 14430134419)) (lf 17114783987)) (node (node (lf 84023517546408279848181778) (lf 9371729699350954491928) (lf 84023517546408279848181778) (lf 84023517546408279848181778)) (node (lf 101717107974297) (lf 9371900848231422787630) (lf 101717107974297) (lf 101717107974297)) (node (lf 14967038111) (lf 9445804913718660546598) (lf 14967038111) (lf 14967038111)) (lf 3514795))) (node (node (node (lf 13221601413) (lf 3490125) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049348) (lf 8855301932278463594524) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125908377247941) (lf 76974940848136) (lf 125908377247941) (lf 125908377247941)) (lf 13429734148749317144620)) (node (node (lf 112711552835717) (lf 7895891089861657165840) (lf 112711552835717) (lf 112711552835717)) (node (lf 105015240155279) (lf 116558836432926) (lf 105015240155279) (lf 105015240155279)) (node (lf 14027415751) (lf 90169483231246) (lf 14027415751) (lf 14027415751)) (lf 132507191877809)) (node (node (lf 14161191059) (lf 8855301925681393827856) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447589) (lf 9371756731943835041836) (lf 103916265447589) (lf 103916265447589)) (node (lf 1098999269653250196) (lf 140749300564016) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 17249001705)) (node (node (lf 118208171532423) (lf 8855355973274968883224) (lf 118208171532423) (lf 118208171532423)) (node (lf 1414164371881738282) (lf 9371864822732938641460) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 140752589668560) (lf 9445804919216218685488) (lf 140752589668560) (lf 140752589668560)) (lf 3277079))) (node (node (node (lf 11208351879) (lf 3440993) (lf 11208351879) (lf 11208351879)) (node (lf 10994736874783114616842) (lf 94568603549726) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 4765294601) (lf 130851011411976) (lf 4765294601) (lf 4765294601)) (lf 69826572574827)) (node (node (lf 96216999387275) (lf 6346391609265000529936) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737416622097) (lf 139649520484396) (lf 35737416622097) (lf 35737416622097)) (node (lf 1071971074081079438) (lf 140747018862606) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 7986913395)) (node (node (lf 86321931657363) (lf 85772107743256) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772698647) (lf 8855392013067104190508) (lf 31339772698647) (lf 31339772698647)) (node (lf 1108007568553853078) (lf 1900648) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 14093889002893308837950)) (node (node (lf 1261038683667202056) (lf 7084261378811794538524) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 12953559213) (lf 7822338321638029361206) (lf 12953559213) (lf 12953559213)) (node (lf 7852597349) (lf 127556637229126) (lf 7852597349) (lf 7852597349)) (lf 3178789))) (node (node (node (lf 83572548509828) (lf 3285391) (lf 83572548509828) (lf 83572548509828)) (node (lf 97318390292621) (lf 7895981169550786134046) (lf 97318390292621) (lf 97318390292621)) (node (lf 15772262603) (lf 6493893502061884063756) (lf 15772262603) (lf 15772262603)) (lf 16175194287)) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 132503030833297) (lf 1490998) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174948557) (lf 1228822) (lf 16174948557) (lf 16174948557)) (lf 134706483601589)) (node (node (lf 6641530511650192507012) (lf 112160387203096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 105015642742935) (lf 8855256906177794457646) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832803997) (lf 108862657576996) (lf 14832803997) (lf 14832803997)) (lf 17249067201)) (node (node (lf 103914386137229) (lf 1277980) (lf 103914386137229) (lf 103914386137229)) (node (lf 8523341855) (lf 9371864829330008408128) (lf 8523341855) (lf 8523341855)) (lf 7449944167) (lf 3359023)))) (node (node (node (node (lf 4630585349) (lf 3408193) (lf 4630585349) (lf 4630585349)) (node (lf 55528894275589) (lf 8855247889082935050268) (lf 55528894275589) (lf 55528894275589)) (node (lf 141300197695665) (lf 139651667968076) (lf 141300197695665) (lf 141300197695665)) (lf 16175145189)) (node (node (lf 112709673787531) (lf 3408255) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026184060943) (lf 9371765731446508404766) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912724033677) (lf 108861046964236) (lf 114912724033677) (lf 114912724033677)) (lf 62129454063665)) (node (node (lf 114908697043081) (lf 7527082309176361648144) (lf 114908697043081) (lf 114908697043081)) (node (lf 31339638579221) (lf 2080894) (lf 31339638579221) (lf 31339638579221)) (node (lf 64327135043605) (lf 1359910) (lf 64327135043605) (lf 64327135043605)) (lf 17114783959)) (node (node (lf 100615582834835) (lf 98966247473176) (lf 100615582834835) (lf 100615582834835)) (node (lf 12416639129) (lf 9372026949020989390894) (lf 12416639129) (lf 12416639129)) (node (lf 1843297) (lf 108863462883376) (lf 1843297) (lf 1843297)) (lf 3178765))) (node (node (node (lf 1105927) (lf 3424597) (lf 1105927) (lf 1105927)) (node (lf 100617059360903) (lf 8855355975473992138780) (lf 100617059360903) (lf 100617059360903)) (node (lf 125358554316997) (lf 78074452492296) (lf 125358554316997) (lf 125358554316997)) (lf 132507057873069)) (node (node (lf 7527046280383705464964) (lf 5829873768000938803216) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 131403384971407) (lf 9371909846634584522782) (lf 131403384971407) (lf 131403384971407)) (node (lf 16040730823) (lf 7674638246268285353998) (lf 16040730823) (lf 16040730823)) (lf 141303419347121)) (node (node (lf 945853788350218387) (lf 8855355968876922372112) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 103915996881045) (lf 100067101294636) (lf 103915996881045) (lf 103915996881045)) (node (lf 12617996332616565440534) (lf 140749837434936) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 17248985273)) (node (node (lf 7895918115861830975622) (lf 9371900836136794882072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1564851) (lf 117659824472116) (lf 1564851) (lf 1564851)) (node (lf 942183) (lf 129754720993336) (lf 942183) (lf 942183)) (lf 3375389))) (node (node (node (lf 13356032135) (lf 3539297) (lf 13356032135) (lf 13356032135)) (node (lf 11745452171) (lf 105563719991326) (lf 11745452171) (lf 11745452171)) (node (lf 7047094341) (lf 96766150443016) (lf 7047094341) (lf 7047094341)) (lf 13503521126143666995246)) (node (node (lf 9731956871) (lf 7084261372214724771856) (lf 9731956871) (lf 9731956871)) (node (lf 62126769446957) (lf 1425454) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 101165002326036) (lf 1712209) (lf 1712209)) (lf 16577880275)) (node (node (lf 117108525670547) (lf 8855139800492854706200) (lf 117108525670547) (lf 117108525670547)) (node (lf 65424633258023) (lf 9371909854331165917228) (lf 65424633258023) (lf 65424633258023)) (node (lf 190221820510282) (lf 2015350) (lf 190221820510282) (lf 190221820510282)) (lf 1153061708850118878)) (node (node (lf 101715094446217) (lf 8855148809891132719132) (lf 101715094446217) (lf 101715094446217)) (node (lf 12684992669) (lf 9371864823832450269238) (lf 12684992669) (lf 12684992669)) (node (lf 6778560549) (lf 140750776959046) (lf 6778560549) (lf 6778560549)) (lf 3162407))) (node (node (node (lf 13624254603) (lf 3408241) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 6715398556030482104350) (lf 103915728511141) (lf 103915728511141)) (node (lf 1679437) (lf 82472767504396) (lf 1679437) (lf 1679437)) (lf 17114718439)) (node (node (lf 26939175854089) (lf 6641602564839673528336) (lf 26939175854089) (lf 26939175854089)) (node (lf 1080961229026328720) (lf 123158187999296) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 16174948497) (lf 96767089967126) (lf 16174948497) (lf 16174948497)) (lf 134705544077493)) (node (node (lf 7822230220957683957892) (lf 6420241640352802766872) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076653869361651925142) (lf 7822284274044454305838) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510338135) (lf 130852890460196) (lf 6510338135) (lf 6510338135)) (lf 17248821441)) (node (node (lf 120958896808084) (lf 6715389547731715719196) (lf 120958896808084) (lf 120958896808084)) (node (lf 17114341567) (lf 9371900858127027437632) (lf 17114341567) (lf 17114341567)) (lf 7986798663) (lf 3211569))))) (node (node (node (node (node (lf 155659) (lf 3506487) (lf 155659) (lf 155659)) (node (lf 1288081172555022350) (lf 94568469331996) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 17114325167) (lf 131954281152576) (lf 17114325167) (lf 17114325167)) (lf 15638257863)) (node (node (lf 15944059559947) (lf 3211639) (lf 15944059559947) (lf 15944059559947)) (node (lf 130303739076749) (lf 9371729702649489375262) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1146892) (lf 44535388872717) (lf 44535388872717)) (lf 1974385)) (node (node (lf 44533509398541) (lf 94567664025616) (lf 44533509398541) (lf 44533509398541)) (node (lf 3691421747) (lf 1671244) (lf 3691421747) (lf 3691421747)) (node (lf 1728595) (lf 114359276273686) (lf 1728595) (lf 1728595)) (lf 69826975162455)) (node (node (lf 47830836387863) (lf 8855211858086892765208) (lf 47830836387863) (lf 47830836387863)) (node (lf 35737953558581) (lf 7896125293534955274286) (lf 35737953558581) (lf 35737953558581)) (node (lf 8523603999) (lf 108862791794726) (lf 8523603999) (lf 8523603999)) (lf 3227907))) (node (node (node (lf 78582687194285503361908741) (lf 3547567) (lf 78582687194285503361908741) (lf 78582687194285503361908741)) (node (lf 125906229502117) (lf 7822239228152575868956) (lf 125906229502117) (lf 125906229502117)) (node (lf 1153027620231119024) (lf 131955757547606) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 16040960235)) (node (node (lf 95117487743109) (lf 5756068777307456864272) (lf 95117487743109) (lf 95117487743109)) (node (lf 91277957943850287122169870) (lf 9371810767442782191646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130305886822541) (lf 127552744914956) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107241)) (node (node (lf 936845489248256140) (lf 7527091316375616405520) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 64325255864341) (lf 8855220876281263800364) (lf 64325255864341) (lf 64325255864341)) (node (lf 121510330671253) (lf 108863462883376) (lf 121510330671253) (lf 121510330671253)) (lf 140204310421687)) (node (node (lf 100615582834823) (lf 8855256894083166552088) (lf 100615582834823) (lf 100615582834823)) (node (lf 864792845495992472) (lf 7822284277342989189172) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1585337444088922192) (lf 9445669811227397324848) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3375377))) (node (node (node (lf 2617434119) (lf 3539287) (lf 2617434119) (lf 2617434119)) (node (lf 126455515504774) (lf 116558702215196) (lf 126455515504774) (lf 126455515504774)) (node (lf 1630279) (lf 82472499068936) (lf 1630279) (lf 1630279)) (lf 130307497500845)) (node (node (lf 17043571204107) (lf 6715317483540607893520) (lf 17043571204107) (lf 17043571204107)) (node (lf 8781505959783715651726) (lf 98967589650476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13624729743) (lf 107761669537806) (lf 13624729743) (lf 13624729743)) (lf 141303419117745)) (node (node (lf 46731190542357) (lf 9371900831738748370960) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 8855301941074556616748) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116164759) (lf 114362497499206) (lf 135804116164759) (lf 135804116164759)) (lf 140753999134904)) (node (node (lf 1253401) (lf 9372026936926361485336) (lf 1253401) (lf 1253401)) (node (lf 4362575925) (lf 139650057355316) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 127556503011396) (lf 1990885) (lf 1990885)) (lf 3522845))) (node (node (node (lf 84122371432583) (lf 3211625) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941055082509) (lf 139648580960286) (lf 26941055082509) (lf 26941055082509)) (node (lf 1477224662940811272) (lf 9445669789237164769288) (lf 1477224662940811272) (lf 1477224662940811272)) (lf 16175194347)) (node (node (lf 10671480971) (lf 9371657637358869921808) (lf 10671480971) (lf 10671480971)) (node (lf 97318524526737) (lf 123157382692916) (lf 97318524526737) (lf 97318524526737)) (node (lf 53331750395921) (lf 9445525680646158417940) (lf 53331750395921) (lf 53331750395921)) (lf 64328208916533)) (node (node (lf 99516071190661) (lf 7084261376612771282968) (lf 99516071190661) (lf 99516071190661)) (node (lf 101717107957911) (lf 7896017207143898185774) (lf 101717107957911) (lf 101717107957911)) (node (lf 1827019) (lf 140753461313646) (lf 1827019) (lf 1827019)) (lf 2105473)) (node (node (lf 101165338640520) (lf 98966515908636) (lf 101165338640520) (lf 101165338640520)) (node (lf 4362592287) (lf 9371909859828724056118) (lf 4362592287) (lf 4362592287)) (node (lf 16443613413) (lf 135253889826896) (lf 16443613413) (lf 16443613413)) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3359035) (lf 1204357) (lf 1204357)) (node (lf 104464276177038) (lf 7527055294175667142684) (lf 104464276177038) (lf 104464276177038)) (node (lf 70922862534705) (lf 8855392030659290234956) (lf 70922862534705) (lf 70922862534705)) (lf 16577781959)) (node (node (lf 42333143965709) (lf 3342711) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709976289488486540) (lf 8855247890182446678046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12248998395249496195084) (lf 7305649320498383061004) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 62129856946225)) (node (node (lf 10035389090457605750792) (lf 7527055287578597376016) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 12282405043) (lf 1736788) (lf 12282405043) (lf 12282405043)) (node (lf 16309199059) (lf 96768029491236) (lf 16309199059) (lf 16309199059)) (lf 13798732086116386258998)) (node (node (lf 47830836371475) (lf 7527055291976643887128) (lf 47830836371475) (lf 47830836371475)) (node (lf 1405154423445291032) (lf 7896161322331974303790) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101321375) (lf 130853024677926) (lf 15101321375) (lf 15101321375)) (lf 3391749))) (node (node (node (lf 13221568645) (lf 3293515) (lf 13221568645) (lf 13221568645)) (node (lf 125356406571173) (lf 7527136358968959959068) (lf 125356406571173) (lf 125356406571173)) (node (lf 55531042086981) (lf 139653010145376) (lf 55531042086981) (lf 55531042086981)) (lf 1071986469458493610)) (node (node (lf 112711552868493) (lf 6715299469142098378768) (lf 112711552868493) (lf 112711552868493)) (node (lf 105015240155303) (lf 112160789856286) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854109071898132620) (lf 114358739402766) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192074417)) (node (node (lf 3422724115) (lf 9371765723749927010320) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740197) (lf 7084360466799689891884) (lf 101716973740197) (lf 101716973740197)) (node (lf 1098999269653364884) (lf 129754184122416) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 17249001717)) (node (node (lf 118208171532435) (lf 8855301930079440338968) (lf 118208171532435) (lf 118208171532435)) (node (lf 516147) (lf 9371810779537410097204) (lf 516147) (lf 516147)) (node (lf 123709958095056) (lf 134152230699056) (lf 123709958095056) (lf 123709958095056)) (lf 3277077))) (node (node (node (lf 11208302727) (lf 3318163) (lf 11208302727) (lf 11208302727)) (node (lf 3154485291) (lf 131951865233436) (lf 3154485291) (lf 3154485291)) (node (lf 126458200121478) (lf 107761266884616) (lf 126458200121478) (lf 126458200121478)) (lf 1067481769849749676)) (node (node (lf 9961376916589078724614) (lf 85771570872336) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 35737416622125) (lf 117659287601196) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040845455) (lf 127552879132686) (lf 16040845455) (lf 16040845455)) (lf 9445818464107209818288)) (node (node (lf 46732801187861) (lf 9372026932528314974224) (lf 46732801187861) (lf 46732801187861)) (node (lf 31339772796967) (lf 112161729380396) (lf 31339772796967) (lf 31339772796967)) (node (lf 999917328870719638) (lf 129756331606096) (lf 999917328870719638) (lf 999917328870719638)) (lf 2089087)) (node (node (lf 31337759285257) (lf 6420178592157042720796) (lf 31337759285257) (lf 31337759285257)) (node (lf 4094074909) (lf 8855301946572114755638) (lf 4094074909) (lf 4094074909)) (node (lf 133056612319460) (lf 135253084520516) (lf 133056612319460) (lf 133056612319460)) (lf 3473695))) (node (node (node (lf 79174032212100) (lf 3162479) (lf 79174032212100) (lf 79174032212100)) (node (lf 90671650296583557193433100) (lf 7084324430306089467934) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5167996939) (lf 135249057988616) (lf 5167996939) (lf 5167996939)) (lf 132507192058031)) (node (node (lf 11745222791) (lf 100065222246416) (lf 11745222791) (lf 11745222791)) (node (lf 132503030849681) (lf 105565330604086) (lf 132503030849681) (lf 132503030849681)) (node (lf 7583965201) (lf 96767089967126) (lf 7583965201) (lf 7583965201)) (lf 1675403389523623988)) (node (node (lf 117108525670533) (lf 9371657641756916432920) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617327796375) (lf 7527091332868290822190) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305037) (lf 7305703376888051138596) (lf 15101305037) (lf 15101305037)) (lf 70926084087873)) (node (node (lf 156132597465100) (lf 117658213859356) (lf 156132597465100) (lf 156132597465100)) (node (lf 8523341879) (lf 7896125303430559924288) (lf 8523341879) (lf 8523341879)) (node (lf 16443547813) (lf 134156391448686) (lf 16443547813) (lf 16443547813)) (lf 3457325)))) (node (node (node (node (lf 80273610948740) (lf 3522875) (lf 80273610948740) (lf 80273610948740)) (node (lf 999903581552427150) (lf 9371729701549977747484) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 11806492703664705601584) (lf 123158993305676) (lf 11806492703664705601584) (lf 11806492703664705601584)) (lf 1908841)) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 61026184060971) (lf 7527091324072197799966) (lf 61026184060971) (lf 61026184060971)) (node (lf 112713566560397) (lf 7674638245168773726220) (lf 112713566560397) (lf 112713566560397)) (lf 70926084186193)) (node (node (lf 97316511015049) (lf 9371729694952907980816) (lf 97316511015049) (lf 97316511015049)) (node (lf 16308953267) (lf 1835104) (lf 16308953267) (lf 16308953267)) (node (lf 16309182611) (lf 140748495257636) (lf 16309182611) (lf 16309182611)) (lf 16577880279)) (node (node (lf 84023517546404981246148614) (lf 7084360455804573614104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 117659421818926) (lf 12416639157) (lf 12416639157)) (node (lf 2089183) (lf 101166881374256) (lf 2089183) (lf 2089183)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3539277) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 105563585773596) (lf 1368103) (lf 1368103)) (node (lf 117111747289221) (lf 6493884492663606050824) (lf 117111747289221) (lf 117111747289221)) (lf 110016382146554406048989228)) (node (node (lf 112711552966797) (lf 8855121781696298680336) (lf 112711552966797) (lf 112711552966797)) (node (lf 131404458762415) (lf 9371900839435329765406) (lf 131404458762415) (lf 131404458762415)) (node (lf 16040730827) (lf 7674593210272011567118) (lf 16040730827) (lf 16040730827)) (lf 141303419347177)) (node (node (lf 12013723795) (lf 105562780467216) (lf 12013723795) (lf 12013723795)) (node (lf 103916265447573) (lf 7084369473998944649260) (lf 103916265447573) (lf 103916265447573)) (node (lf 1761367) (lf 107764488110136) (lf 1761367) (lf 1761367)) (lf 17249001657)) (node (node (lf 118209782210711) (lf 112160387203096) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 116560312827956) (lf 1564861) (lf 1564861)) (node (lf 140752589652176) (lf 107764488110136) (lf 140752589652176) (lf 140752589652176)) (lf 3326231))) (node (node (node (lf 13355835527) (lf 3473761) (lf 13355835527) (lf 13355835527)) (node (lf 11745468587) (lf 95668115193886) (lf 11745468587) (lf 11745468587)) (node (lf 7047094343) (lf 140746616209416) (lf 7047094343) (lf 7047094343)) (lf 69826572574767)) (node (node (lf 9731956875) (lf 6420178585559972954128) (lf 9731956875) (lf 9731956875)) (node (lf 62126769446959) (lf 100067235512366) (lf 62126769446959) (lf 62126769446959)) (node (lf 1071978771065159822) (lf 9445804900524521013262) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 7986896979)) (node (node (lf 99516071190675) (lf 6420169582758764707864) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508519) (lf 116559775957036) (lf 65424767508519) (lf 65424767508519)) (node (lf 9076798001593970114710) (lf 1933420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093889002892771967038)) (node (node (lf 84122774184073) (lf 7526983236581629083676) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559197) (lf 7896125297933001785398) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 129755660517446) (lf 7047258149) (lf 7047258149)) (lf 3195173))) (node (node (node (lf 1006739467) (lf 3309935) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577771) (lf 8855211861385427648542) (lf 130304007577771) (lf 130304007577771)) (node (lf 13758980235) (lf 7674485122781442850828) (lf 13758980235) (lf 13758980235)) (lf 17114718443)) (node (node (lf 9346855575561) (lf 1179664) (lf 9346855575561) (lf 9346855575561)) (node (lf 132504104607889) (lf 139650191573046) (lf 132504104607889) (lf 132504104607889)) (node (lf 14027432081) (lf 127553416003606) (lf 14027432081) (lf 14027432081)) (lf 16443547861)) (node (node (lf 7822122132367603810436) (lf 131951596797976) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 135801968320663) (lf 100067235512366) (lf 135801968320663) (lf 135801968320663)) (node (lf 14832738461) (lf 8707755005684329529380) (lf 14832738461) (lf 14832738461)) (lf 141304358904001)) (node (node (lf 121506572181645) (lf 139648446742556) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575607) (lf 7896161332227578953792) (lf 12953575607) (lf 12953575607)) (lf 7047274535) (lf 3457327)))) (node (node (node (node (lf 1409392645) (lf 3440961) (lf 1409392645) (lf 1409392645)) (node (lf 1315106070263595045) (lf 98966515908636) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 869299194305118384) (lf 117661971955796) (lf 869299194305118384) (lf 869299194305118384)) (lf 131957033582820)) (node (node (lf 95118293049483) (lf 3441023) (lf 95118293049483) (lf 95118293049483)) (node (lf 61026049810471) (lf 7527136360068471586846) (lf 61026049810471) (lf 61026049810471)) (node (lf 130306960662733) (lf 8707754992490189996044) (lf 130306960662733) (lf 130306960662733)) (lf 70926083956785)) (node (node (lf 114910844559501) (lf 8855247882485865283600) (lf 114910844559501) (lf 114910844559501)) (node (lf 29140480991253) (lf 7084333445201925619756) (lf 29140480991253) (lf 29140480991253)) (node (lf 1531287650685304900) (lf 130853024677926) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 17114783927)) (node (node (lf 118207768879251) (lf 9371756720948718764056) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288703129) (lf 139649654702126) (lf 106115288703129) (lf 106115288703129)) (node (lf 70925010329681) (lf 8707755012281399296048) (lf 70925010329681) (lf 70925010329681)) (lf 3244301))) (node (node (node (lf 1006706695) (lf 3359063) (lf 1006706695) (lf 1006706695)) (node (lf 127005875364007) (lf 112160655638556) (lf 127005875364007) (lf 127005875364007)) (node (lf 116561924366468) (lf 6493893499862860808200) (lf 116561924366468) (lf 116561924366468)) (lf 130307900154029)) (node (node (lf 7527046286980976582794) (lf 85771570872336) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 131403384938639) (lf 131951999451166) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027382927) (lf 96766553096206) (lf 14027382927) (lf 14027382927)) (lf 132507057660081)) (node (node (lf 1220629) (lf 112159850332176) (lf 1220629) (lf 1220629)) (node (lf 134702322458773) (lf 9371765739143089799212) (lf 134702322458773) (lf 134702322458773)) (node (lf 12618104422856248672278) (lf 114362363281476) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16443580601)) (node (node (lf 7896026205551489900690) (lf 8855401009271242670104) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 1564843) (lf 9371909858729212428340) (lf 1564843) (lf 1564843)) (node (lf 942187) (lf 130854232637496) (lf 942187) (lf 942187)) (lf 3391773))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772016811) (lf 112160789856286) (lf 15772016811) (lf 15772016811)) (node (lf 5436383241) (lf 101164197019656) (lf 5436383241) (lf 5436383241)) (lf 13503584177088541573166)) (node (node (lf 96217938927759) (lf 7526983229984559317008) (lf 96217938927759) (lf 96217938927759)) (node (lf 62125695672337) (lf 139649654702126) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510223437) (lf 114359142055956) (lf 6510223437) (lf 6510223437)) (lf 16577880243)) (node (node (lf 117110136283283) (lf 85772107743256) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633258007) (lf 131952938975276) (lf 65424633258007) (lf 65424633258007)) (node (lf 1827037) (lf 2097280) (lf 1827037) (lf 1827037)) (lf 1153061708850118846)) (node (node (lf 828746454143238280) (lf 86871887822876) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 864795044384964764) (lf 7896161326730020814902) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15906709733) (lf 127557308317776) (lf 15906709733) (lf 15906709733)) (lf 3227943))) (node (node (node (lf 11476787339) (lf 3457393) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 7084333437505344225310) (lf 97318390243469) (lf 97318390243469)) (node (lf 44535388921925) (lf 82472767504396) (lf 44535388921925) (lf 44535388921925)) (lf 140203773452463)) (node (node (lf 44531361898505) (lf 7084324422609508073488) (lf 44531361898505) (lf 44531361898505)) (node (lf 8855301943827497320592) (lf 131954281152576) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 123709085556881) (lf 9445525681745670045718) (lf 123709085556881) (lf 123709085556881)) (lf 1103514964915290292)) (node (node (lf 7822230220957885309060) (lf 6641602569237720039448) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076626847213796245654) (lf 7896071250339426730030) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8523620447) (lf 140748495257636) (lf 8523620447) (lf 8523620447)) (lf 1157564758318907584)) (node (node (lf 120958896808076) (lf 7084324429206577840156) (lf 120958896808076) (lf 120958896808076)) (node (lf 12819292335) (lf 8855401031261475225664) (lf 12819292335) (lf 12819292335)) (lf 7986798631) (lf 3277107))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3522871) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1288081174635470870) (lf 9371720694350722990108) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 17114325151) (lf 9372026958916594040896) (lf 17114325151) (lf 17114325151)) (lf 15638257831)) (node (node (lf 24740957888523) (lf 3228023) (lf 24740957888523) (lf 24740957888523)) (node (lf 6936768500368374268044) (lf 6715425577628246376478) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928820162573) (lf 129751768203276) (lf 59928820162573) (lf 59928820162573)) (lf 62129856946281)) (node (node (lf 44533509398537) (lf 9371720687753653223440) (lf 44533509398537) (lf 44533509398537)) (node (lf 3557187603) (lf 139651667968076) (lf 3557187603) (lf 3557187603)) (node (lf 5839167571) (lf 129752439291926) (lf 5839167571) (lf 5839167571)) (lf 69826975162423)) (node (node (lf 47830433718279) (lf 94568200896536) (lf 47830433718279) (lf 47830433718279)) (node (lf 31339772813337) (lf 8855355985369596788782) (lf 31339772813337) (lf 31339772813337)) (node (lf 15101321431) (lf 114360350015526) (lf 15101321431) (lf 15101321431)) (lf 3260675))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 7896026204447548293148) (lf 125905692565637) (lf 125905692565637)) (node (lf 1153027620096901296) (lf 9372026971011221946454) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 15906726091)) (node (node (lf 112709673787525) (lf 5829855753602429288464) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524510375) (lf 7822338308443889827870) (lf 97318524510375) (lf 97318524510375)) (node (lf 8707854109071898132676) (lf 129751768203276) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419363565)) (node (node (lf 936845489248256136) (lf 7822239221555506102288) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 64324987297813) (lf 95669054717996) (lf 64324987297813) (lf 64324987297813)) (node (lf 134704470204565) (lf 114361021104176) (lf 134704470204565) (lf 134704470204565)) (lf 140204310323383)) (node (node (lf 118207768879239) (lf 100065759117336) (lf 118207768879239) (lf 118207768879239)) (node (lf 516157) (lf 7896071253637961613364) (lf 516157) (lf 516157)) (node (lf 193522637217872) (lf 127555160834096) (lf 193522637217872) (lf 193522637217872)) (lf 3408145))) (node (node (node (lf 4765048839) (lf 3359067) (lf 4765048839) (lf 4765048839)) (node (lf 126456052375686) (lf 9371900838335818137628) (lf 126456052375686) (lf 126456052375686)) (node (lf 1468229559387742214) (lf 82472499068936) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1080994218402152652)) (node (node (lf 17043571204103) (lf 7084252365015470014480) (lf 17043571204103) (lf 17043571204103)) (node (lf 8781505959783715618958) (lf 105564659515436) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16040681615) (lf 108861181181966) (lf 16040681615) (lf 16040681615)) (lf 9445818464107210014928)) (node (node (lf 46732801155093) (lf 117657408552976) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 105564659515436) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 135804653068487) (lf 1622086) (lf 135804653068487) (lf 135804653068487)) (lf 135256306679992)) (node (node (lf 13745439023113) (lf 139648178307096) (lf 13745439023113) (lf 13745439023113)) (node (lf 4362575917) (lf 7527136373262611120182) (lf 4362575917) (lf 4362575917)) (node (lf 1925351) (lf 129755526299716) (lf 1925351) (lf 1925351)) (lf 3359007))) (node (node (node (lf 84122371432581) (lf 3260777) (lf 84122371432581) (lf 84122371432581)) (node (lf 59926672416805) (lf 6420241643651337650206) (lf 59926672416805) (lf 59926672416805)) (node (lf 1477237857751449608) (lf 127552476479496) (lf 1477237857751449608) (lf 1477237857751449608)) (lf 132507192090799)) (node (node (lf 11745222795) (lf 94567664025616) (lf 11745222795) (lf 11745222795)) (node (lf 132503030849709) (lf 131953475846196) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 7674674278363839266836) (lf 62127843418129) (lf 62127843418129)) (lf 1675403390463279156)) (node (node (lf 117108257235077) (lf 7895918115857467949080) (lf 117108257235077) (lf 117108257235077)) (node (lf 101717107859607) (lf 98967723868206) (lf 101717107859607) (lf 101717107859607)) (node (lf 1728715) (lf 140753863966836) (lf 1728715) (lf 1728715)) (lf 70927023743073)) (node (node (lf 101165338624136) (lf 100066027552796) (lf 101165338624136) (lf 101165338624136)) (node (lf 8523358271) (lf 131953610063926) (lf 8523358271) (lf 8523358271)) (node (lf 15906676933) (lf 140751448047696) (lf 15906676933) (lf 15906676933)) (lf 3309867)))) (node (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 122056462221454) (lf 7822203199355556839452) (lf 122056462221454) (lf 122056462221454)) (node (lf 11806208975238779568176) (lf 116561923440716) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 16577781927)) (node (node (lf 42334217707533) (lf 3449251) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 98966650126366) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12249124497688531386380) (lf 90169349013516) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 62129856716849)) (node (node (lf 10035389090457605734408) (lf 7822203192758487072784) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12148170899) (lf 139652204838996) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 101166076067876) (lf 14295916691) (lf 14295916691)) (lf 13798700558169410289718)) (node (node (lf 47830836371463) (lf 8855220865286147522584) (lf 47830836371463) (lf 47830836371463)) (node (lf 1405158271937314840) (lf 8855392014166615818286) (lf 1405158271937314840) (lf 1405158271937314840)) (node (lf 1827031) (lf 134151559610406) (lf 1827031) (lf 1827031)) (lf 3449251))) (node (node (node (lf 10000375941) (lf 3391821) (lf 10000375941) (lf 10000375941)) (node (lf 125355869642884) (lf 7822284264148849655836) (lf 125355869642884) (lf 125355869642884)) (node (lf 46734412128261) (lf 139654083887216) (lf 46734412128261) (lf 46734412128261)) (lf 1941613)) (node (node (lf 95118293049477) (lf 7084234350616960499728) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318524477583) (lf 9371864810638310735902) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854107422429315212) (lf 1163278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419363537)) (node (node (lf 10134659219) (lf 7527136352371890192400) (lf 10134659219) (lf 10134659219)) (node (lf 101716973740181) (lf 8855247897879028072492) (lf 101716973740181) (lf 101716973740181)) (node (lf 1098995421161226388) (lf 130853695766576) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 16577896681)) (node (node (lf 118209782145171) (lf 105563317338136) (lf 118209782145171) (lf 118209782145171)) (node (lf 516139) (lf 8855355988668131672116) (lf 516139) (lf 516139)) (node (lf 140752589668572) (lf 135251742343216) (lf 140752589668572) (lf 140752589668572)) (lf 3162391))) (node (node (node (lf 13355786375) (lf 3375457) (lf 13355786375) (lf 13355786375)) (node (lf 3020251147) (lf 9372026939125384740892) (lf 3020251147) (lf 3020251147)) (node (lf 5436399685) (lf 114358336749576) (lf 5436399685) (lf 5436399685)) (lf 1080994217999302828)) (node (node (lf 9961448974183116652550) (lf 9371648630159615164432) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 26941189365777) (lf 131952938975276) (lf 26941189365777) (lf 26941189365777)) (node (lf 1071978771065159878) (lf 134149948997646) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 9445818464106941382832)) (node (node (lf 46732801122309) (lf 139647641436176) (lf 46732801122309) (lf 46732801122309)) (node (lf 31339772796951) (lf 9371864818334892130348) (lf 31339772796951) (lf 31339772796951)) (node (lf 1108007568553951382) (lf 130855843250256) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 70927023792239)) (node (node (lf 1261038683667218452) (lf 6641539521041959993372) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4094009373) (lf 105565330604086) (lf 4094009373) (lf 4094009373)) (node (lf 1876069) (lf 140750642741316) (lf 1876069) (lf 1876069)) (lf 3490079))) (node (node (node (lf 83572078723204) (lf 3211631) (lf 83572078723204) (lf 83572078723204)) (node (lf 90673421238059478307651596) (lf 7527046288075924013086) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1486246156249423882) (lf 140746616209416) (lf 1486246156249423882) (lf 1486246156249423882)) (lf 17114734831)) (node (node (lf 11745353871) (lf 105562780467216) (lf 11745353871) (lf 11745353871)) (node (lf 106114751766673) (lf 123157516910646) (lf 106114751766673) (lf 106114751766673)) (node (lf 62128917192721) (lf 101165136543766) (lf 62128917192721) (lf 62128917192721)) (lf 16443662549)) (node (node (lf 117110136348821) (lf 95667712540696) (lf 117110136348821) (lf 117110136348821)) (node (lf 135801968418983) (lf 7822239238048180518958) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101304989) (lf 96768029491236) (lf 15101304989) (lf 15101304989)) (lf 17249067249)) (node (node (lf 156134677913620) (lf 123155772080156) (lf 156134677913620) (lf 156134677913620)) (node (lf 4228243487) (lf 8855355995265201438784) (lf 4228243487) (lf 4228243487)) (node (lf 15369543845) (lf 140753461313646) (lf 15369543845) (lf 15369543845)) (lf 3506477)))) (node (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 29140078338053) (lf 6715425576528734748700) (lf 29140078338053) (lf 29140078338053)) (node (lf 11806492703664705568816) (lf 131955086458956) (lf 11806492703664705568816) (lf 11806492703664705568816)) (lf 1621357445551800420)) (node (node (lf 86321394720907) (lf 3359103) (lf 86321394720907) (lf 86321394720907)) (node (lf 26941189316623) (lf 8855256897381701435422) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510062301381) (lf 96766418878476) (lf 121510062301381) (lf 121510062301381)) (lf 70926084186161)) (node (node (lf 114908697059465) (lf 6715425569931664982032) (lf 114908697059465) (lf 114908697059465)) (node (lf 1089971177462849682) (lf 1966192) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1089988771796639890) (lf 96768163708966) (lf 1089988771796639890) (lf 1089988771796639890)) (lf 16577880247)) (node (node (lf 84023517546408279848181766) (lf 7527082313574408159256) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 106115288719513) (lf 123156980039726) (lf 106115288719513) (lf 106115288719513)) (node (lf 1826975) (lf 9445561724836340236336) (lf 1826975) (lf 1826975)) (lf 3383707))) (node (node (node (lf 13221666949) (lf 3195219) (lf 13221666949) (lf 13221666949)) (node (lf 1324114368627269638) (lf 9371810766343270563868) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 125907840311429) (lf 7674476113383164837896) (lf 125907840311429) (lf 125907840311429)) (lf 13429720636300764741676)) (node (node (lf 6346382602072256233604) (lf 83572547584016) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 131403519221903) (lf 8855401012569777553438) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027415695) (lf 91268994875406) (lf 14027415695) (lf 14027415695)) (lf 132507057856689)) (node (node (lf 14161207443) (lf 9371810759746200797200) (lf 14161207443) (lf 14161207443)) (node (lf 101716973625493) (lf 7822239236948668891180) (lf 101716973625493) (lf 101716973625493)) (node (lf 65426781003799) (lf 114361557975096) (lf 65426781003799) (lf 65426781003799)) (lf 16577798329)) (node (node (lf 118209782145159) (lf 9371864807339775852568) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 9371900851529957670964) (lf 1548467) (lf 1548467)) (node (lf 942181) (lf 108863999754296) (lf 942181) (lf 942181)) (lf 3408153))) (node (node (node (lf 11208417415) (lf 3490145) (lf 11208417415) (lf 11208417415)) (node (lf 11611234443) (lf 98966650126366) (lf 11611234443) (lf 11611234443)) (node (lf 5436399625) (lf 90169080578056) (lf 5436399625) (lf 5436399625)) (lf 69826438324271)) (node (node (lf 87420906365063) (lf 6641539514444890226704) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695688721) (lf 105564793733166) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065127054) (lf 82473304375316) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 16577896691)) (node (node (lf 117108257235091) (lf 6715317487938654404632) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508503) (lf 9371900847131911159852) (lf 65424767508503) (lf 65424767508503)) (node (lf 778315) (lf 1949806) (lf 778315) (lf 778315)) (lf 14093884494345342271550)) (node (node (lf 101715094462613) (lf 7822131141761518780444) (lf 101715094462613) (lf 101715094462613)) (node (lf 12685058221) (lf 8855355989767643299894) (lf 12685058221) (lf 12685058221)) (node (lf 7315693605) (lf 130855172161606) (lf 7315693605) (lf 7315693605)) (lf 3227941))) (node (node (node (lf 5033287691) (lf 3342703) (lf 5033287691) (lf 5033287691)) (node (lf 95119232770189) (lf 94568603549726) (lf 95119232770189) (lf 95119232770189)) (node (lf 1925323) (lf 78074720927756) (lf 1925323) (lf 1925323)) (lf 140203773485231)) (node (node (lf 26939175854093) (lf 139647641436176) (lf 26939175854093) (lf 26939175854093)) (node (lf 864788446912544912) (lf 112163071557696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 16175079633) (lf 129752439291926) (lf 16175079633) (lf 16175079633)) (lf 16443547829)) (node (node (lf 7822230220957885309074) (lf 1245208) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 7010591510958326464662) (lf 9371765740242601426990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1008927826794610844) (lf 127554355527716) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 17248952545)) (node (node (lf 103364630315148) (lf 6420241642551826022428) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953575599) (lf 8855392024062220468288) (lf 12953575599) (lf 12953575599)) (lf 7986864231) (lf 3506479)))) (node (node (node (node (lf 2483134469) (lf 3473729) (lf 2483134469) (lf 2483134469)) (node (lf 1315106069726666756) (lf 9371756723147742019612) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 9445602264933595545776) (lf 9371909876321398472788) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1925227)) (node (node (lf 112710479093899) (lf 3473791) (lf 112710479093899) (lf 112710479093899)) (node (lf 61026049777679) (lf 7896071241543333707806) (lf 61026049777679) (lf 61026049777679)) (node (lf 121510062301325) (lf 114358605185036) (lf 121510062301325) (lf 121510062301325)) (lf 111225898279995991998988336)) (node (node (lf 114910844559497) (lf 98965710602256) (lf 114910844559497) (lf 114910844559497)) (node (lf 64324987412517) (lf 7527055302971760164908) (lf 64324987412517) (lf 64324987412517)) (node (lf 1531270608053633044) (lf 140748629475366) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 16577781975)) (node (node (lf 87421443301511) (lf 7084369463003828371480) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526453) (lf 100067638165556) (lf 12953526453) (lf 12953526453)) (node (lf 1585337444088922192) (lf 9445624775231123537968) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3162383))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 127005338427527) (lf 9371864809538799108124) (lf 127005338427527) (lf 127005338427527)) (node (lf 125358017388676) (lf 7674485120582419595272) (lf 125358017388676) (lf 125358017388676)) (lf 132507057823949)) (node (node (lf 7527046286980775231620) (lf 6346382602065745772560) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 7010555477762724118670) (lf 9372026940224896368670) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14966988943) (lf 8707655914397899292686) (lf 14966988943) (lf 14966988943)) (lf 141303419314385)) (node (node (lf 29139004465171) (lf 9371864802941729341456) (lf 29139004465171) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 7527136367765052981292) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12618104422856248573974) (lf 1605700) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17248886969)) (node (node (lf 7896026202252887867526) (lf 117657945423896) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1466539) (lf 123157382692916) (lf 1466539) (lf 1466539)) (node (lf 1594336947366314084) (lf 140749837434936) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3440925))) (node (node (node (lf 1122313) (lf 3309923) (lf 1122313) (lf 1122313)) (node (lf 1053937981860438154) (lf 116558836432926) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 7046995977) (lf 107761266884616) (lf 7046995977) (lf 7046995977)) (lf 13503584177088541540398)) (node (node (lf 10671497359) (lf 7822131135164449013776) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446929) (lf 105565196386356) (lf 62126769446929) (lf 62126769446929)) (node (lf 7583965261) (lf 1212436) (lf 7583965261) (lf 7583965261)) (lf 16309182643)) (node (node (lf 86321931657349) (lf 9371648634557661675544) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 9372026947921477763116) (lf 65424633159703) (lf 65424633159703)) (node (lf 1810643) (lf 129757942218856) (lf 1810643) (lf 1810643)) (lf 1153061708849987774)) (node (node (lf 84122707067016) (lf 9371657643955939688476) (lf 84122707067016) (lf 84122707067016)) (node (lf 1564735) (lf 116560447045686) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 129756331606096) (lf 16443580645) (lf 16443580645)) (lf 3260711))) (node (node (node (lf 13624270987) (lf 3482023) (lf 13624270987) (lf 13624270987)) (node (lf 103915728511117) (lf 7527055295275178770462) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921869) (lf 96766418878476) (lf 44535388921869) (lf 44535388921869)) (lf 16040911023)) (node (node (lf 44533509398543) (lf 7527046280379342618640) (lf 44533509398543) (lf 44533509398543)) (node (lf 1080969475564880016) (lf 1572928) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 132505178579089) (lf 101165136543766) (lf 132505178579089) (lf 132505178579089)) (lf 2023543)) (node (node (lf 1237015) (lf 6715389545532692463640) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8855301942174068244526) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338079) (lf 9445525690541763067942) (lf 6510338079) (lf 6510338079)) (lf 3162371)) (node (node (lf 990895282651824268) (lf 7527046286976412385308) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12819292319) (lf 117660629778496) (lf 12819292319) (lf 12819292319)) (lf 6912794663) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p38857 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e7e448879e90e3222443847db8fb60b827bac7e3102e21da406c899101a0eca7b9c72306f93dc60ea806e8a6700a4034452f8a5e157c2994f6f805201ba7b6c7230aa13dae2b981f89dc7159c2b2854a8fb73b8c3ed47af91221eba19ac35304710cbe19a832f0781129623884d4894700cc252843e892b128c24a85689ed315042b44f67805e02e27b2c7130b993d8e40b888c90bb224c42e85be910722444414ef38bfa3bca7b0c369048d3a3e0eb8e8e9ebf1ef43e4471184ba0f02386c7110b761c327aec5fd06be08e213fc4070b320842139c27f04e60f027adc565094d3d662e586828aa70a6411b45518aa2158c2a94f578a16153a7aac6d70bd617327a9c60d06ff013c226437d86fa0eec1bf4f51804e044478347dd8fba1e8644487a09e9f003400481b89e9b00240dd47df825607241a98239032a1f7c3d9c8730f653d2e27c8ece86931c6c38e81bc868b0d241db83449e9315f41f987531e8f38241034f458ad63d0e2c385ac9caf016c72b4f418346164c2a74f3f82c615cc2964f3d89ee3cee2c485b09e731654337875a9cbf101472f4f3797563cd61e283c716613cce58a8f318ed62c6a0e0cd39039a337a0dec1c1002206f2750c71d1d413cbe018822a9e5b0f942bf8eb89e5711c42684f2999be34e40e48cf29e4f04bc0b94f258eee16ca327c013013e388a325c64f0b86192a3f6c87f0fd91fc641287f09e47093415242338bde08ca291c5230ad13c8603c80b69e3f0ed478ec58d04253c6e07280149e330ff41bb4f17825e06ea78ac5c10b861a0a789c77b0b653bfe6f08ddd0d0e377a709ce13054916d676485b48fd73bfc3f54e4d8bce3932788c01f04d6087a787c12f02f13c360b783429e1701e40784f098b1e15a2783c07901753bfe44a889a9c6b38d42b4415b82b63bfa782c60f049130ae1fb8c2a9e0315747804f038b1216b4780c561099d16d62cb82108b6716d42ae85b2902b228c1d988251029223e1b0889d1007223c4014eff8ae607ea77ec2890522095c05c4e618806398277dc58d0b593be603c80b89def14343704ef584ae0052779c35504713bc61fb841c9ddf1f64440c87311013bb618683c09dd700dc0ba4ee98c1617323ccce190f313b9e3058ee5809a0912771c8910ff13b8612a82be9077223c41d4edf805a110276ec5cd0db615a276dc3e308213b661e484129daf012c03548b3916622b40c888a69dab1e743eb4ed388e212a2768c27507813b3e2c485ac80430c842ea802104413b3612a807d01e13b2e765810501ee32b2765cc7101fe320a764c12f02e903062cc84070ec102f605e800b01813b1e272810a9c3f0ffc70f4eb99d72168a762c5910e521d7a761c75d06d20b1a760c3eb0306081a75fc3fb0e263af63b9875e9d77169475cc4151d6f215c42c88209857095417182c4884f0fec3b044258a7a1e3c3e5417d980630ac3b48c2c82ef05dc006817c80e7109c1da842480e301cc00480709d6b012c0384783806e10f23c0c0070f061e02249c07b092602ea759c7130ebe158c3704eb18b4a3abe3aa8ead9c0e213a725c2e31c951ee644787b89d5710143b14ea98bc210ea753c5e30c393a9630882449d470d9c1234ea188021d7274fc37b0a9e0c34285817a9d3b181c1224e9b862a0f0274cc57109593a5e37c87469d2b18142264e93861a0de2748c03702f120263ea88089d1f04bc0df480b90e6202a746c50b0ad112862f384a108853a2e2b885689d13218c436c89110d93a1e25984b90a8615a2742c5ef007210fa3eac8930fa93a0e09883c0855b0ab415383c09d03182430882c09cff15b423884f109511f463b38b5c8f2b1f442d2879510b539f61dc82c49cd7004c0e147c79cd61f1a73dc651058939e6124860b0c1e1d8a73bc60f048d39d609a81b89ce704bc0dc4e718ade37f2737c0ef058939b61ed84189cd722644274e6982da056c00a4e6782ae059c00a44198ae61062732c5710a55351626084cb1a89398e6938cab097a3492730c59701de084a72fc5950d021d8272ec6110491396e1ea84229cb30f4c210479d91121e723d6c8730f5921ae444886a9caf1844123483d913220f272ac7bd10a1210e44a87ea90832164421478f8f1e2102729c84310b22012728c57507aa07f2727c3d31c7937fe2ba8dfe9c9b1894324487990f21a7a44bc255058121e644b889910f121f60b884350a651e463c8887c9c970f4c20e4e49873a3812723c50f002939161d483609c870e04720c3bf059138fe05881fc9c7b09541464e3b87720b023cbc79710020d8271cc7910f52042a71bc81b0f7b22543de4e35826e0842719c81b0fff22543ff4e318a0e14f2717c2df082938b61868e2b84aa0f5c1e04e29827a073a713c3d902c207ea712c2ff0519388e0fe81f907b205e2710c16903cd387e0d082109c3b17ac2204e1b8fa6386644887da9c2f380420b4e1591461044411c7951045384e3aa889f0feb21fc3fa47f391321fca708c12f0029383e285852c9c1b2064705c8990f8d382645087cf90b21f3a703c899112d38161e8841c9c071054700c897113220626ffc0b51bfb0f6c0fe479387c60f241668415011620840f887930f8537ee04581f102161ef444a87a68833058c0fd441788320e9c20b4df9879207ba6fbc57f07ca081a6fac38907c2105a6f9c477099d) (ReplayFast.packedGroup 6 0x16ca856c56f208d42ae1d1841ca14f02a40fb90a70519421e2b79086a1530fec3b983d307461082853c28702be42962f48230a14705841a1506387a60b8c83150a18a16153284fc4490b99427605481f6a1370bc484cc779212f0e8c039509589f216ca79dc4f91e75424e7da84aca12305a41a1508f8ad63d2a846c0530029422e32a887883eb145c0fa50898ade1dec843c5890b5d42163bc8422a107190c056828ca1030e7c039507f87f641f63b98422a0f70164739487990f21d5283cc82b091d41de2c68e1ea0cf1c241829066a0eb0fd41cc8420a0a7100c829507387e61d4c7048208a0e3050c0f7506f868e41b61df8288a0d7155c247506982de07ea833c8150ead4196174906387ee108a830c3f70589417e3848752a0bb1dec828505b860a203282cc5870b5d415e1e5809320ab05340f5505381ba3c72828c56b0b5d413e06e82c4a09b123c41687c0a09700ac037504990822282823c0a903f91ede3de87b6a08b00dc44c4e0587ea0e447025043806a08aa105c3f304161d4c820c17f0dfe0dea81fc56f03f940f61fa839708413b1e04780c9059e0824763903b8f521f3281cc5e3005608ba404c65d064620220fac02f02f607d42b44f778bc23dda708c0511c2108de2ff8236a06f04c418b47e5854a1fd43f250358b161d7a15ec05305791fa640687e904dd1aae355861ca06700c4117422d8bda08b27d6c5ef1f5940c62c982128db31b6418b5025806a17b419e82308c5700cc21e45d58baa409212fc62b04bd3eb601c84409f4700dc7d64f7d80663e8a2fcc4c51ef9154e2fc85528cbf0cdc118465d864640c22dcc65d0b72197a818c5d9044140be239862ca05b181430e502b861a0dea404c809071940a608e86c30601409e3cd80948fbb010c3ee5025803e099410f4335808a0cd23eec07501ee1f72811c5ed0461408618683fd06f5407e2ae854ea03b0f5c71e501b833a04ea80cc5e3045d3c262858f08a02f15c47c550158ac616b2809c6f90a5d4046025806ca01f181c2f18247048a08c4716822ea01b17bc118500b8d861872804c5ef045d401e2c784a4a00b163c2a55003809e01b2800c02d00d93ffe1c181e080d301240344ffd82c212c61ec857503f512ae255856109613fee30880e104893fe632186ca90c3182c12442bd857a21827fbc3ff06f53fd61cb841c9fe70fd420f4ff18b461ff44284fef861a0cfa7f6c60f04893fae12e85cc9fd3158c2b384d49fcf04ec00a4fe58536196a7f1c5dd1edd149e29384429fc3171c3234fdf87f2108a7eec5630a553f6e1fc884c9fb315ac7674fd788020f0220dc41b0d620bfa7eac7bd1bf13f4e1dc81fc9fa316641094fcf8ada129a7e6c15d02753f2e3d080ce9f9300b47e3c5e1087d1f7614b87dc9f8b0f540fd4fc387f208327e0c3ff04193efe187813a9f7b009c0364fbb809a01b27dcc31302753ede2ba81f88f431e843c24fb58aca16b2773c2b11dcd3ece6b8845b1aed3ec62c6820e9f5f179c7c54fad8a4e38727d5c04f1d293ea630084d29f1b166410a4f7588ea0202721c3fd1c853b0e2cb820e8fc31e243f04e3f8c1211326fdc26306361e3236bc74b0dae1d2244cc5e7087d22562b1856709a1224e04b801491231dec039488b8ade0f640fe48898ade07e23eec0cf0fba08da43fc5630a5921f676785891f3121ce15888618c16091242fc77900e521662c48f2a90af165c20382128f5b1eb4003484d8b2e084a425c6110899212676785891f19211e0218f74906f10047614833879e37ea418c57110f920962ba8e3e900f209440347c5904a1f123d5c8250f55203e42c880e905f216442b481790b220ca3c5c8170f151e8e40b87a28fcf21343f34789909a1e22416c87f106120a643f88288f5321fc3d447fd912a1ff23c6c8950f19009644a802490572254417455b9132156a400c89910010c2e439830a902721cc445446f911211ba284c8930a111e1e44987868eff22443bf45bf90c216fa408c85f0b7d156e423855a901f212c2ad47fd9092156a284c8370a1111be415846e8fcf20b423743b390260eca3f2c81107651e3640783b286171ff418542538fce094a3c3c7e504a500963c68024800f1e1c00347858f0a001a3bfc77f000d1e263c480068f171e2c0034fa78ade3bea788c5d71e21392e1fb8e4a9d47015c7514fa58c0e3a9a1bac05706e93da62ca8f689ef718347bd4ec588023b1272ec05b1cb93e8e24d843e9f430efc1de83789f3f142c2a54f9d833200527cdc0d100293ad60ec8eb4852311e42b4428b85160ee41484f998ac213527cbc6730d953e5609e81e09f271c8c2a74f9181c204927c7c55d1f1b158426844a38bce128a716c3fd1c591f0e3e183b310b2204a3f1c8170fc53e2e23884ac9d5716447554f638e1e1ed67b187b49cef0134037437586ea39da7c4c5670aa90da61b48f878c1e090a7c2c5971f0711c4267464f8aea193a41cc51d10a2149644a88388a4714942914f8180ae0dd47824f7f81ce005203dc07b0ad13d863078f609edf18943234f698d023aaa3ccc1db1edd018e3cc80628a8f151c7b44f7d899215a27bdc0590a9211323efc0450fbd3de62b8852c800b00140674f77806e110421f852509ad3dd62fc829f0c4208e47ba86609d6315f47584869912621a226bc4710ad1134e269856509ad)) (q (ReplayFast.packedGroup 6 0x468e16991a2a22f100488b51458a26451289bc50b226d46362c1918ca0e7161483950a387b2428a838c3cd20e1420e17990829ff7016c7fd5237879e462a910c5852441417e1f6905ea40b162490251e78b2a479a8f2c56d23c908de02791b6808f011c11b504787b6411a834c57320d148d62f18230a4670fe478e523187aa106290bc597242d149e2f58526a01300e4804484b80b6212a119c039046548b61f98e0b1c0e48b2917c3f922f148b62c29221040e1bfc0bf854ea457138c2d25229882638dc8c552279d0a128c143522583f607f403c8e68a44705b40ff519f861a05bc8cf522187e61d4a82fc58120bd487e38b8721231148762c584010ebd486e1e382d9081d45ae21d857522d548662c28e0b1c0e081c1ab8752a42f100c0778214a42b1dac909c57d0b453ebe7d784a8a17b0f6c85e508d861e4232908c0a92219483e0559142a41b060c6fb520b8e3a0dea904c57b0b45481e338876f01813f060da8fc0a40b15b427885aa884b1094103503b841240ec086415180ea00740a852038b060614103520181be048a722ce45081d20ce16e8832a3ff0bac71d841ea3fb0bbc21151fb8afe1d9c2d28eb1109e19447058c2b23f3030c10451f78b2e47d606f8212a3e7168c756cead0ea547c61f3865505aa21e28f7c599080e1d7a85fc6f9217d47b675b85a4a3d706841ff8376a3d319bc060508d85820b1403c908ca0db0f5c8368340a3cf19ec38c875aa3cb11c427884aca3c7139c08551e18e361d128efc71b0eb5474e8e984d4a3bb00dc29190c2a3b715d40fe51d98cea17328ebc4f31f15475604681f0a3a73c2c02a84cea3a31014338875c9ecb1c647b251cf880e1664060875f0cd23d927c6c4071f19149e01b8526a39b15c42388f08a397008c2ed821ea39347244558145118547260a681471149471e018801490e30e541d081bc8cc321c43304005800a06528e2c0e10245470e0d481e0a3831cc42a751bf804e01ba8dec11f00e146ee1a98808a373386c10f51b782363ef28dad1a91592022c4f451b38b0a08228d8c60d089946be70684129d4b016c75247fb9036103a3edc7ed103d1eb62ea87fb05c1154e14c87db0aa505463d681508fbf12248c945ff8bfe1f7a8d6c5f50fb9469e1cd81a9234d46ae01481e0a35322f4478809311cd469e391837a80c700fc0318552a34b17747f0861ca34346848d188fd05a224ca8d1c2cd05aa240a8d0c8f912220b6c48540959daa02528cfc39506853ba63128ee8a33b088c14344998bce126421f519b8bba18728ccc5c70c99465e303861ca32b1a1c30b519380ea03dc04a47fb8faa1fea8c8c57f22c9463e1f28412a31b0614102518b812607c28c4c6390c7e17328c3c5e70bca14a28c2c5930e4606d42a746298c5215a2809c1712025460e0d681b3002946061ff8593036a08428bfc57b0afa30028bec3ff034208328bdc5930346083a8bcc593034608428bbc3ff036208328bad15d22e739542d15171a2ba45be72a85a4a2db169c08587ab8f56216a8b5c5eb1f4611048b4c0b103fd459e2b385650a9d459610491638f8e168a8b0ce071c160fcc88a82090ca2030c26c4f898b1e3e2426c515f89e612928aec3cf011607c28adc57d0afe2a928acc471095d455e06d844b09a514862838520a2ab1c7420091538b2a1d7a8a8c1610689453e2ae856121c145361dc9140a2770f1c166913aa29713d476945cb8b961bf223ec55908fa147a8a4c58f089613628a3c405058f1c6c2c8875e85870b1c1de82c2a28b163c0ce854ea287058c7b5510d87b244328a0c0e10ce60bb4162513f8ede1c6c79c513d8e363da289dc24d04dd44e63b285b2a26b19c489a51178e52445a89bc1630a5544d62028760a26715bc7135131815607e2897c513027544b61fb82faa257112c7955129805201b2893c77b20b144961fb83d50746449287ac3a321e944963bd8420a2470b2c448512187a20e74210511f80a6090288ec2d1049a18c4049826ea237395c26951198caa445288bc1a906f544561f985850ea9444e0aa81650029444623c8080a21f0fdc174841ca21b05840fb510b89c621e2877c3f721dd3d662e48f58a21315bc7a547e9849a1fa236dc6db0a2d441e168908aa06f1b7481b4e7b818639ea79dc56f1e7544161fb9103873e1082213c595084d440638e875e8fef1f3c3fb50ff87aa41d287ec77920e943ee2b59058a1f31dcc72f50f7891e155c2cf50f587aa1082879c0ab1ca143c61fb82eb084543be1748e48a1db0934168826ea1d7162c3b885aea1d315bc85a50e788e2129a870c4fb21c143963b790e38ce23a82870c67301c21352863c479218d437e11d8f1890231e2440850dd8c8218ec2e650db87ce1d4a86cc77709ee16ca7fac3f51fe922461d18890a0f31de4840487b90f21a7c2ab907910f5435e1ed80a903ee054c0af90470ac2019400a8ef5214e045404050d582fe3e52869c4fd0ada16b2865c0a52195434612a82e501c21a0420282c4a19f1d9484a50cd8caa1d52865c099002943263b89094a18f035404050c5861a0d0a861c5e70881430637f817f06f9394e7298360a15f1ddc85750bf82d214b285ec56f1ce207ec017809d2177054c00a50b990061f2a85bc5eb087d090e3058242a16b1624859c4f70b5942b61ed90aca163143c09d50af8a02) (q (ReplayFast.packedGroup 6 0x4f1e0ae8342a74b0fec9d253c58ab214f29e1c3fb0ee644829e0c4151c6e4e529dfcf0b00123c829dec3f904254eee2b884a6a77313b4087484d87f221329dbc6f70de248fa9dacea509a54ece2cb915ea763165c70f484d818621329d7c3fb0eea107a9d6c6bd1be54eae9ba8fed06f51ab635b86190d5a4ea681785cca74f09343e153a58eea4b429d1c7a9021d4d9e30093668c1f183c3a153a19c6e104a9cfc5031aa121ee28384258b061092273c4e705ae0fc432a887a8f6f1edc0e9539d9e16002477c5347804e4d1a9cdce5709b14e660cf8ec2a72f0f249cac14503dd4e4e888867f002a08fc16453918092013415f42478cfe091c15f5371834a437a56ccad915f50a161eb833d050a07fa196c3d7065a4dc29c7c3d704464d4a9c6c3f908414e2e04681eca71315949c3c09d01014e1678d8ec2a70718643a4538189e61b329bfc5110e2a1bc4955537da1ba4dee31685cc9e8f0fcc2c28f4722294de668f83551a7538261f98e08a6ef132c2a85375861a0dda9b9c42b18994dc613c83c0a6df165c9b6c21100a2084a9b5c3d702d602bc0fb4d2f9c0e417a65dcd1719560a7c6974c739e36083261ecc3d18e6040c65d4c598aba158426c4c35987a30d407c8c58a6d311c426c53678c061d8a9b2cecd1e160a329b1c58f099d4d86013806aa537163c94d535f9136417a9aec5170ad1109e32884268ec316548f391d90ec14d6e2c183f320be06447a353599aaa355c3438d5286630cc41e051eb90021eea029c1a100a647aa98ac59704224c54109405386f6183c122805304194d5e1eb822302d60cfa9aac30d0e3a0de29a9c027050d4d460288ecc9c13095415f88970186194470491b2a69f0894836534d801a06fa9a5c2c5057e182c9a4c04d048d0d8e85c8362997b325c62d80f519794d1e00780b8a68b01347824861809a2182704ce0922294d0e38e91eea68310a428f533f8b024332737c2e704aa39ba336c6410cd939be2018e6ea67b1c8c0da837aa677060c1b0526d8ae649b299cc66f25b54c862c784010e524c8299bc5851d814cd605a93338aea3e2a998c8950a993e1e7c38e5d0482015c2a8532f8ede4b42996c3e10712104a995c07118954ca60df830f025e0cfa993c30f06814c961df8346a6471ca43b153218cde1d8a737c6731cdd4c7e37f9220a63b0eec187931b9e36084a981c65126054c662c7884a82d31be40b48344a62f3eb4255524787ae491c19f531583323c6a989c6430515473e0608663239d4c4612e862ca61f21bc4348632a5374a6c2a6513b8fb644ea986d2b923a94c2e7b492990c1e0b0273cc4070b3239e2984c3bd051d4b4633792d0a60f16548af530587924752981c0c322bd4c062ca866f23a54bfe024805103bd497e92f88a2a5fb395c2a852fb811e4be6270842b092142361dd83bf211941069109041040d4bc62cb867325e14bde2af8567095d4bd63de82d925e7206c20a52f181de457a977c2e704aa101433891d12532183c44b52ed847a225a73dd1151cf646ca975c1a3242d4ba60bf837aa54f1a0495352e784b20f02972c3d7044a1bdc1a052e38b1e457a943c585250d3e760cf8f9ca5c3012403652df8eca1c748a94727816a1c9a96ec2250dee0d1296dc76f1d414b6638e926e9c7338e43e652d785ee1b3296ac19921613c6e0758f1aa5a71dbc79c52d18b2a1d82808c1e720220782967c50b1e7d4abe1f782089eff03b47bf4e2b861e38aa074c0e9255d4b361118165068945a60b59168a4bb03241f7925ca5971fb43e052c984463be2963cf0b00123c1a962c28f0d760a1a961c3d70c82089414752c180ae091295fc5991c3d4af62bb8568a57705640b58014a57338dc20a52b78342485a95ace0d08293c361ec8f0ca56738341044fd1a306084273cce7900a63f42958c3bf07720d02957c0e300294ab60aa8014a5570c4437052a986820d0c01a822e9d670c443788eb2a54f1014937825501de485c1ba82c89d571c6c755462d88ee18b2952c30f00294a8e37b8742a543382c10447278aea07fa392c7270e494a7e0ac8014a53b141429e529b8ace133a94cc2c125260b12948c1fb252207f294bcfeb07814a560189018a527014c1235291805e02ea947c1fd03f600bc7834ecb9c6e105a63fcecb18fe349c07c8caaa51b1dbc8f4528b820631fa944c31107814a1e0648208a50b491c1a3528390d61f5a940c225051549fe8d78ec0a4fb3834207527b802606fa56cc2d315b149e60818c54a4ef013412052758eca397a939c2fd1a65386e70d821ca4e30cb41e0526f8b32101c3b1526d82de07fa935c67d0b9949a6196828e8e4b1c942e652258ae64892933c71d1e7149963b78e5ea4c7096481752618e3a3da292fc823082549762c18208a4b70f6c05a828ca4b30bfc69952578cee40ba92ac3ff0781494e0bf81d0a4a305fc0f0506987b241a2927c1910b06081a926c1690a5d492e2e69249a48208f41bc5247877e0a3a922c331051d490e145828f04aa0bfa920c7170e42173291fc6650cd617327fbc30d1fed48f61ec81faa477163c26a466d87ae0b9c11282550511199e333866d0b993b1e1f78ec6a20f0fc488350d7a422435a8ffc3f723fd47c63b491f08c9f002c327519f8df2467a8b5c5eb22d543361f890cc9f5f11c47d751fd87f247f291cc57b1c61) (ReplayFast.packedGroup 6 0x13945a648d591aa299c16988d291ab0b3416c88d4aa0f325c1358d6eaa0b15fc1f295038b4a1f1c10455019a8e314422c8d52a9ff139446854f987c60f1c12694f927b553f68d78208a9f70fbc8c854f9901a2062a7bc3e327b629daa7ac2cf11dd53ce8b282d911a153c627d80a9025153be0ff80150abe04eaa76d16529d729541668a52a2cb15fc1f29164a9d3159c26c54e7a9be23a2a72c2d905a62b0aa71c3c71209538603084eb08c925ee16982d912f549ee007927aa9bf0b344734e7b9c0e382c12a82e507fa39eaa6ec573208d536ea168f5f249d536606f917aa9af0044004817aa83b1bbca0e54d588e202b427a8e98a9a748dc71b93da8fd743b43f590cca9a30ffc8fb54cf81be215aa25c0930c62512aa66c3ef2405532e1468035214933660bb8cd8a993399c0f354c7872e01caa62c39900e509ce1398fdea3eb165c1fc91f48b9717942e58646a9870c14a4654c1834a08ec1be436f9e5e410c0fb42ad86de0ab2a5fc16303fd523e1f5948ea26f15cc89b54b98ae607f21b5c36b07814f26a5e93c895cb2bbc572838515f51f9612687e49d1f02bc1b8c15f03ed0dae1b894b884e747bc1ea938d080e1664108836b26da215c06094b9078201f413981f7058e3a3aa5ec013002203c2a5dc5eb0df952e609a86dc869b0d343f246dd8dba0c5a85cc30507d642e282ac3cd20a952de1a98d7ea93f15d40af949e9c2b385482f54b58df24242447c191111d52ce0d3804903c93f462c98fd08e4f0f6c39354b182fe1bfc061865122ce522a911c57307b602bc911419787da065aa57c0c9207552b61e99074a957164c7ab543b87fa50eaa54cfaf0c9144b68968420a8c30fd4a3054a7853e35faa52c0c32915528e01a8286a943163c916549f816207e2a4ec1b5242d526ea4c86fc80bb112c02e54998e2a14442a554978e2a1c7c86e54958ae63c229cccf1b2732005276ec60d1db9524e215851ca9231384087548f8f96200c99d548d849a0f2c3c64fdf87aa3f7a92dc64324b54cee18283872675522e281923a9c87030c72154898e461d129e5c7c90f9a1e343fa830327960a82a43ce35263552161c58ecb20e1520e1c2927ca90313047c553d981420a3a1d8c3b106064f64150547f8e363d5aa3ec71d0ec54b7e20092dea8f70e1c1b054798f7a41c282dc3e920b551de18287c2a8eb16542e687250cf61d8aa39c7291ead05ce0178172a8e31b7c2898316a8df1d948314f998aba3e6292fc3e724bd51b628a86e09a6f320469b81051a414fb6009800d01714c367058e071cf5478e16b91e2832f16049f6419387924c32001c1970006064aa35c6d109821b22195c305070a0caaa34c4151c6e50b2a33c38b274241c2a32c4f31ff1518e3918748a8c30e6420f50ab87f242aaa2fc027017151762e08682a8b70624447545986260deaa2bc3f907a6108aa2ac7291ed1514e0c281cea89f382c70391b3222a030ca275451805e05ea721c17f0dfe1944721544f8ca20b2215bc0c1056e215a991c401264551361db837aa89743b4965918a863b0c74136515388021c743b99152a7ab4f543df521b8ede4d0a15dc3e1243501f615d807ca89308d4151488f87da1c24447905ea88f1b8c3a1544586da0afaa21c289006248d2a20c315287f1bbc77b42a7854e3e82a1ec02b046150ee7058e0720820efc73d54398e4606a47b98ea50aa150de2f1828aa86b06a4a19c58f1ead4e063399380a863181c949542f8dea1d2aa16c3cd029a07baa15c3e1082539ee1f98e7aa49f0fac92754298a163d02a13c199062d5096301872aa8471ef40f754218072403285cc1910b060d8485c82069c670bac1fb841e8657103c719832aa83f0fdc171841ea83b1bd42e6541b8aca12a2a0cc031005e0cfa376cf5f246d1ba607e8c488b6f1bb42db86e8a4d719dc935534da8224d3405d54178c4e1362a0ac00902e9504e1a18035068150460078009017548661f692190f75503e2c283f3040d50361f99218a3670fcc8d9540b8ae212bc2b38530a8130f64a025407a7de00ac19f540582c240cc886539ba7360b22a01c67322bd50061588ea0a7ff166407792170d023da49fecf7b26d14fee12d809f1ee94fe61f0840ea7ef178c2ef8344a663163c99853f58ca2030c161511ba2360b0a114c16b04520d12307c6190c1d497e92f8754a7e7096c88853f188ee3c229f7c33f0bda08ba9f6c7090ead4fae18686f70de2492a9f4c6790cfe17329f3cc3d1e414f9670393e50ca244529f2c3eb1c16381c8d9835d0186203412582c4a7c706c40d58014a7c303bc90b93df848e015c15f4e8d8ae2383a1aec3ed0b0a48841ae8206987b00bc0188344848f091c162425f8ae23a3203ec07d04bd30d661a8c3d01ea03f464a513ba2764f6a8b4c57507b245a29eec5130ad14c6e2cb931aa7b70f1c20a53d9846a0dda9ebc7cb27ab1ee40e7529fa0d20f642ba8ffd104a193c94f923ca13f13542698477213d4cf61ff933c9e1b1be4786416f8df215cc0b750338bda40cc19f435b86b60a82820c58507e6382c7039040a203100488045ed867e17b41a153d38dfe155298ec59726394f461ec816b068a00c40fb5255861a4952943c3b3250d05be0b78e0e87671f3c1d953cf80c204329e6d2cb04dd499e3b29266a79708d41bc501789e6405a9e4c0510371)))) (q (q (ReplayFast.packedGroup 6 0x239c13b86c1097e11c42b891d723a61324aab44bf84ee1b0472380c30ede1d9425f805511ba54d225fc8e7096e391c83480f11df209dc36080c30ede1d9476692c311ba10fcaa34277896e239c37c8e471ece0f5c061876f0eca1b2c9b2906d0c32186c39980551e02563c23891d723a609dc2b19598896f391c061876f0eca462c26d84bf097a12dc3bc9518a3173d9c47386f920d24f9c8c586bb202e56028c5cf6711ce1be483493e72a96239c7b38e470ef21be483493e72516030c3b787652315552e2388571095a1ad4a7a4ef187a23bc2723cf6711ce1be472393c787ae4f1c1a0834502e24c729e3c3d701d603941118f1b254a4f1a723c77901de391c26d86c50d7e5394061954a9c8f239c37c8f6720d24f9c07580e50b2e56242388e47099d49b61ec926c9ecf1de47b3559387e62b727b3c76f1ece030c3b2958309b612fc25e84b72a3354645314fcd8a1e3f327b3c8e720d2039407787790df2560c27986c50d720cdcac2828b1ece41baac8c06103a148a61e7922891cf239cab0c6c52af5550605992850955239e473956107425504ac884f30d720f5c0f281e700a20584ac59364ab23239cab095412b2e0e841eb87390d6a4b340f281e700a205547bf9364aa835504ab0d5912b26239cac895612b2f030c3b787650d963fe4a9888dd2a8d5656061876f0eca563aac8d5612b2a239c1eb876f0eca1afc30c861b0e661ce435a906d0446565cac882552b1611c4ab9855f2b334aac9be559181861d94ac8958eab2f030c6ff958eaac3558435f9592aac3565447394f501d6039430c87330e721ad483682232aba5582acac73f29ea564e25e9500ab2313cc7fc864308e203c49b2957300aa3c02ac7c8dd1a9156362be85a4ab170f5c0738255203a0a2401880b8ab0f0f240f85575aaea55ac6e284531ba555ae22c845f1b81545e52d951711a155061d0956a91cf239c27995412af71b04a7a554191ce13ccac3957b2a81561e3bc88e709e611c435a8d2929ca03b498895871e0255cc25380330959561e30d86191d2a4dfc2e6557b9a92314408388f4aa3315fca8285a5109e458460448dd89d62372731c4dd127d237626e88dc91cf1de406195872af2239c26d86c50d7e55ec73187652a3155eeabc80c301de5394731cd231a56114473148e7ab0e55e4ac4957b0ef2030c3b286c11a52352427588e6ab131de407782f729ca548469355878ef2030c3b295830d8a561ca8c8d28ab0f03bcac2d4e51a51560e39f94f4ab0354846a4557fa9ca5502a77c3d925764a94a7755638c32186c39c86b525520efc9bd518baac615f42d1884f10a2382c3de918aa037144c80d557d89ba23fa4fed57d13fa0b4c4fb557d85b20b3c50548dd91ba55f449f518baaa646448d983a7127e241c8c588ceaafb0fcc8c8557baa42551eaa38d4a9943099c1328ca0aaf33a1421d87830bd60d12abbc5df0bc60d02abacc6118be114463354f3a9e610f2ab9c6b5094e55c62f08440aadf0f1c53b556d87c62e72ab5d52303cd55a64838915059a24da942c039250947ce2be91f307e20fb45ba556795ba53ec53250738afa47cc83983f107da29eaab2c3ef16ed558e4729165126d55861eb80e5254a4b941a1817528da16d41de937caa3f15f48f954f387b205ac01981f6a517547c94548e791ce53cc477535d861e4d72aafc73b068d4d76188935caabb0f6495292bb06853e067c0854aaab705fca93555987de549aaabcd491aa611546a3555587c23ae2aa9c8d3117648dc46e5551811a272a102c57f0f2a0812aa7ca9d29f329b491b89d2a9db029c00a4fcd861e3f3289dd13b075a53b48b283ef15ad53b6a758a5314b653e452a513ba32253b45298a5b22762952723c5711da617e421a8e46a0370c3c80d51998b8246622a9c57f22c6081219cc3e5082900f601e80fb0aa50cde19b8338aa9b1ba407d80ff189d55262d388510f7a213c70580c301e24b84aa4950b2a9734ac62484591cc555262bf8209074e0f941f78b79141647544855547989e551622f8d3c867b4024295833d0a51550e0ae8014aa83349c6958461189103c6005800901e146d68da808d011e2782a9fc59524de101c7bd8210aa7b06740f0553b876a1d8aa9ccbcf249e2ffa956c02f255954de3de9236aa6b3744a99cddd08b2318a837c3d720dd54c62f3843aaa5f00a4956806ea9d753ac52d54eda32253b2a95c0fb01ee30ca081c3c9078e281207ec10301fa54ac641552d8322549aa95c0f5189d03f607c80fd186554a6027802b00d931c63e38206820732b46388103187532ae1e489f28dd332ac3748d26aa4f15fc8b18206aa4b023c04589d4a4e300ac9704333866649c27ebc30d1fad548e0b281551e35548627584dd11e14a161eb8033006e4a12a7acd531a92118462848d591aa53d2a8fd51f19060404627551f820a041c619528b9a4e4a2c624551b889a172428b551995fe5464a8d53259dfa0a2c144802f2649547618781550275546e8b288d0aa334594a8bc2d914a5545648682cd11fd539e2858f0909661532a72d4e529cd0ce674283390a5d544e6a48d3f08b6354a68ec29b052e3472a88c82f0b4953d65368a7d059e236aa73cad729ea2b1aa72d4e529cd543e32184f326695436028804903c5542e4688a5b05a629528edc0ab23b553b6a768a5aaa13) (q (ReplayFast.packedGroup 6 0x46ac9ba872aab6f239c86d55b58ed62f0aad9c76b185d56c630d8b16a3570dd48d581e49af735e46be86891af556be34b8de6a9730f54a5c55ad8ace158429455aba71a01cc1e982faab5313ac26e893aab4f535c89455a5a5563ef24adc9b3130a024c4ad46fb8afa1beaa0ac5710a5116ae27e85aaa35746ac7dd4f5b80225052777c4530396376c7bd8d0a92eb25d403088f29cb31cbc2ee87330bc2186c2f187371cb22c147778f5b161a56862158d3e9eb715acad04eef960a2c5c7778503160a2c5c0398d5505de18c45684eef89be34446ef8de31b8636e431883230856472c77785b69cb31ccc30d87371eb63962ad1c1ed2b3f39542d04e59962e2c542748d491cb22c6c3b38d5c9cb301cc1fd8e592b3d3d6e39992048b5715b47ad85aaab4314a42b185aea7370ee41da84b3097a12e49cd82c90e46212aacfce5f09ea0bea7e8c3f91fa156761fa83990839566e0c183eb2a4d49a61eb83bf24d156668388f5f2405516e182945aab2f0b6c9ed5091861a0e4c84855958d3e1e4442a558f9d6e169a208c38508211d76202875cab170f144614815849a20548665583879a07ba9e3d3c709a555ee1f8951eaae7208c20b5355872a4d52aa5c3c92a95559e1ea938ca5ab055c96a525784ba495a8cfc3d9233d47f61e991fca7e7039c9f953118cf24c42ab0c0191a2147ee1f991fa8417161410551618b0a4582833c3ed20cd429e1ed90a6aa670fb45b5422f879254ca01ec03d09f6560c117803d09f60bcc3bc876f0eca049c06180df01c2559cab9919114c54d3e2ef934e845f08bc3588651007a13ec3b78765024e037caa695610b4555ce1f383f115ad550e2be8eaf9d5e168a9bdcb0115da4d6c52d422f807a13ecabd822ea2770f9c1f183e116ed08be3bc803d09f6049c06d80e101be030c09480832a861d94117862f227508be365861b0e72186461e844d045e4dfc9bd5543807a13ec09484d301c2037c3bc87652ae6550aac4d2bb247955ce317808309a6030c89d5543807a13ec09484d301aa036c78086cb0c361ce461e822f068a562423895432ae5562661e955d017d561662f845b18cd56066f18dcb08ba31aaabfc4d508f202faab1c3cf03e155864278e0714c6445458d554d8afa15fc532554b879e2d1aaa4c16504460cfa0b4c3a102d1551e0078009017d54ce9d081f0a037055480d552b8afa15fc2bd8abaaa3317ac2215511819253eaa43c57d0afe23929bec3e524054b2602b8f16a3e727240f883c915453b6606489e2986f0f9476c433d9096134a0bac0c9255d03fe61a80fb01ee03fc61b403daac200f435486af29e900f619e81750d0a47cc130803d25924df28f9c6bf290e3fa4302861b0e661ce48f954e988120f0201ecc51195e355c694803d1a354b266288caf1aae34a471692c8a90f1afc35484d2a8db163c2a64c31820e0414618509f8b1e427a9f3c56329d14cd602c844ca557003c00480b6997b31c42d24c778afe1eec3de8e0b10a2082407f85a4867b1de419e86a90d5e19cc358957e867b4cd465e86f9067a31dc27984c92a023a1425c84b30a460d1219eccbd0df24cd40ba86bf0c32186c39986b51f323fa419e92ab26f74ac49bd4cbda66a31dc27986bf2af2132263bd4f502ea3fa43bc93350d8231dc69483b507720b14a724c778e661ce49559562988332f4a958c41020231da9e3d23b08994cd63bc873f072a05d4ac186c50d5e4cd49bece572a014cd6161958498770dd42a546e98dd2553461d810719593a267448616a64b218c310886d1fc94b2607d829b11d1423637b908ca3e74aac839518ba50a10f2846c2250be141ce2e6825926f941be2be8eba9ecf0f2475d4ef78b821132723c5670ac214b26a2c3cf03dd239ea8888a08df73ab42d246f38afa48541f38eae8b6b0b4c16c8b28848b0eec1da83408487090c8bb8244899b39747e0884a899334fc6a9845f18a112fe2d38eb7082d09de009800d017505d63b78765018609dc3538673098e19ac33286b1097e05d42da86f3099a41b411285cd06223bdc37f92410991133637986b10d5e1a9c8348735099a4eec21985cd06223bda2dac4bf04ee05d483480eb01ca131c37c93c70df21a9c35886af0e6a13349dd8433106248fc9528ef6899b0cdc37d417584ee1a9c35884bf07ae199433586730b6a351426694bd01e24d9402893b720da08942e68311068607940ba44cd8b6a351413b86b10d5212fc35384cd0cca131c33986af0ede1d942cd93b720da391caa082251e364c7491f946d0dfe49047b384eb11cd3d9e8f988f69a8b09dc35484bf0d4e1abc99a952111cf54cc6a245b5897e09dc26686b1098e19cc35786a90d4e0e8439d88e70b6a52f4078817520dd16d61eb859b1c8e16d41de8f67051116d6aa085b520df41bc7b3cfad2a25391e46e86fb0aee0ef4111948691cf37fca79951291bb0f5c14492c905191bee1eb93248de71bec37985cc897f09dc35886730d5e1aa43bc957e896f0f9c758427791ce12dc13b84f30d8a1ae425f90692b1512fe13b86c50d7e13cc4738e470ede1d943bc9069097d1326839956684ef239c25b82771c8e41a426486432b291326336825505ce1be480e8f972b1602cc30c873326fa423477b42778ef2239c25b8e470ede1d9483482770d6a1aec32184bf81862374aa442779c8e) (ReplayFast.packedGroup 6 0x2ac0ff4ff387223fca836c3d120d946ae2039178a26315d48985195861a100490551519c6e07ba836c30d07220d0a818c4fb1aa10dde186839107ea0dda814c3f922053dc691b8f3d9caa169a777c3f12a853b9e0bf86ff0aa13b8620093549dab13942d24ebd8afa2b7a745c1452b4504260bf81c7042a030c0844e598ada13c47674e4f85c6393a6cec6fd0e9535b61fc9030992736746b6826b1925386e1ce8ef09c330fdc770487785ea42623d1c2f500e5033e43b87a3019d37be2b785ae9b9313046e44ded8aba07ea6f5c77d1ab931be2f98c6e9bd3116c6e84de388a234fa6edc265194d366e6cc84531b35376669f8d4708a6314265ec57f07d632f26ebc4030425373e2c4856891e30f444784dbf8f7e20ec28f4dbd87a2108a6ddc3e708252b8e08d936093d7051c0a189ea92e32b8c4f2814512e136ae1ea90f09b2316342d74d8f9a52363662880fb195d362e132801f090e3c4476a91929b0314ac85b852c9af715ac2d64d6f8c4a51743234d6b8e122bca684c7091635341e7998afe99a7045c938465f806a197a355c6010d5532a686590c6992f120c60b4c8f806209f40898f0698df17448ca4c398e3e152a581c267191d2b7e3b590da91e31de41cf8e3290d7252c318893c90130f540fb47e58c021aa430e46358d16188413586348fbf0efca2247d78ed6485475b942a8f3b15b479e472f87a60bc4211472b8caa3ac2373c3e50afe3aea34ec6030c391a561fd8ebc8d1b16341fc82108c6f060c760838727ad16f62388e8a8b6f14bc28585b70a52157485045b7809600a47b84151825605422d5c7331ab90e3e33386cc844309f494a404787d21f92011c01b2b6239642f085dd0c36178c2e787370e5e1ccc1108023008e1cac3ec880b071e16ac6f5869d1b5116ae34a86991b610e3e56f838f097616ac6d8868d1bdd16ae34486971b550e3ead78da0808f1ccc2ee85e12b62006c023811f023216cc25586e7066b13a426f8b02808f180c00d80231f561c8c9a48f7b2b6239642f085dd0c36178c39b872f00e20bfc1809003038a46ac00b802709560cd40238db8866b13b426f88f0808f34446f18d052376361a011c0230e661cbc39b85e30c36177472c95b1003637546db8ddb1ae6376434486970d2a0c8c6eb8d9b066a1b9c3ec807105fe0c0440581c5055616ac1c740238e66180c39787370b9e178c30d85dd0bc23964ad8801b0442113c19a87d30fae1f6470c886b0f3a202c44085b70b7a008c31b8dbb1bd2377c08f807105fe07141498809008e0d2c9a48d8a8c6f1ccc301872f0e6e173c2f185dd0bc23964ad8801b0c36088422783350fa638643eb886b0f3a1f6440588810b6e18dc6df8db90d12047c6de82ff1dce0a4c0238d808c6f1ccc301872f0e6e173c2f185dd0bc23964ad8801b0c36088422783350fa638643eb886b0f3a1f6440588810b6e1b9c17f8637052637c402386891b1e3b9c6f646e7823e352231bc7330bc6186c2ee8e592b62006c301872f0e6e173c2f08221089e0cd43e98e190fae21ac3ce87d9101622042db85bd0646008c03882ff06020714149825510120e3c023834b269236442d5c76d15d216ac58a45bd9a2235ec08f8ee705fe35ac14980468b6f113c56f85bd0c6e16dc61c46379b7e1a5c6ca45bd9be21a5c6d645b7889e0c8c3ef8da10b6e1b9c21585bd0c6e09841358c9702365694038915115d11f7e191802304ce1a5c6f387df00e20714404838f06960b549a480471b211f7e08d811719521f7c6694adf9af237ac6dd8de91bbe36a4191840d15be0e3c83681c5158e01c4132811b194d0cd6399872f0e6e173c2f1861b0bba178472c95b10036088419a872b8e5635e46dd8de900461972395c72b187335bc34b8d7c8e57008c8e582671b2a19746d64335803617742f18335023e04646888ddf1e22327a19ac7330e5e1cdc2e785e30c3617742f08e592b62006c110830104c2472c68942219b6a373c6b88dc71b961a2434b8695064637246cc8dc30976047c6e082ff060208841308e1a803756c472c85e10bba186c2f187370e5e1ccc9a3801b18be373c6b88dc71b961a2434b8695003237246cc8dc30cba12ec3e98dc11c32088417f84f915fe1db458a422185260ac40238d8280371ccc39b85dd0bc256c49a385e30b9e1cbc110801b2b020cd422e869518dd0cd66318d112ac20c8c229865d1ba21f4c3ec8f7b1c32220468286e7039616ec40483350696395c6c342219af231a46f4801908a637547bd8d07039620241a583531cae362a00dc7330e6e17742f095b1268e39642f185cf0e5e006c6358c5718de0c8c01186970442316c3eb87d910d622042db86e7085616f431b826104d640a461c401b8e661cdc2ee85e12b624d1c72c85e30b9e1cbc229801b0e56376c6b98dd90d2e0c8c32e8d9b0fae1f6443588810b6e1b9c21585bd0c6e0984135902919351cae00d84531ef612ec6bd8d090d123bbc6f8880906961caa684cd091bda072c404834b06a6395c6c653479b7636d46df8c5d0d121a542298dbd1b7212ec6db4ce7864e339a2d5c0710bba178c39b872f068a0f5c8a8816503aa0a3c03685ab268d46ae12a85dd0bc608dc25d939b051d342e95c8df88e57376c7bd8e571a160d4c6c845ab8e6e1cbc2f182450bc217742e286030e6615b42d590eb20b2))) (q (ReplayFast.packedGroup 6 0x1dbc8e756af88e213d491d56ad8b1e500ab55c1630e4d5aa61f29600ad4f50ec4f156a587f61dcc16356a3a0be2bcab50d58f1dcd5a7e410969d905e593a92dc25524b55a16167968482d305a4804924ca8bb51742d14f198626066c78c5313815a4c4a6c9c3b523ed33561658cb919aa0a5c6c955e1880a0f0210fc3db2bc102568d9829b2229007e00f8095043d5a6e22684d2ad3338fc795569787ca520c92752b38dfe30fa70bc2d51c2e446207cc3c907ca15fcad4841501f24acab4ac3c928d15a4e2be908aad230f24685568f85a65a12b46c5670986152a837c3e720dd5a2e3de885124555a261e691d4a0df1dac83756879d9e068c8bd84bd0aa11cae277872aad0b58ec0648e38a8730e6ca1c568390460b2c20b5377a6ee49bab40c2f30249119e0308466a6f313e443e509389fa424a6b4d3791ad159fe2bf8ec0acfb0b34207567b87924e849cb53f5a3664fd488a56798afa1d52b3bc3e31d710a56703880d052a1d5265cc65119820a6c14c8cb8902b0c1440a56758f86415a79dc7771e7559ce3b29086a12715b484956718b0e434a8e0c56b0a164704707566f8e1231d2b36c06103a559ae0d48f728ff71e343fd5467879a519aa3fc59128fd51ee07a8c54a173513c40c4c75860a51ea61fc385217130d61fe8255058a0f6c1e08313062a3d34618c09d015e005207fcc3501fe30c461f810118e959a6047808d140d599e02880591f1d21ae4358904accb298c57995df12ed3ba61628ee9057d598e08687ab0b4959860078009017146be8d78206acbf49347428168acbb0c3486f565b8afe4dd2b2cc30d07260d0ab2bc08d045d595682e86fc905b05140f6842b0f821efc416883b091a156428f565387c60b34a6952b587ca0b4c95a8174a7af1dc42c5871b1e3a43ac2d9855f27ad594627a8f8aac9f13ac2d3564d89ca1b9ab25c1852a4d592606f8ec2ac8f100c06e820cac8b1df46994e1188063842b21c42b08c959069168818840705fc10155c58b16571276dc2cd1db558fe3d5810c8d1b0f542b7903f0d1a07eab1ec5972abb084c9b69224a467144c0d6854e8027004c008955c8d1b1a34b189232ac7715fc0ba52f58792022c97a9562a3730e2c8dc56398ed63b9a141c76b05053d3612a8f4cac6f0954afb82e51e9b0afc71e8f4d050d444612a809d01ce4442b1ac3a103c14f5e25d854a819f033c32d5151879245446dd51d982fe382c6fb4f1d8b221d6a708c58d1e3a38441084b739cbe2dca8dcc3e511074f5c103428387ce547a01fc67b23b1006600c803f237208e213cc27905060f023e9cb1b0ed22bfa32ec65d0da61f4c441870e9d7f165475f56338e4606a42a8563180f200bc708562f842658b61da81fcac572c54b14caff2c4f1db458b524b8b8e0e5418685c90b82492a765c2d91d96457290ec71d2439589612a8897076a0a22b11c6250c12173229dc5070af614ea7cfc5871f3d16c62b684fd0b6121fe43f9050ac43066c0d28cda98e315fc63885a0ac3f1db4a93561d8b2a11dc33a84d4a3bf16448ef561b805a013c2268edf239a10fab0cc3951d25585e08981fcac2b00b421e56139fda0dec1205611870a50aab07cbb1166218c45e0560d8c0e4d22b05d12903c156bea46881a9c6b04cc71a83b503f531de1f283c903e21ef463b92f2a9db0e2cad741ed828a07b28eec4ad23ba3b4a80ec2df09de3aea806c4491f1133be1df83b9067d00e601c9009203a40323d6c2650f59006e301801b0c39336e04d94ec9127028c44949eb99de312c0e38cda92e327ac4b84f4d8bd23ba2244c00d1e99120eb058489193e120c64c4489890e12246e1560b9bbe329c2428dc6a543213c06192a0ac1304f46fc560787264082b02c2cb070650eab01c5391a8d580616c93daabff095482755fd81ba45f225fc4ef05be12fa75bd2151d6e36eaafdc4ef0b4d3f567ea8850abef095417282c49dcf0f14afb4adf9c16381c6fb8ee715bd57e616582c4abef0e2c20955f5872a4102827c403209d57ce72a9214abe34594796829b2a8557be27495ed91ce4332af5c5931bad57a62c5875a9b770f246dd4cbb818632ea395c7670e55422e16b83f12115579e3b38db2abb30fd4aec55e587223a4aa53c57d219936ce1f8872a99833304a538db29a3b0fdc17188969977347465d55e387f21cbaaf0c0a9050d577e0c18cbc9dab15f476a55dd827a07baaedc3cf272957661c8902aabaf0fcc90155d580c2043a896d12d00e520561f88814a50f0fcc94355d381c20b0aae8c3f705d610726d1c3d51fe909ae13582651b45573e3189106ab9b03747e055cb872e392aae4c76b096d1e8e1ce87a2a4fb49f49be4ff387a23fcaae3cf3d20e1375e06e8dd6ab8b1dc42d855c387ca565aae0c3e308295656aca85a6ab7f1d9c1f99542ab7b04f404181eca8970f3ca254e1985c63862addc3d5083956e61f283c91c5d335e0e68cd6ab63037442b55afa6fa38348c755a987921b9aad2d59f285921ee0c8887aab030fecac055a389d256a2ac0c77321e91ede9ca81450f6d55864168854a95f1f1c9be51cb880a472aa2eceb708255116a9b8850a75f101c163539b87724eba31bc1470c6d4dd62d08e5520e11f1e3e385a0a6ab0fbcacc534787de52ba94ac3ff034240aa926c6f92499482e7af942ca39719c416251bb8aea) (q (ReplayFast.packedGroup 6 0x163c339806301ce02ec36186b709aa4c44a0e95ad1eee391a05dc50b0b1e08ac2a5844b00c60bb405d8f571d6a039c05c82a90ae60ae6784847908ee0acea0e96ce8553500c17382ed05521b1435e82b90e810aa605e82b2845702ec07386730e2a1cd411596d50d8d08ae2c780e72806018c17382ed05d602ec19780bd045a1cc439a8715017244f435e93110b9a08ac2f884390552341c47a8cb128f6322a197c7310e46142c0b78f3f07490aa6036804f1d6a4282115c4a3066e08aa05dc67300c6039c2c7940305ce0bb405c82a90e2a02eca17874b213e1af415cd311283902ee154850b0b1e1b1439684d509a63e64707852908f2112c01b80bb00da0ace07e88f485531d243a386c50dde1bd484f40e780c60acc15480ed01ce0b9c17582ed045a02e489e8367097a0ae437786f9283a4c4430f86b70d760f741b2807100da5ac4006831707810ae61b384bd00c60acc15480ed01ce0bac11680b9227a0ae42e193110d6e1aec3a0874b0e460cbc297961b06cb341c6b08c5508c23542197ce67065d0ae607380ed2d9e0d9c25e806305660aa417382eb05da08b433980b9227a163c15c87231eae06bc00a84a306da05c41ee83c106ca0c543a385b78c3617321b6c50b1ef202f41b644a3a012121e01a852e857308b403182eb1cc20bb407380ed06ce131425e82e70ce602e489e858f05723d5c38a85cd090e17bc29780352d9a410a243cf5705da121c15982a905d6399c01185230be21aeca17832f865e0e92243c0230a5e10e42f3806d0d8e077c39a8f2912ed0ae6b67850b0a920ae47bc852f017a40241b6c36d0e8e1b043a2436d9d6a53d436086b71a0e35946458d151ac6121c6a8436781da039c03182eb045a398433980b90a1644f42c794990a96428439182b906ce50742e68e470a5e10e42678f7f09b6067457643678ce64eb498842b99cce39ca031c6730172163c15c80e100c50ae628582c30572395c61d90a085730b0c39183fd1eae0b1475187df057102e6285858f089230e2031c0ed01ce02e4733822d0ce644f42c7829300c61c5439185d506ce128c683836c89471de48ff436d9cce54f40f081e70a9200b42db872d1ab90d9e11686850e621cdc39a83a30a5e1b242518d070ba5018e07680e70172399c0e280c3045a3984339850b227a163c7ab854b228a50d40bf8c3b097a005400b91cd06ce07641d18d0700c61cec39f852f1f2e128c43140639a66359462a8d1f1aa2041c0314367acbe0d9c1da83bd07ee079ca948027005a0a1c297836d0e72341c69d8d512a422b921b6c6cf0eca23d469b8ae52a420814a8b8d2686cf4a641df82b987720974a1f9297283a186c3a340b995f60ae42c780b90e463d5c1b683670a16152c25e844907fa03b4073861f10be38ec6b383c09c7750fc1e0861b0b9a41cc98883dd0d6a5b126b3cf970e8e3a5c2f286ef20e60f7257dc50b01721c8c038858f0a9612f41fe80ed01ce19cc44b91cd0c3e02f4431d28b11e902e62c785d5045a3984339913d0172136c4318aed9a0e599458a486d95f6296c65e8aec845b15ac85a40b9a39a08b407380ed0c3e02e2431c3f70ef238ec878422d81da3984285858f1d0a218c7ab822d0a99218e7a78e730a5e1be4811422d88921c542a4822d0a5e00d47bf8fcd246a42947cb422d8dea1be4839822c8c3f142c2c785732d9e39a478485f90a5611dc2a58c391ea902e6730858f0baa039c339807111ea4a2c05e80b92c4a3d3ca4b8f568bab142c72b8c392525174e6458d331ace35946b085d30be6185c43288630faa21b42ea865b1a2a187c2f485ccaa7b399ca9e8014adab142c7cc9187213d5b4e8ea915d16995b4660d91d514a15b3e2b98e691c1d5b367e68f7ead971dac4a74c3b9cae30eab64c6cf0c4a1b421b9c37306da0f023bfc12b00821dfa7e5c04100ea3f2a6f6cded042140e693190390bc63eac302861d26fe41cab63c5e1006e10fab62c6f90e895b0e01690028e2f1c5c18a837aac6f14342de542f804650bab16c7450b561d2ab04c2e71c794a0e107820d0aba58b2788c00d001206fa31ac12b06ae07240ca45d7805639da243c4870bae3c449418634ab631dac4d74c3587fa0b9412a82bf047657dcb1b865107820f4c61a90532b625822b60c9792d7f41c4b5dce552411582657f8b1516360f9cb5d55b1ab6230d61fe82e504aa0afc11d963707820f4c57f83fd05ca095415f823b2c6e0f041e98c352bee38b43288a6307ca2ba44f990d116365aec58a96090fa65af68578b16ac130f947a3904102fe1eec40c8ee712ee58240f056bb8ed6550ab5cc28b2d6f5084255563787fa0edc1898315219658dab5ac3c91d7151ce2c89472ad671c8ca1a4c958ca25aba135c26b19290cae1e2832aa7d70e549f550a7a422429ab46c5652d1953b61e294eca0530f4481447df87761f7aa2dc38728b551ce0d4947284870af41214ec78afe3b1a989c2f3262559ae3b394a6abcb0e6cb3552338b2648caa0fc3d3283d004e0068012a87b0fd4af25195872a465290ec7712439498e2f1943c876318f493143ad875a0ec2195c3e106554d3693d934ca7d70ff49f550678b02419a8c5d5312315090e3058242a0e748fc8395475880251d29f0c40327c153ce83494f2a69f17749a754b5874252d299dc3eb26755ac61cd9462a39f) (ReplayFast.packedGroup 6 0x38e62708e38908752343d3449188561684ab084908ebb0f247aa435d9eca1d72195c2cb0d910c7642183c507c6093418e948c84330f141f384151032381c9108e0b281e206c3ff835d0dca0864195478b9cc22df21aece07222a17dc381818b06ba16fc0a7878a86bb0f2c70391150bee382c381940d06ba062c1948217842e086440847f1832a1ece3d9800684df0f1c277808f0c625d7c9158557091e20d441187f104dd5d7e1e3885110b6210c411826f84de0ebcacb575d828e073a137c08f0c6209bab62c395204106fe02b81bea7131dbc8f38f390cde1c4c86e86c89bdb100c12a83db1d1e37b4b6280e91f3a4e241094ded8332054c6f6575b87f25d663bc90f4aeaf3964609573b879a07c23b0c6f50ec200fcb9d4d158e8a34543a557558ade3a3c1ed90bd03f6003ca01575389e60412747c3db1d1d4c462cc85bd0a1e58dc2039310aea30e8c725574fadde3942ba6c09d0abe4e647ce813aae970bac84c55d187a60e8cae8571b88e23da42ca86db0ad1386e1718e1a8c1f17242e086fd0c1d3b0e2cb949f0aea38d4761971b2c5d4ae61eb830d03420ffc8be92e72a464ae2ba4d421095d5d1e0ba8f5f9ebe457213dc3a30ee656aa138c27104f60f02ba2c15f015e2022ba1c1331d2138462b78e10ae4b5c94220574184ae4f8a9c0c643270140ee030903a9cff47948618e7eae0b0f4cb82482d811a1384416549180c252429dcc061277138e671c91b2ae7f18ac3c18888ac7b0f6cb1e525b85ce496ab9ec3e918e94e1e23c9386ae771cb4937573985be4f6c410882f2dad5cde16c8eb4837f38ac71681beae6b0b4c9b7c4eb20dd4a7e9b7929eae671de41788dbca4ff0e2493f5731a41a2f8ab8bc4db020b1dbcb8b40f998ee03e407b81052a095cbe70392210dfe382ca07817f06fa08ec82083132ddd440e1fd8773220509e671e82871e9a0c5413c511f830631c27e1c767184909ce3b982728483447c12080571f855cb62b790eaae571bfc964d5d9259250f298fce07263d5ca63b99096ae4f100c0d0839b0e2e08f41bd91c7a1ba471a576d36b1c4e44340b0855f013a3e7457683bb02764e62b91c5952e45523ea478ec0ae4b003428b57238ebe1c4c3b0572187424b72b8fc3e705aa380c866571d8eee3642b8dc09f1f395c6616a83e31d755c5e79c866f0e26479c86e90730c361b1ab8ac3f31c16381c1ae880cae270fdc3bc8e5aae230e64a1d570f909e48aab86c3b928c15c2ea22922aae130b8c1cf8ef0a4330fcc11792192b0d5c1e3e4889b2442503c37f817f2bb15c1617897038ef251821b8c89306e15c062f5843aadff1be48364ebf8b2a3afc3b0942f0ebd5106a0e87430c3651042e656fd8e3e1c542e656fb8b2e037cb7cc4f50949528628594a0adc313fc09253fd8e46576242fc39910bd4c462198435007e582463993fd24dd4c1e1f19310a44b0fe42c996e11ad905b61ed80a903fd01ee0f9816d00f658c49128055260d08562c9918304294dde38d93771f195bde26e85a4adeb1bfc34a56f388965bbab78d16724755bbe04f80b100295bb6225946cadd710641da9178add351ec2a54d939b26106297fc07903be4bfc0138014adcf058480d910d1126069c03281de80f7164c2858573041e58bc03d9182adcb0934395509d87b64272b71c2d91d715b86b188210adbf0fec3ba9528adbb4dac78d56db8ef20bc47ef56d983460584b1a4fbf8a2606b40ac8fbe8cd319a48ef56d78eda57eab6ac19b034a224a941d2831f37035c7cd56cfa2fa45dc7cd56cd87f24c52b62c40301d20832b58c8192d2f0e6cb32c301287532868bb83ff0ae6083410981ab0aca224c650955ca2ef035c8bb56098b7a143c78d555d9cd23daa77bc3d507f2557276fc04f1dee3b7aaf4c04f1c7d56b63bc9028aa7f1dac2094273a05209caa9ec395205554a617a8e5a884b061421250b38ade42caa3dc857099654faa1fc407262943561c190d49c230f6c738809d03f602bc70854359a7e58546285417887a10ec0048ef6a807054c9cc53d385be064a9d6c84110411476371851c9b7f05146df9396a67b0c3499e5117861a0e4c88b53a18abe51b2999c8232b854c461698192a60f164c850401986be006295cc30d072a17b4920902a8ff70f9c12683c70ff5471e12a83b706260a248e39608982b13ac60a40959c16381c04a529385aa1db4ad451ff9daa47ae72a9688a18341c48f58c74857302e42b982b8a04702e42c785730a16152c15cc44b057121662788858a0134e840f54fd3905e168a7cbcd3906ae33ca7c1c0551d2932864498fd3010109ae650826a9ebb15f42bf8ab49eab4ae40f84e358b2e11c42ba8f1b1c6a15a2784c3e720393ad61e3906e9d470464720c25b010138ee12a82c89c270eec7204d678ee257a26b2c58909e23e0a6b1c4ef22e1358631294169a6f1f4c58b4d158c06008c80545e58bca189c2e64045808a3d7257dc1f703f20ed4576c55d0421218e1e2906e8fbf1c6c937472b87e2384a35ec84f0b45187e1ec91da8bab3b047068df48ba70f14b4b401f80ea007a2e1c0ab0aea165c06f962e894713d40559332887304f4685436d8b2e12921b3c3f10e550d9633793068177381c70585850176081a197c3d71fad0aa60bf93d28457022c64540e79c16381ca0780bba1824882031c0b90a16))))) (q (q (q (ReplayFast.packedGroup 6 0x3d68e480b301e203d2a3dc03702f54dae38d877ca39344f43be42398fc608e26f5c2ff1a4d1ca62cd807bab4601ea035c06b093f166c6f540fd82ee127a035c03500d605dc24f87290b1e4c8cb46867b2f1603f42a78551203e1444289844b0976132c01f97490cc210dc25340fd8b1e4c8c394918128aa06dc0d7888701fa132c78594990a9600fc2af8fae81fb1984059807101f9221e25d84c12f1a19869b580a1002901ae01a817700d6127e66f81b9a392250a07ac2ff188101aebc584eb28f61c6c6ad913d0e9a163c29a806b0a9e15442888e5d08925d246798d491a36355425e84bb06be17f46578d570e1a188414f8661110d01aebc584eb227a1c6c2c793c91e9e32bc6a4806b0a9604dc0dc804b18a2376407a849b190901ae02c8e8700d6127c62880f5190951ee38d885701ca49bca3d827f23065e36059867b0e36163ca4c854b007e5d2421b92f6af17166cbc643539b0e0d4c6dc578984b20a32af0c2552bc15df61ed80151862057c0ff577baf121c9a476d52707ca0fbc485489591da23aa01ac895006a1c6cbbe4895806a44fcbc7913f0b22166c44a977b2f125e2abc7c59b0e4e5e32a81c57f2a055e36281978bab463522bbdc5030aea3a1a44ad13f0e3616442a5977b016a58c42818894aefb16442a8901f0a9e112cbbe57898aea02d423891dcaefb144cbbe498f85a60b7c4c7578785be0b4c54042bd857a0e02bc2c4ef09ca2fbabc1c3e7109e216ca0688232a7d5e061f3921510b6208cbbf4035806a23d299ec39526795dfe45b8ee7123d5df66188dfc9247547c14183ed124542de85b9136a03f157c80f50b7a16e4b3abbdc55f1bf949161df924487030c341c057498c8a18f42e6536ba6d60052852d0a52e915de61f39638aeef1cdc2a8576f85a62b72b1fd63f0b4d45ae1ed916b23155d9e396873506855d861de822525860bfc143555f87ce54ce1f89532a9e71df496283bf2abe33ba4d4c1b323063bd4040499da9e626a41c2899caebf3c6c28985f928d95b76113828aacdb112438f8550ac231904a4b854f0a22437437e86190e8153ce1c4838b17411eae2d387ab021d538639985508c5318a41d853858a165074b7e843328294dae77a8f74a61f158404050238a06134a370c5110dc140361f3953f078a2ba25dbd3e728d92e8e0d4960685730f14b0842af8a160ae4a364179834e5dba057c4ef175d00d601a8dff055e05e460480af20d2271c285857f0b1e408c5d186ff0e4616942728bb3291e2f6a057c035055e05e460480af07ca15fc6ff859b138e168c4278e0b1bee58ec760820902fe030c5db84e529e601ec7ddd37f1a861c7c335900c9a874374839861b21192ede5c58e2d17b502be6ff80af07ca15fc4e3858f0b46213c42a885b1c1620a44118df71d823b9c0bf8ba1176e2ecc3918c4d088a15525d1c3e50afe213c42d8e0b104637dc7608ee702fe3e4c5d04179806a2bfc1f9857f0b3609842c785a3109e4594a8f95431aba48b406180c90bee19443be8ba31fd102be1ed855f0a2637f40fd80af02f134f62d294a1109d313621594e0855f2c6c01a82af07e65d9c6ff859b04c212dca9391651aba547caa1817f01861df437f86510bee5bc45d1c6850d721afc6aa8d530c421744987865a896f15fc06492b52a0a0f142728bb0855f00d46ff83f30afe166c157963b281e35742d1951f170205fc3be884f0dfe09541738e070aa24c349fa83fd1cad0abe705884f1daa2fc201ac03509de1a146ff82ae806b2e8cbaf8035158237fc25b906912d62ab41f38ed510b6208c7738a8e896f37fc4b58aad206e34f45598ed5109e381c75e86ff09ca12dc3288dff157a2a3c9b5937f0cda53cc83980610856186422486131f76313269ecdff09ca2af45478ab315060b4ca79842b1a8634f43628d22a06f0f9c2be8d69878a2e925d1d75f154600d66ff803509de1a14157c59b00f71df49cf403580f62e8c01a82af26d62f12157d385178900d68c085931bfe0f6c2cd83192cda100c12a9775042602bc0fb8035050e5d841e082af17ce1df481b83a51ad159b689d89c71dce208441785a71a77139460d4ba380f646041ed966d015e4dac0fb803517463984b6e4ba39bfe0f6c2cd8ba32ec22f9c3be8385074a34eab36c07b2eea59b4bba9181270a5b764cd857d0b46216c4118b6705a637d45cf566d9bfe2e8e1e283e70afa2e8c4da8ba5871651725d1c3c507ce139476a906f10b60b4c4118ee7132101ee604966d00f637fc1ed96dd015e4dac0fb8ba3174a2654014803700c24dcabb0c25505ce0a1ab6ed66d1bfe01ec9c2977917494e162c98fbf2dba4e14bbb9760aef32e8c21e95a0aeef0ef49b68ef4aeeb164c2018213042206b4074566d80f6460490988530f7226bc5fc8bcf028e0e1cb36575faebe298a85fc50b0ae242fabb9c44b0aa15dc63388eaaaedf067400a576d95821d9c55e5119a232253abb5c19d02a60782bb3d36b2ecd5da677a83c0aecf058480d910d013a00540d39634aecb253c3b3894aaec7271c3b389c280f70f6c2b98dfd00f607eabb0d38723055b767df96dcad975b2c49a48ed870a23b2bafce8f225d48ce747917b034615449198f4100aa157c00a80791bf944be8bc83bb22f6068c0729399280644ba3cac57f0f2a58eaab0c011001205e27aac1cd021d) (ReplayFast.packedGroup 6 0x1c36a55871f27091b1621a80b309551afe5fd8bad285a28da35ccbc5184650b452846338afa56da2f9cfad051516e63b793ae88a311446e145138dfa1d02113c47109e6133a07ecf3d2859000e0018d5c80d71ef4b68400380d600d400180fd239a018c89f822722b616e446d89370a2624ba2dcd15b0a16163c2dc85cf109e48b455145cf89d616922dccaa517e62e0c25bc4e50f29089e89f8227096e521c4a785b90b9e238ca5087bb103237e46dd813d07060e148e1892a8b9f246c28988d68b73232445d851389ba34f225bc063227e131428983c9096e47fc07c973514fd12de54784b716cd144e50e913f00c6131428984b71425144e4ea89cd09ba0b4c43144c594a203e455793071509089e031913f0b1e089c26283e70b721c8c7ab817f0a26173ca3388b68b9f549c45d4513aa4e235a262c8e507ca1312113c0630a1644fc2c7851309d60f9c2be85a5109e214442d922d0f7a208c4b5822728ce4c1454445138a2629444e38d3b2b8d144e2e78a1e81fb000c8e6806b0006142c8c28063227e00d407e8f410dfe144c477913b112a23dc2be90db1146208ca9f8dbb2b15144e2f984eb160215f428945f38be615f486d88a1105e211c2d245f393ea2c1c2e8d30715b9173e5d9930716d103f6285918501fa16e448c88af125e231c26e95c68b7344ec262857d0b720f242e79467115a22c41c284dd23da54fa2e7c8ab122e0e243eb45b991862294462838b078a1f5a262c8b9119e519c49040fd8a16461407e84eb2dd215f4a9985a5109e214c70387b90ea61bfca55817f098a26bc9ba8baa898b28645108959070e564207ed13b01fa15f427585a510a2216c3de8823044e4c141e4906f09870b4c5c4422792ba58e450e40fda27634ec4ce958f08260f24528400380d644fc01a800326ee253c49a88cd1286247c00cd5f32859000e01a800300d644fc00c859b0aee44fc342858f01fa456c27585a510aa20a45fc8d490d8a1ae435f86af1a5235546a98d570c424e7c2f98d47096612f42b48caf0a0a3f9407d8ff110ea119403b842b0fcd03f689f868501fa15f49a884db0d8a1ae435f95c90b4a213c4288e070f7a3af42fb822715be27741a9d3051559089e25e8d531aaa34a4657932518dd03f63428d3b1a921b1435c86bf0d5e34a46aa8d531aae0b4c2e885b90be63a22001c0fd00d644fc0d1800306a6112c26286ff0e46089c491894e844f01ac07e800303460d4c22584c50e461bfc73782270afa130c27585138b4a54cc75644c58c86068c8a2901f0cc202cc8eb44c380d603f400182270afa13cc321847117a213ac2d2885b0506208c37f87b503463d0480f87470a2252ec2534227a27e302489f81a309d60d4c2798e6f0b4e216c4119781044d0d4e27986430b1e3cac7c2946d01d60394358851315c60052113c1a31a0a39bc89f844b0986157c80f91851e0a0d4c57a400380d603f45e881a3227e00d42cd85770032000c36286b90d5e4564b36858f29321544a3690730e5a4f9cbaf8227051618ac2f84019929e15f42d188510f7a23b2001c03500d6166c2bb80fd17a2068cb368e6f04c213142be800309d62e042d283f1109e21547588e070f52194432c875325361bfc7a096f10a22030cbaf90dd20e6089c36585cf1a220b2c0868ea51a0a00646c340038e1a15f40d1966d0402071434282610a6a0f9c3da88470b4a57244278e070ea61bfc6828db91e821d1c1ab80030a0a144437e87b11fe243742e788690c4618cc6ef4bd1834659b4399861b1e82144483948478b3650d23dac38320191c362be859b104220bc2d28ed51829131601a806b0b3615dc07e81a32cda44fc2c78d3b0b4e216c41184c329321544998929b21ba41cc39980e52ebe1ac4a9a822728be0a2a261c1a31a0a39bc100913f09860e6c39a97811cba2f446f2835f1b0d130e0e285351b7213142618de4898b0d5c38687b50005130e22594970e46151c7828ddf098613146c383531bc2211c664578187065dbc20b56e9938e2eb4ae38a36ad7305dc0dc894f19ba5e0426e892ea86b139460a4ae381665ae207ec03500d603f49bb8ae2a7b3382c7039303a3664c0c88a4ae3806a01ac07e93510d8a1afc6948d53273e351c22584bd195e363c07b8ae319094e7e228845928694dde279935189d6352293cc02d113103d62cd91cd01e901ae93c806a9bd7542c6f55279a39a5e2a8e4c71b2dd123b64668943285a247a0cec19d034e05e477a93d8910f231ca16891880d701ac6ae40f5ab464e7a035c59b239201ac07a978b110e05fc2cd877d11c644f447651c980d6068c2cd93770ef9456625e917a8cc33c6c33050a5ae9202cc25e84cb09560ec421b85cc81eb03d46ae4497892e00b493c8d5081eb5e2c035859b01ea221e9b585512cda163c9b5854f0a225d2480f914508e2112c44386611efe12f4baf8f0b0959221e9b5966d0b1e02cc24e901f0a9e45642889748893b00b401b81de81eb166c01a806b0346069c0ce978b01ea12749a888871efe3c2c0bd92e108e2163c0f3873505fe152c945855f0efa1304852876318ff0ed41434887a39203c224ec58f26d23cac443877c81eb166c03581a3034e5e2c2a180f500da11c42c7802b239202cc07882ff18fe0a2c24e856881eb068c0d3819d01ea05e433080a1097a3dfcb46c2ff2515)) (q (ReplayFast.packedGroup 6 0xfdc171970904aa378428184bb2c66473412394d7034e078a6f0ce1907460fdc17180ff1bc21c8cb1981a9228a4c640f1802f1d3d378670c83f705c609541238e57034e4cc252fc00312de0fdc171970904aa0f4c20e959d0e6a39846f0496f8eca000c3bc96a514be030c4b7922f09d629543ca95932a0525be00187792d4a25ba4bcd02d0aa125be275807118a225d4030897912dd146e66f8d590a3634fa6ced40d1a711f9678a87e494bf000c6b687790eca5a949a884db14aa1e5456d46278c4e48ea0e8c0031c3a0bc43bc90811c3a000c3bc82f103a201ca36bc6d71b39074670e950f00061de417890972db65a941c181d10ae601c42c7954d2a4225dc03085a118c6214ca7387b924a507460018e1d0ef20bc484b858f2e0a5b6c1e981d104aa0fdc3398d3d185634740768f611cae155473a83c083a3000c70e82f10ef2425cb8296a52db60e0c4bb84eb2a9a1684030884f10a6382c3dc81d103a6297cb1d818315a9297e52f814714ad3a262c78e889d5b12d42b44e89a79258449b2946b08965dda712d0c31da538766ff978a9bd71d9c6114d6180c2313a56fc5e9051a35843234a5594ca2b7c52a40519e160144bb9465f850e197c2f4c28d0bd20a1a341cf590d065d24bc44de18b1e27541e041b7847606dc7b94d3da8e20f025e8c015186202025b4c257270d2c1eb7e86dd25cd2b8e5608adfabce2af250cd49b0e8d25e6af3897893ab51c42a5854f089639d246ec3cd146919b642885a0800719b400188c38b36341a452d2a10b4121a603d8fba906319ac3ebc07b1a8519b689f80030cda24d43b6894a8e1b1c343b695b28cdb000c3b2866d0e1a4ebc27580030eca397c3eb470d8e1a30223ebcb8115461f1eb1d857f0f8d1c363b38c048cdb000c3b2876d0ed61c3433680030ed61db4617937f07ae000c3b687651cbe0b1c8ef8b99157a13ac01f968f01065d82386c70d00061dac3b68765185e3b1472f82c717ce0f7c5cc8bc1157a0b4cb1d83c529051c36001876b0eda1d94336d3af185d18a65bf963b1541173e27195e68007000c57f44c58ca25292261d63b1701125e36786cd0c32437221cd3dd1efd106e186872307fa0e545d1902b0686504c7644003800623d21b9c6f70c361d2a1a9c3e107c624221a3c4dd124901ee21d85eb231500d6285854b00b23d5a001c35300f6018c1a980030df201ec9bf850b006a505421980f5817241ca01ac07b006a0d1c07a80f9155a4c1c54140f5a27e13142be85cf114a284a03dc59b068e0d4c07a841b227a01ea07ac0030df2142c1eb859b217e3de441880f502ba4dac3be859128fe152c02c8ef51ce60dcc770441b868e00d420d84c509d6125c1e480f92f0e41ba20dc59b006a0d1c1a9947f09d605fc20d80f90a0637aa20dc4eb13ba3b64102434786a6000c1eb80350b26106c21c834704aa100c17397750426237491390128873164c37c850b1ef215c4a0a88310a4618a423a91830e190d1e2dc933d2276130c1e4937f0df20f5c05c8d4321ba41cc9428225263a3bf41a382cb0871130e2dc84c3109e381c5288ebd0dfe142c7a0937f0df202e46a1907300e2178401e8740898713ac2d2857d13e9106e1a9859b08361df407a449790d229442be88c30b49106e2c9850b23910d4e24b841b0fae000c9bf84c30cda0b9c4ea866706a60ec42e6861928c90d4e07c8a1910a21ef41a94a1981f22ab4476ced51581130e24b841b0fae03e41e48003098644f47168847082a0b7c55e484787ce0f8454d44c3a27a208441780f90792130c2be8f091579130eb6b8abe892f106c3eb80f90792000c42389d5092e1ec454283e70985125e00187d7108e206c3de88ed0c86000c3eb89d509e6125a476c821105e206c47689d5a6fe0f241eb871b0ede0b1c78e866907760ef41ef86630b9a089437b92c325ca0d1c0418383027a4022423c41b0fae03e41e488470f622a0a423c7d701f2106c40c8e07108e2a0c55e966b1581211e3eb881b0f7a561c041841b108e000c38d859126fe0f5c17f89d50ec60ec41de97610b9a0a1c224966d04463eb49b4805100da37624eac67b007e2676ba49280908f206c3de930501f22ab220dc41b1cde211a4c7c4290955211e20d8003267a16e489d84c380061f5c1e484c30c8613cc24b87bd10361054169885109d6263a24bc3d70b36561c6fc8083027a3e2c2558fad29e6491c9348347092e3872261c3c9108e214442d87bd10464c142618414908f0f24476881b082a0b4c423898f8b4a15f456e48ed8f7a4c1442388ec8837398420d472985be41ba20dc7d70792000c99e87292276106c42d8823131d106e001933d0e5244ec3eb83c90836263e20a889585be0b4c5cc441b8e52106c40d87bd0fae37e409e95870106000c9bf83d7112a068cb90966d2e92173412c8e24912b166c3be8895272e263c92c492389de5a4a44ac5a709de3082394c41b112a000a20dc41b0e5123b62d2857d1835106e3eb800311da106c42848edab46169a20dc7bd2b0e37e4041813d0e3649bc42b93af26fe00fc260972125ba01c420d928a9187213c70387b58f6a2932456c30d0e460ff41ca92e8914b213c705963b13b922569bf871b10ae49bc07284c10cf600fcba486f704fe55048c1486989de139451d47d7806a27ca3daca51294e284a3d8c2d32b81) (q (ReplayFast.packedGroup 6 0x25841f2857f131a255431985a52a0a213c428885b1c161ef441182071bf2561c6dd812b008218d400e80890f6520465c0846388c60924408857d2bce16944278a63012a2c1c58b4c6f888a590a583c57d0b4a216c41191c915a2000c17984fb1a4d219e1eb87bd1b764e5c6fc8383071204f454c90c50df22aca408c55516351f5e3918b0689170f246fc81c9231d118e124855522b6332c29a85a5109e214442a8e0b105620a440883f11d621bec32886590dfe1f5ca818795281e3b04061817f0302353c49a8f8909f6111491d84690ffa2fc436a870f110a204c28488670856118c637848a9a9f155493448118aaa3022217c42f085a2042665c5550492332c1f1896b0afe54142d280c3109e216c7058823040e47240bf89c7130e579c04a89c310c656a44cd895d02de45ac7dd4ccb8aaa09248ad89b112ca163c1f895e71d621694a818795135a194442780c3115e13ec7f4922c8aab155466589770afe169442d882307ca3b9c4278e0b241a081c0bf8af3232a2ba268cc30306f5332e1248a628aab15545c04c4982fe46522aac24918922a8c1f7857f0b4a213c705820717e205fc2bf85a510a214944d7947f232a3b142c88bab17f2051c215851f0a0a3c742aa8f7298931f5c430c57f0b4a213c70589af10633b045e747d784922a8a243c1271a9e218468c42498492121c46146a78a1638746d08cc9052e361a243c765275d0a665c48913164e0b641378eb517324a345ce42499892092406f8fc10532533c89d8b75173a26441c4857d0b4a216c4118dbb244e05ac50942999b4a533c243824907c6037c7e08f7709f61a9c0b58f350532460a353c10305322d84332cc1b0a53594c52844879b4a533c12483e301be3f042c98f7709f60bcc3eb850b29ba02e470e8ccb0a52194433286a72b925074528848728ce20c45e247d789f60f8c06f8fc10fae460cae482990ca20f141e48f99208e28728c1d6a117893dde6d294cf04920f8c06f8fc11eee30bc5f3857d0712169442d88232c7236ec5e0816b14993dde16a95e717d2563c6fa4da5a99e36941244831807a17bc0374487814a121c14545298172142c91d8f9908ee50742948e471eee411436547d789f6037c9bf883109a611243eb4831a6fe20c26d2c0df1f82271c4d3857d2bce16944e1885b09f6208c14c82b90792266c0b5895c995b563c20a44879d0a121a124cb81049200bc8c18c090afa169442a87a9135e2fc449a9253168d092606f8fc1299e49a427d91f72c9232b41ef81b318120924758829f1a3136265f88c09146a2fe45a3857d1d15332e6658d89052e3692934cc092bce301292cc1452d2132d6166898485335724837865105320a6c2698e5d196945661269158a4a70b3c0479490a44f3b9c5b351ed978a4cf45f451c987c60b349ed4e8b81263a2a8e3c3cd060a4e9a8d1c63123e13b6e1e38edaa317432cb405183a99e31220b5c5931f7e05ac05180971f36460c107416b8b263efc0b5928323063e6c7f05159879e0c14b3a416b87b205ac0fb5119a9221e9c3d4882b10aa123c2ab85a0a14352443d488550b41404e0178b60a01b140c693493b927624fc32a890ca01340245bf82dd1639402616b82cf16893f8610983bd261e58ba7c5d37f0dee1732592c2df23460b6459242499cba092433584d29f0b3c54b114f818206237479b4f41aa9607c269ac7350aa131267a0802f29ca01c44bb8c4900c223d2687cd0f046634d27b0c0b905653d0601782f69e3b1cd42a7431584aa0c5270ec58f1cba3874a364f09a90e238c48f8943116e18dc4954cef805600a4677938e9e0b50e47c34efdabce244a76cc6552a85110e01684428aab3e1c2c78ea52646182c96085549d3f19547774e8989d2579a017c02f11e939d636e97689c3b39747c04e1989d2540a6f5c94b2232238a673ce85244e0a224a6c94d09c624fa32fc727016a197a66ac571086614aa660ccd519811e2606380c50f111d661918ce6862b08ec18a83c08aab16443ac8554862b0c5411e91c69b1f08ec70c433386660a1a61cc5dd286d295612b8080943300b4014852a8bdf012c02790a0805f000c01790630006295401785ef00e51cf628586cf1c3a182461c45ef8006286401783d314aa17bc30d86190e6e1cf483986e10776108a31dd443051917be2c78003074601c401783d314aa28646c780b91c3a18ec36484bb084652641de80f5051217bcaba463b8c7637aa70ec6d12d9237aea4b941d0e81363e00183a300e200bc1e98a5528c20e7c50c94571d12363a50cc02f0006295450c80729bc30f0469e86dd0a9d286600183a31431347638f80230c39297e016951894ab000c52f96a505e213ac52a87c715b530ae6f58c2095ab2c5c3b38b1a94bf000c91782f1143300bcb5280711aba5d8c4b7c06118a119fe0e58c42840b566c56a41c1838231420e8c5c11fc100be001877903a20f4c2cd896f05c60fdc52f83a31bc230ac10282550e4606a48a281e31efe00bca5142058b36000c0e8877912de297c1e982e307ee378461584eb040917162e286798b921872102c765245e0e8c1fb82e32e1209541e9858f040a347494c8e570b821c7c05c8607143108162c780c304aa132c33f8679293217342f4820503c642847419450840b05fc1028a629bc309549c8806d00564d4a615cc2b0746) (ReplayFast.packedGroup 6 0xf54054821f29962022124c3f10afa08143b280030c1e47d4017824909ba1a9c4ae89872b3e48da353c4dd0afa168442888550f7a1ea43538a0525362332353d237120a20b45aa4249a3ea00bc1fc850b230a1b84124899b12ba261c45b89a7238e5a22124c249145228144668a1d059e023ca4883051085092612484e50d4d1b8605c937f07a20e7c37c8dbd06e64aa43a5923f0b9a0efc35b862c8d4f4dd42d0944516610926482892b123e093412492368c1f15f410280030c1e25744b586e105ea13ec3538869130e263691b866d8f7a13743364869937215f43b2849710d2266a353c96b0dc21d9426e86a68dc300bc45b8ec7130d1a9e2c782f509f62634353460f800608141f8876501ea1b8460a860f16c62774471882d1565183e1fa8723073241d41db83d106f20dec30792c0982b15f417a8c1513ba29dc55984dd1d1530562be8c1509ba1684638885103061ef45149237167530561fa872307325c0c1db837b02fe229626e8c708dc3000c10283f101ea163c3b288a5017a1b845b189dd11c602346424b6387e213743e38c71030624aa370c3f50e460e643709074914b13ec26e8d488d4f0fc42be88a50d4d26361fa872307325c0c370c749006a0edc74e837881eb15f43b2853523060bbcb8284fb01ea125c37089dd151e2acc434c4dd2b491b8626e86e0892f4dfc03d84970cd6350a370c57d18e216840bf8183109e28a4705937523662e7c061886881eb163c07a422b87e2530a102c205171208144da8205000626345b1820500064e9460d857d00061de4115858f0dc208142cd85a310aa1ea449e9119277a3f7c60a80c305964f3a88cc2050dc224f4a888aac8457000c370802f040a24f45a68a3d0ef200bc05e822a9adb168c72a95da8dc308145c480032d4a1b841028c1a8dc31b845b14cb9905e2db627485a696c708147448c16931b5a9460d46e1840a000c9d291f516c626345c586e114fd2d8e00193a5040a306c00191f5040a2ab4001877909f60bd439e49d586e648fa39ec3f10afa53ecaa185a3018619444278cb909a63db472e46e18dc2566c5b646e18ef20bd41fa8f6d1fe654a43dd8b6320e22832102c4dd040903d639e861b01ea4dfc38a86ef13aa1b82102d3871ada4d94102808f13222e6416e8631223108166b6820512254d966b68205005e2c9a6b6d387040a000c9c9939f1ada5a948094d6d811e0b3c3ca85a722da030c6b688550f524d929cfd3932d4a253a9c9c02f0afa579c4a58795157a164c5ae92538b4a21543d482cf011e494a9c7d32519154e1e9bb8002a70b4574167808f292225729bbc7791ab94dae48285a710a21ef49a85365859e023ca48896aa6a348dc4665325811e5542818c5a51bcf15f456042979a4e0a6c14b4ae38ef2379a102c20500062b8c8fa8a82840b000c57196a5173a2b8c102857f0b4a213c1f9800307324d427b6c3f5073251841db904095c73db481880032d4a47d45714f6da0623db400196a50b4e213c70593652bce2f9c99b89c2a50b4a144b6503180061de48184f6d80061c8c8c093252d4a2b8c00183992ab205fc7b98ea51ed94c961cc83f50ef20bd47f99529083e0edc1bd817f2ab24c92102c20513214d964e39353ab362fa24afca2b2b36257a14bc0c3052e349a9a8c0bb1d4a0aa2305c9912b8e2d9a243c60b25810a5e14b8486a64b25ac991ca8f2b8e2772987c63114ed4ba63188b3aa58739745db52a1ab362f9a94dc061011e0b3c087528593be571c5485281945648dc59e526994f248dc4ef42a99c0e382c2c79161281e48842b382a8929b13944a652538216492e06193bca48b29d491b89da9ec359a44678093120d2a165bb959b15090abe27184e51169000e0018b04836715cc157949527e206cc23c8f60a47713a460b4fd589d22aaa77ac1c91fa9197e1ed865e8fcb1aa43f24e639a76398a233c4eb08cd2f4677a8bd08c671dac319522787ce54fa25fc76d097d47063b4971e9c2f1da470b4371801a0dc2804c15f28053e162c391c0800711ec0014b25a01203cc592433b9eb23e12198c33b066146be1eb924492471d9c4914f8987da3e2275bc76b1d6d05f6386817c91bb0f1446e484787ca211a8c1c02f162119a63b78668a2070f448814ef185c63bc28b5c3fd24950cce725825507ee0b8c1e98332a0570f948d74fbb9efe4e4a7c4c1892cdd21fe2b5887e9eef0f94b0f4971838a25c270ec583295d36961f183e707ca2a126a7c3c71e59332e1f183e5150131be1f183e712292c1e01788fe9327213c42d80952ae525861c48bd892ab0f2451e4811879251723d9c57f0c6b21442d1400389ba000a2aacaa308c7566c5e74249879e51da001c0030492118c3b5876d173a44fc5cc4249800609242318f3107c61db43b285550c6a44fc762911f17cd18d689f8abc8aab44fc4e144638006230c1248003135e2a8c3b282c707be3b1488f8bce811348dc5a44003849214d42aa8463102202244c88a830afe0f942d2885b10463b9c5ce8b67171205bc31986ff2b9219441f2857f0b4a213c70582072a0a05fc760885b1046215441480c316ea2e44186839520560ef40018b27078e463c0e58c6f1f11000e37f86510186000c05493571f12431c22594ee81130224541857f07ca1694427885110b6382c3de8823040e122c50940899326)))) (q (q (ReplayFast.packedGroup 6 0x1de41ea9461091518967038e0b281e4fd40bf92fc8917381c705933717d109e61fe8eec843f03d410f827929fe169a23bd38f191622ec04988d284f3087c07a802f2041087e2bf85a3000603d4017821f0afe213c7058ec110b6208c42887bd1c0e11dc910940f04f21bfc0bf84db09ca24acb6280632d7111de7b0894f181231dc52842798afe382c760802f07e6503c13c81030916463c20a8383059650ec49582d913f509e601780631b11087e2bf884f1c163b0417588f10ef2350c0398399145103d600182790eca451c13c80f50b3605f413c821f000620c43b2862505da163c33984fb21c21b3c36684770c361932418c673106121a654c83892ade50aa418c2ed01c24e7a13cc27914c5189617683fd07b609540548e3d0bd23a6c86e866725d9155e06980d9002909e62bf85a304f2155c2bf821f0006213c42d8e0b10463b045f384e31062570ca828b3b07b602a41728e3d04aa17a406186470c4a0b0c2c78e5715bd20c613c80f50afe213c705883084f315fc2d1886907ca155c2bf821f0006213c42d8e0b104637dc1048ee702fe030c13c87232d8a2b14acb8ae69bcf0f947738ae884f30ff41ed825501520b9413c95f690d303d457f455781ea000c2ab88690afe168cbb8857f109e382c7608be9109e381c88a86510afe0f94705820901860bb49cf48698afe1c8c2d183e5109e216c70588231bee3b9c0bf96c515d1155e2bf85a30afe213c7058ec1179e5dc46048723109e381c705940f236644540bf80c30ca213ecb78421f843e03d42ab486795461dac56045578006379c3b291470e19087e07a800310ce087c4349021227a168c2ab857d13bd155e2d185570afa29e455f9269012618c4271904c90d3000c433918505da15e407084fb10d1461600180f510ce087c2d1902190a21ef4529c9dd246e294a10fc57f043e50dc2d183e50afe213c428885b1c161ef44118ec11bee3b9c0bf848b230a408494d95c313f5408639191c7204150de2bf85a3286b28d4a01c8510f7a48dc5a351c787060e548c783c713f1219e0018de7238e219c89e9402a82b15f49155403958215f49158abca79344f48ad4867800644f48e394032792216c41188471dce2b044ee885b104621444338dbb07122a1a9e4d403238e000c42d882310a22b049e497791c5a273aa01d1c701ea2a8a8e3c0f5000644f42bf85a3274e1c8c8e353cd90b62a8c4118847279a104c9e7c3c913b94f361c48a98a7931ef48388e2d151d4e9e2bf884f10a2216c70587bd10463b045e78df7091628a28e3c3fd109e214442d8e0b1cf61ef44118c0907ca37dc773817f091654f450f518587ca3b9c72dc9f92b86286a434d0e1024a049c23c88689bcf087c0014c15878e272a044c089146d087e17680e10ce613ec093812522ae46fa07ac00307ee0ba407a83d51cb656ec3b2959d0ef20e7c10f864b14c615fc950922b109e382c76092e91aa9087e1748255043d03d66f380f518293a2e528876714991e660a28798982b5a9456a40f581ea277407a80031bce0fdc17487651b7a5a945608a8f079a41c43dd8e8b15320fb4182880d0496450207ac0f52d4a2c6a31bc57f0c6d03d61f9800301ea018c60a40f59bce0fcc07a5119909e214470587bd1d8241c45cf50f7a0e248dc5984de7ad4a000c1748de721ee2b0417490f713ba15f455e91c724565c244289479151d43deb5290f714a215fc617970b24562d8442897090f7a41c45e250f787ee461488c83bf21ed4cde9fa8e57055143de2bf8a4d2456213c70590f71d8228a28c2c57f07ee4cdc705930d1d820efc12a90f723094cde2bf87bb109e41c491b922b17825c245ae4de7ad4a000c99b89dd1bce23c45479393a2e641c299bc003266e4e4a9cfc4fb22354e4e7459387ab3628a29b2c0e10ce6446a99bc57f0ef223c4b5282e9266e09542d18d4390a254dc6a1533787ee450294dc84f1c163b045f35281909e214470587bd1d824a028e3cabd2e1629da8c2cb3b2e162f9a8a6d071246e29a288cc57f261a1af287bc399208141e6838923716653bde42788511c161ef4760907117413bc61fb872e9d170ba41fb914d2e05350e42788511c161ef4760907116663db45954d1987223bc2199c08306652d8e092812710d3009c05f48178c621fbe27188170fde43b2421d3dd0029205e417881721ed20b627195ce82b72e743b38b9880072b6c00196a502b51f0e3188a4c82b7056c58d47998306220a3a7d529077a41e410f46e1a46e024c9e646a79fbe2992307c1831149124626e965a86df1f0c8ae42058f7a576a0adcb05040a056c3a68ad48493238c99b892a82b7056c0178249040a1d940018491073e559c568836f11e912460ad8071040a13742c7802f000609243b2849107f24ef477b8fdf2ace030c10882cb15a225dc0bf838307e215f42d0884f10a61fcc3dc8f23039e1d3c09e8d5b10121cdc2a4862b2ae9124626e802f07e215f4568824d06de238c45b891f18e20f2c2d0817f0306213c495880d07ea1c8c1cc8d1886df3b1c531415b8492000c17a907907aa08143b29529077a087c1b7807307f20fd427d815b0d4e020c3078491130d183e2be860f092313742be8d271a22099c2488b0c8d4f202409495610f31183e53b8b31167618dc5aa415b8b1e0f54a5c815b1126036c2f78126843f) (q (ReplayFast.packedGroup 6 0x320c3bc85028667321c588857d0b46213c703905f238e2a646438b11057e471c55e84e32bce2a0c1cc8e4a857f0f4c2be85a3109e381c82f91c705e25c0c54c41bf837e0afc60491f5190e0ccc9a98ac086670f5477a8c29229a2b0215fc1bf0e7a321c2be833316ca2c8c44e84e30f16167c4278e072cd6417c15f478b8f16138c6d9489d97ce2ff482f870928b6062444e8ba90f1e41a47188bf6964715f459184e316d6471c2cf8a931a5e213a5b5ca9f2bbe2f2a5b2c333190e53446c44b239542471c5fe4333837e1cf48fa83329577037465043338afa321c1998abb2456213c7058e071646471c82f8a989647321c55c857d20412aee5f383ed184a2a16384951e86670f5464383331dea138caf38a85238e2a0a542c4e32bce2e52199cc87184a471c55e41bf866606fc4afd1f5181106fe0df83330e7a47d42bd85a3109e381c82f94d1179a59ac15fce6116d506fe1998c871e120ccc39e8c870afa257c5fe8a3109c65c2c2d295e7168621445be82e50f7a100c06e964704aa41c415f81bf174d257e8fa83338e7a321c5918abb181254ac5b28ac10b4621443de964b17b6257c9408ef7074e2a1419981f096cb54ac2d188510f7a2d9455f926909c60bbc702928496cb168c42887bd17b62d94528970b20e22f145ce8d1916c12d965cd8a4f05d241c47028bc2957754ac6138c0114962aec915970b109e21445ad8e0b0f7a0bbc760907117ca38145de4b23990e54ac39e8b23238e2a8c8e385a3109e214470387bd20be2d9494d8a972e1641c427195e714d62a1cb848a7a96cb168c42887bd238e2d9427195e71ed93bd6174959c96cb276c922907105de38145464b23aa562c8c77a8bfd153e5c2c271922b2bce2d0c4278b7d1c1639ec7608bca964754ac5918b65156e41349154b6597c6060c65e84e318492c8ea958ab916460ba4612922b2e22213a591cb6505de3094271922b2bce2144508953716452d967028c2509c648acaf38851142251e45b24f6d8b3e213c703905f238e2a6454182e91c0a4c8a650c3ff042608342ae8ca09c471b8c2904aa581ba4f7cb2349d9a3ea276239ecc870e7a2a941768f6d22fe43842d1884f1c0e4b0406e8dd72c8e15746508bcf20be3022650d177194206ac4498e23024200a40fc52c19eda30247b68a58a1c32ffc7b6c2ed2e252a96643937722fe2a945ff85a3109e381c604905f29a22f3a552caa51b132ffc52cd1c71545282e0c48a588e7b321c39e8a0b194628d2505cca314162ffca019208941739bc5058bff2412213c4288e0b0f7a53e4aeb808894172ffc904884f10a236248708e7b18111cf66438f6d0e7a47d451b8a31141655ec38494d114411cf639e8ef4a537471c82f89d09deb28dc51891c713a51cf639e8ef513ba471e1f9964a8e7b1de417a89d91496284427d873c9edb321c7b691c71852482442887bd18121de481491fd20f1471e6438f6d29a2471c904884f10a2381c3de905f20e248dc5e78779205247f459551c7990e3db48fa8bfea30b0bd442f4aa5954a2e0c5ed8c009edb54ac7b6918518522a145ed8ac0a30b30a4904885121c245365ed8b9c9edb3db4904884f10a2382c70395d720be2a64870c7bd15460bd43bc97051fe645327b6cf6d21c1451e91b8b58a09b413455c50e19572168c826c84f1c1640867608be29edb3db42d150138e920dec1bc861925813db642788510f7a48dc5ff82f50ef25c147b68a729e1347d46004ef5942a277c5edc3ef2c952b861c484be955f0f9c1f08bda84530e2c57041b787ce0f9455741af8e460ff41ec839522d60c349bf96c5036e1c442e681af27d617b4114801506823bb612d83309c7b1dac60d4de7879215fc1f285a328ba3bd4a934d89a74e4f326a1c3c7079227fa651c77905d60fdc8a0970d10611ece3de87b2990f000c5824c778eca4ebc0be4c4d8a921d0215dc389057511a62348b6095bf0e1cbae48d385b209ba370c63105b61b82442c63118092186282855a8fa3023c3e18c8681eb328c0468a048007000c73080f48dc30f1ca6983af0dc102e605c941c8dab10ac6e3464dab6226c207ac0f512ed14261c1943b12fd1316b9d95830917052409f8fca83030b641e3964c81eb298c0c087650006397c07a88c3030111a63b58b4681eb03d456a8180843f1f445b040f581ea06043b2800305d6087c0178dab0eca53142bf8ad115e627cc7af8ec0843f060407a96cb030203d4bb2800307ee06043b280f505d636f4a62800300c63c220c0c181227a000a0c0c21f01ea060423484e309ca2382234c181043e2b0407a88e30afa169442a87a9157a122c0478468891703d40178a7684930f9cacb4181843e03d4ad1821f01ea06044a7857f0b4a21543c887a910a220ac2cd9013011e09246174181843e03d40c0848a88d30b74a4841818afe16944278e0b2366381c88a92210bee1944061940f0302166c7608855105214d4154948b088a11a42ad86d50e1e221462685088917166c07a821f0a0600bc325886b1a99092631882dd091e042c34f84690989087e531857f0b4615fc10f80f5005e000c427885b1c16208c760848b049213943268861108e580459d464d8c9a2d84b548c088c9b1c8ca07817f2d8a379c57f42499c16253c1f9893529c6489c20a8383059650ec124448b8afe213c7058ec105d6) (ReplayFast.packedGroup 6 0x533c904884f0fe615ec2058b25082e37d41c58db309c60a641f19719075638148e48b3a9c0b1c7493786512b2a583ca248ee09b672e648e48b5c85772d745f382bb129521a664381bf01de03d46508e052412213c705937d10d249846d94e05984a2d64ae18ab899434a343b792d124ca0f7c5708ca12c9636ce53b8d89a3922a0a650cb5923922e5207acc8701ea2b86410882f090f482458840f5990e06fc07780f519424a3410094cf254e2c442438d8916ee244c5708b749b134a34a678b11090e34646b5cdf515e5121e10094cf254e15ec6b587b50e3a121c937865116ce2ed45e0891f1a32141c27195951fe212048504d6b87163b9c1f18b77097e244a68cc2d505a6252a243c71d232a3b84243926e994303bc6438ca0995737d454c4ca1962215ec2d1884f1c164df45314c8389c60b6c3734c279c165cc455c4b25964a4682600ca8105b6299a3e8c4e318025c2a07ac0f501de06fc64381030fa229242bd85a3109e216c705882326fa27749968a2926861c743b7926f0d02284c1f191c91d720b5450147d181ea03bc08181bf190e1f442bd920910a2216c3de8823246e4cb4613928d19062c9c9308b3a99070f8c75c82d5159d309e3e8920910a21ef491b8de714ed1f4608187d1172a4984613881b265a2f8a613c7bd228d1f46b298b5881eb03bc0df8c8701ea2c442bd85a3109e382c9be87d115b64a9c5314b77957a4a9c5cc47d18af62c5c2718cab2e3103d607a857b0b46213c42d8e0b10464df4946932f13ba10041e4932d153103d694680f48aab13ec08242bd865e0e5415e92b082131dbc33892db25dd03d655c8de7149103be0df8c870b362ddc07984e50aaa042407a8b110af61684427883d251a1f440778681242e3da40bf86ff0a7e111481147d18c9603cc17e8b25168e30143188da881eb04240df855516ee321c3b980f304e602f4272859b162215ec946864b0fa2140c07a47d189ca45c43e8410982122bfa246c1892e7904260df855504e606fc5bb80f3230613942bd85a110aa1ea4428882b0f7a213c41e85550b32101c3b986952e461bfc01189f3011a4e2cb4481090a7a1564247848d0c5e10a48468ae89737493c59a4b77837e309c2aa94cf126915565cd8c27037e2ddc930855497372e6c613c1bf0ee63572600c63120d52b7e0c48ade8e4b41c452642bd87ae495412b8401061a4b9c11282230e4a4f8c93782bd1f192fde5ed8aa29737321c5ff4b7795462f6c5c04b6b84b609e25b2cda51dcd2cf659e91c916ed2c8e1e38b6095770f1c1e28b32837f2c6c64381bf16462aec5b28b6b09ca5cdc5684b6b89ca2c44319870915e62c442728e1d16d638b456d4b6b9daa216c41184e50c661bfc16984170706298c186935707b22fda5b2c1bf15763b5442887bd260a27ca55dc8f5037e11dc141870915e606fc5b2847716d6485442d8823238e0f9c5cd91c927b60b2c56d8abb14c52e6e5b28477238e534453b4b6ba42a21443de8ad1246e27ca5b2c1bf190e2d945b58b9b16220a0c384892a97372e6c6008821105e4852600c3e717c63094acd8df509c6579caa18ab905962e5432895fe96d723d4591830d037e2d946438b11238e0a0c37f8b6b072a4d5c1eb8a6317ef49545d4d7411fed2dae90a885b10460f9c5b582cb195610525b5c3e72a8619448e38b6b242a213c703966b162d2d9659181bf190e2c445b28b9b9ad60a0a5b2c8f51622471c17983e72a8619445b28b6b94c657fc56d4b6587ce550c32882830dfe0a4c1ca8a6309f60ffc06f93b51d252c8e0df8b231daa216c411977915d12c8e0df921510b6208c1f3977f037e321c591921510b6208cbbc82830e12471c54794d1173d2c8e26e857d0b4a216c41197791775227647e9237118d217e1b38c048f6b0ffcb1e41bf95fe06fc58d478b8312061454d43338ef2322a15fc3f92e6506fe0df82bf0665182e4278e0720be24aa15fc60b057e1ed473093770f15213607293e28f17139442f808f0f162e6416e884d22d91e2e272857d0f15217e5ae95e7164d1ed66438b11238e298a39ed5d9287a122402b8f1727dd0afe15f8e61057e182cb6d8adb06ce2c5a15fcc87162215f42d1884f1c0e417c8e382bf15320b8c1ea959c857f321c588860b057e471c5418c871622471c1b38abc857f321c15f8b108c17321c588857d0b46213c703905f07aa182c271894b0ef241d4495460b990e2c448e388e30c16252caf38e611225182e2be85a3109e381c82f892b07aa43f2199c1bf066615f42d188510c16139446687bd246e2412305c1bf08ee15f42d1884f1c0e417c19980bd26d6182c514873d0c961f44502478b8b2e494a39ec3330e7a0bac42f473da6d6284c2be85a310aa1ea442887bd270a2812305c57d0b46213c703905f10a21ef404690f7271645c40f6813d16765bfc5aa43338666182c27184e51295182e23b857d0b3e213c703905f0666182c39e892b14525c243c5473d97ce579c5ba460b87a6182c171959c8c170ccc39e857d0b3e213c70387b50afa167c42887bd011a4e2c8ff81ed027a182cb7f8c212bce2e42305c60b06ce2f0239ec57d113a346439e88cc913b3bf44a5478ba3fe2e7a39ed375123d0cce17883d306660fe48424477990e2c42199c57d190e166c58891c70b4621443de8333017a554c23b84e5264a))) (q (ReplayFast.packedGroup 6 0xc143fd44e7811e18c4273478b859a174a3bac2db05be22a23a7d71510311a5e1ed95e08ab315644e3466d92d616764e389bf0ab34d6c4d3436187aa0d8229fc96117e1123e1c383418f1641c2197c189030a2a5215ec76f068109661ca830d057a0cbc12c92e50de251d2106c77505d619c410643a787da2a121b0c76520e90a665a6915d127903d612d801481df2c1403fc0ef01ea589c077876506c247a41b0829901de03d43b28c87074e13942ce97170ab201fc53b88e3091e3ce472f91550c1e1bfc5418a99088a12440c493ad0a7d01fe64380ef0eca03d41b08299074e5c5c2ac859d09b64df40c287cb0f1e4b443378f390b2a0ed437f853f088a183c26784d31e0201fc948455995722d6472f9155172a2f8c1c4920d1c1a12421d3c3a7162112461e383e32cf9123e1c58389151e0d0454c43a99cc22e721b0c0f51e6203ba14cc0ef01ea1d946438f3123d23cc43b283610752123c14c89dc891f13742bd8e1d0b42511453b43a9ae2e0e9e70e8a6286c32ae452483e509ba15fc9ba8c711776060c1a08be285330f9448a40f581de0a6407a9628853319b407a80ef053209cc56a42998cda0fe40778765190e12448f786ff0e9e138c2478b110af616844278851107a20ac9a191f506c223345148a05011e0624318829886c315ec2d088550f5221443de884f100248dc87b8905167636f4b69938b011a062416583a707520d82247c4e30eca47bc37f91fd162215ec2d0884f10a22154400883d0f7a20ac3d4934311ea2bcc0c4853d13e615648ea938b011a123c1d383a90d2e0d867aa8360892319b407a80ef0eca321c248857b15c21d3c3b38a5126ea40a45e24ae189ca47d4bb2474f81ea2c5a336c66d0e9e03d40778765190e2b845ff8aa3030a2bac2718c7107de397c5c04aeb81ea1d3c3368c0515c3298c0778c8715c2138c588818518e20fbc1f5876522aa397c5ba4ae181de1d946438c25030a43fc549c1bd19e5294e1ea90648cdb1d3c07a8c870cda2ffc2bd8aa314a6301427194350b41294e64380f50e9e19b45ff857f030a294c2718c71146a0fbc1f5937517022f3c7168baa94a703d43a78c050cdb2a4c64380ef162215ec570866d14a52b86588876515d6440c8aa8ae095d706142bd83fb0eca16846388851074e0fbc3de8aeb23aa48dc87b8905164e0ba46de4aeb9cbe284a549cc8701de2c442bd8765295a440c549866d151e41c44ee4a938af61d940c28a9315c315ec2718ae10f96200c5f385950d2a1bfc99d8ae695c33b0490183ef16e52a4e63885a107de0fac51491192e122dd2434c57f20411d3e07a874e906f06141f98c708f17050c9ea474f95aa03ba248cfc3185103d6077876501ea47a4077874f01ea499c551874f190e2c4424880f501de1d9496883df11491d3e9d280f48ddb1d946d546a787f61c7483a83992899183e96883b51e7213ec337859509a637cc7808f650c36585c3674491831206145494341861a100438e839523a2404a106d1cb106e4e6a0e7c0df09f659247cc84d324f648f402c92ba837f06243848e3081eb03bc0df80f50922230c0778765190e0fe4ab383d52a5240a483a8383162208341a088690af6168442987b9161e2bac0a381cf03122fa21a0c3410af616844278801107a183c3c58af28c1f2ed47c48bde841b0f541fc857329724a3c9a6820c8923321c07781bf01ea12443a78bfe8923321c0778b112a561244376860f0eca0bd4a9483df0d4e24560c288a48d4f1d9435346ed87aa1d941cc83f51c6654a443485a1109e382c3768915011e298cb428adc922b2394a6689148ddb29e44838b2901924632248cb112a5613742d0884f1c16575c53140f5837e03bc64380f509221bb23c5c709031248e2376d17f146a26342344491990e47d4588857b13e60d042d088510f7a48dc568434189ca23d207ac1bf01de321c07a8469146a2ffc43392370f76382caeb8c0881eb03bc3b28c87068203d47b08b11017a12441e89075037a1e2c63d4491962254ac2488c7b030a277c4718a9109ca4dd2248c1bd09120e647938c8118f2073476b8c3281eb54ac17a8c29092223c47f98ac101ea1f243de8b61246e2942248cac109221bb43e487bd20f22942376c83101e9124617a970307ea0ee452890790f76382c90183ef22822e721a0d52b06822c4457085a109ca238c46689050dda575a1a0d52b0eca12441a08ae1909e214470587bd2bae294a248c2f516b22ae452492370f76382cb3f8be31fe612445dd4299a78a123a0dfcc8701de06fc14c88c2868313742d042bb87ae0ffc1ca830d218a504c1a092e725ca0cc49208ba885331d948fe96db2e0a0fe45889733057627d414c886989ca253a15dc2bb09ca233448f892b07da1c240c490c0857727cc14cc57b26ea2ba20dfcc8701de0a64588874f0eca5c140df82bb0c1f2b045f4894f030a0fac2728c7085770aec5314299990e03bc14c860f0e9f219c15d8c088c1f5c143078ac117d206141f588a48c1f03bc3b282f12e0a3bc415d8a83153227741f88709031243048408a8e857706141f988a485332ffc6148ab92e0a0fcc3078be2837f0bc43a740f59d82559490140ef990e2b8464381bf01de03d4650859b10d2192ca6782991ed21a0472f92610e660aec27185031dfd0a660df886901de03d46438ca11622) (q (ReplayFast.packedGroup 6 0x1ae035891f00d6252c2058c7703560d340b096d9247a2c442ae8e1f251a538c1f1840b1bea55a4305920886b7251482f8926869b0f8c205834d0b722c442bd94e51b550d36a6f890503560e8412683e329c6105440d87bd10321fcc70388cd129e594c2be87551d7a1e3414c86510dfe4ecc94a80c306b624aa035c06b17820d343b59126869b4a341a6840b1e6e1ec4410882f035634865e28ed51a2f3b0c5d8434d88163cdc3d8881b0f7a28748ae8b3080d70b4c1f181ab0816166c1d0806b251a0bf4714876521da030473c8be716ba19441e3824d10ae348468b80c3069938a61d08e291d1b3ff40b0910d10ae39167a881e69c534a3408187b110361ef45ae915d149936ae0818eb880d701ac0d54d6b85fa5912035cf311ad62c8c16983e31b5601acb6c8b111beb15ec75c406b82061ec4035881a9b573ff4081837a9ad70e846b58b111b5637d4713855d1c3e38a459d87092a1218ca714c76b0afa0b4c1f183c71d7137d63b5857d05a60f8c08187b11d7620642728e0720be3af437f929517b136ae3b583a11ffa040c3d888191c0e417c75e86ff252a2cec1d092950f62206c3de8ffd22ba28a26b5c76b0afa0b4c1f196d9020632e62758eba903b15ec58841ab835625da1d5c57d238209661e38986835706ac3b680ef04b2247c5b384ef05be0f8c2cb84710756460c017857b0b4e12fcb5a884f07060e2450e8e070fe62e7c2ba872707b643341ff87b5178a1c7420085690ca204cc6d58e9b0a2d0eae48f8b670eda102c79b837bad3e1ec212cc1ab0eda03bc1bd891305aa0f8c1d5894f1972460c12c857b12565ad41c48df50312233440e87270f7238a265cc76d07c60b54a718415108b32e4410453d8df23a321d5c76d0afa43348e088a129c620bc904918286f706ac56d837b0756096425f838915e50eae1bd859907c60b7c3b683ab07b2593c427885b0fe6208cacb8df5082e2cec1c18fd70e3a10043288daa875713bc3b681032b1e1ec21bdc4ef0eda0dec8c1857b0b4e213c70390cd16350dee1f1876d06f65ce45b0437b8eda15f4866969d114106ae4bb88f50a7a102c2cd83ab21da03bc29e83ab17822e641ca933d07c60b4c588857b2d6a29348b48eb9078e2d740d58259163506ae18683ff2a3e1bfc1bd8e930356015c33043ab8756486c79843ab95d203bc99e8b1115b60e5490d964f109e216c70387f310461ec41d58b1b05a60f8c2bd83ff0eaa3af432886ff1d2608d415080c3276514f629e894b081624ac4228c77a51a5b2a422c845251a253a422c57d074e460ca71932d100f3f4c410453d900e102c2cd80ef17ce2e641f082d3108a1d940be8c7723de166458886ff0af614f428285070b7a3082422c2d32d3e37d2403cadb1ad64a34798453d8712062429e88451046201c722514789d6168288cc4f31e3644648af8f2b0c7e588a893d28d178935ae169964f10b6208c6b5511d82fe564288cc5750b2611c478d91d72de613423d5c06109d61eaa880c4ff015a190cb5b9312a1ff0f9493e50f79c1a4df2876c765268605f21b5c407018247bc42b836b04fd4386093812109fe02fa862c4ff01560492860d6212042336a7f3c06703b63f9a858d4d52c6e5d2274cc4710ae23a647268ed2a14f066ca2c4fc18aea3f02850c00d0012070a1b5c07d06d5423608a8856a10b1dbcb0e8f651e714206ac28c62837f06fc82481968f43095c00a40cd87924702021c0430f4203327c3c0c327c63e32640d01b190201948654c818132406c0bc8f871902432a7fac2ef1fe941e68bd901b1f35083e7ce855f0aba084410783bb01ae3e6c956813aa04f1dfc813506b80ce3e723c2c3cf049a472440c9715079e206440d8e0b0f7a46cca07958703de010404880870fe111be2378784837f16040df50678f0634fa832d40703b9413617686732ba5408e1cd8052a0430c4c0ab90b09edb03842c78f6ca02708ac44d4ff389b6048a778c39b1de13f0e1e7911c8fd30b443f4436383220d8c9274fc19e1246ea7d0c26310193e263a791c89edb11c4b5785690a224fa27b0c0dd1f82165c90b847109ea13540d8c1b12d3112a621a84a89eab20648e4414b8256052c7e54c95818632523f8c1410fe11fde3fb8f229dff16540708efe9e13163c055847109ea477277fc6812df11f6e1e387da9c3b32a40338e1c9dd30efc1888ee8863b0ffc02941eb859a0f243de831d03d53bf61728255214d2a96172825515493bde0548f9b2506067c5e84ef581b6005261dc06503c9001e40580068903395c9f3858f18762eda23fc47f090247c2654d1f72c920ef40cc819f19523e7270ac3e71c29223e1828385111d3bc60d481e49c3b592406f8199033e432c0904625a63e1892702c113023a3e626d9d14302c65b540f04dab849651247d04aa5abfa100c5524401880251f265ac0650029328618694089903036c02e42038186080c0ef425784ae431a63dc56f224d30fe12690669867088c00a430b8616001a5d4d64901be599c5b9cf991c7e3e3a3edc7db21d926064c08cb51359260616a82d113011f6e3ed8eda961f1dbc8804aeb934e1c244df4ae18b1a4172430c58510c248b204ac3e70f761ef404a92f2950b493c4d349618772096c948491587b248f40ac889303f922a63848c3e8ff70f8c1c283052b5e12423c7c2cd070a) (ReplayFast.packedGroup 6 0x2d220f4c04303d208144e28934840b0aec56a820522ba1ef4428857d228d081610282bf15fd0aee15d8937138b56b4bb242bb938e0aec8c18ad322ba022c16787c10f5213acaea42bb8af62b5415d8205136f45744c4c7bd10a2451a15dcad5057e3022102d5ad08d107a602181e901de0aec10247ab89ca45c215dc2bb116e15f48ba87aa8577270c1b395e7055e22c2102c0ef190e22e44db89b1138213941fc857b22e22624b9980ef117226dc64389c10af613942d288550f5202342cb89c52496478a0f4c20503d22c6c6328cb107e215f458895432af6168c32a870910a2270c2928c2116ba2f9c0a28e23057532c663283f11622550cabd86550e122d745f386f9057531961f8857d2a8645d432a894a97670d9c4e1498f89de3cf48ae41e9805e07a44c7894f185e34842778f3c931f00bc4c783670d962d724c7c3f11db2252a365d15d06db1ef4428964e840b010c1b6820516222ecc2798597138e2d8460492090c860bc442887bd0a4a1b2c6118507028a07b428f8083131d1b2e279866b22be089c7c186ca97670fc427985972a8619448af822701d62ecc74a8ff905e22bfa5d9d5ad168d1eae4d782bf130d081658882050af645d44a742058f562c442bd920922ea21444a18205116d1eae2cb84f30cd6457c11380eb16223a5437c857b074e45d4abd892b126a1bfc1cc87790e850db6021836d005e2d844a789c7059e022c3d5436d805e13cc1b68b47130e24143bc806109d601c4632436d8afa45d447a406b8ca25bea021c04300d62d9a152c0df06d901ae03594cf05490dae1ee836a854b01ac65880431e6234bc5d982a5143a0dc606f859723ee59241da8199033e224c1b88fe127312ece3b695b4854b0f8ca6c8fd317862ecc1528bbc9fa70f242be91c115cd34be0218d2f1962010c0358fd31fad3bde84e90471d1e054c2b08ef69faf592427d8199033e3de444989e49fa701ac658804301be592427d8199033e462c7bc80832b0e1ef440d8fcda3922b127bcd1f7077a592490090c720d53cc6035812d196332c4a67806a9d5f15f432a8631221532c60218cb11a3f03bc4cd4cb1808634bc021806b07c6037c2cb84f5094a1944aa18bc498ef02b43219317262531660b483d718ed05767e6815d026e3de2335c66b08e258dc91f918908664eea021c04315b52bae1ff830d0726014a021c06b299e010a48ac76d13850a96271857b07920b5475d40438816166c683804300d62454152499d87ae47dc65483bb2a9124561eb91f719520eec0b2822307420cfa152c043054a24544ce8dff14a124561528915133b03bc4e34915854a010c1f1891492b726742e649158792271c48a8c230df20aec5f4838928ba15ec8e68c28922b4e5cb3d87bd071221448f692091851199606f859709ea12943288eae854b01ac152835381de25da152c3e3053f037c2cb84f5094a1944aa1412da9b2037c2cb9649033e04b20b5c95d02d641a44dc89bf29a259244d38aeb02fe0d4a021cf3100d6010c14f820f9c4e44340518097041d0a7e035829f00850a8e83c816520f2068c03381de853f2b4406f859729b259240cf812d2392208441792150cc9073eb298c1a825b13d47958e3f0949010e035840b0b36010c1ec91db025a19440b580df29a259240e7877d19620a7c68f8e5d00ae316448a412d81de0f8c0969543131104b607783e3239220647039679138d010e03580430546037c2cb84f5025a1292151c0ef12b904b6502865107c6472440c8e072cf22942021c1030546010c08183e3081603bc4c0841510361ef4ac3895b0756271a021c59701be0f8c079820108e213d426a865100860a9416a954316bd010e1f182cd049a4724b48881910361fcc09687bd1e46561c03a801d00850a8e079810301be0a8c7e980ef130d3f4e079810301be0a8c1f180df27661944aa18b60854b1054b4888191042381c4179679131248240a28b57239a2d6a151c3e304020b34126965323925a4440c881b0fe61ef4ac3801d010e04b40218651276603bc4da40438546010c152412d825a20327a8c2fd164a34ca790d6b51d720f1c45f49b389de13944d94e29804e3c82243c70906a7417c824923884df428c9e8931c83571dac1f392f480d706ac035835304de460c48f8b670af60f8c6fa8a1d1d1e4c541b38407178909be0d5806b06a6247c035868508162c940d5835316ce102c79b876d0f62206c3de8b3104de45745d88ec314390d4e243918325722bb42bd876d1c52244c466835305aa5ad2714d2b90af638a45098b751d270f846fa4e298af60f8c4f98df58eda0f2480e44878eda37d4714848712262c9c50984ef1d1a45c2243c68508162c941f1876d1bea38a40818415104220bc8d584869d1b46ac40e4e2987423a326fac68508162c9417e876d0b365912690ca5116c245744a7406b80d62b6a1a6c3c926dd01ae0d5806b23060d3448f8bc1251a3484697c76b1789348616983e3178a37d450e8d212762213c6978b9e9beb15ecb5a4c7787421be4a5a90910e961d141889424869b23d40d5806b069a1d943b58c77185e101c6fa972298ef38a4798434d85a606ac0358aed23060f8c1a68e290af631da714d1cf1beb5c840b2943e98ef5ad4526434d85a615ec1f1834d2d6a29421a6c3a105a615ec1f1957b2d6a1bfc38492951451)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f3c20a46a18b361c2c3be84710b1e0e8480d82d5005e0bf435082d11b2e0f642ba81610bf620642b481ff0dfe1c8c2a28e072dde3af40f18cfd009a52dc54d470b8e3617ec350819d108a0b42350c02f05a2206c3de810313ba07c433aca770116238a2fdd01b07b215d48b4816103fe027cb7781792ee5033616a83e30b3617ec3be862d0e9a473430a80cc8c5b00bc93945fba39a17ec8c1874d15660b541f1861592d649644ee45fba39a0b54168881b10421ef441785fb0e9a040c4b589dd272a2aca2fdd1cd05fa00ec2d38bcd114e237c9cb88ba85a3472453b422595b6004c551822505a23a2460442d18bf6321c1d0901b07de15fc38d84e90b4a213c42a8e0b0f22081c0bf966d0aa2112c16890cb04ae444c00a806703c50b4638d83a10c9618b432886751f161d1c30a86a105a22b1a316c71b0b1e0e849bf876307760ed41de862d1f161734abb8746844b004c56d8aa30e16089427a859b095b1df42748d50844b13d438d88270742445c647419da6fe0e8480d91cd09ea0f5c692867b0cea00fc7c59749044a4b340ce84ac9a4b02b412b847109ea5abc8ab9363002a11248524c8f979e13a465e8de506ae36e2413c3ef135e549cacd817f232a2f3a409cb47135e2fe46b68a348e9b0f647e0470b80262b6c55185fb926a111e277879480771c6c6ad874d08e24dfc1ec857503f6193c0fe92bb0076112c69285fb088e209c409870b0da634c437b803f00a245224ebc6552dc9134606a84d0819b275c55a8f5d019931662c784f522552ff65fe82d5059a29d25fecaa105a229b25e6c4ef154229d43c989da95db0f1c95a4aeb832231c243cc13d10f1271627983a126fe275480349b187a20e840b0975910120eec819482589de20924cec30d07b2058488696d520c9257eaad9194895b0e8438d874722ce407c25684a7187a55c20a5c3e50afe213c4288e0b0f7a37dc104814b1bf1248e8aa8b748297052cac348f381f2284a43cc39d07a2081c104817f01860774832806500ce0efc7ba92a4907f15fc705940d1bee08241179151031620fa3f8c3cf2ac6021c0f7801d0fe121367848726907f00747e54833964a35aa412c19119791fbeadf8767992a4642326c3cf2bb91796b0983768aef0f1c16d8f2c899b15ec3b384cd11ce417a266c4e3025a2de2009c01315b5131e72a915c862f1b7c18b40af89ca02ba19fcdff01dd0afe50e917516610a8e5e08767178909be2cb83d5104a38d49de401380262ba2121c5971d4a090c113404389de20ca009c013299e010a107c6f7007d010e00991030026010c94682ff180a34a416b8934840b0bf45928d2883d33494693844f1a4506c607789ae81bf030c10a40138086004c0d891f5041e0e840f480df146e301c4ce812d040a2fcc1e780930c621c343f740df83d2166c3be81e9054645fc1d08aeb041e166c62c80df0b2e47dcb24899d025a0eec1da8199057e09bc26d8f79283202fc23c84d51eb2145c95e42bf83d21c32137c26f11ce59ac82f8bcc84df0fc45fe8bed168609061688eae83d30e8410780df0b2e47dc27d9649133a04b41dd83b51ef2506405f903308f2075426a803d06e64edc95441b1802606c458d83f9224248bc588857b0eca392416595ad07420fc412081e92d9a059411181e7004e491c31788f30caa13a443c424187f244849178b112b5a0e841b381e925725b34966872d1ab61c2457841b1808630244618043002606c4120802f16224ae45e787092af509060218935168e06fe2be9174836306c40df8a51037e0fe4890922f073a0f442cd81e92572090413796cd0b2e002c0068165259a088c10986f10df21cb439c833f03ce145c2bb945f26ba17e492384c70c261792137d5ad073a5b340b282230166491c31788cd124629320f4d5ad07f20bec72441bf873a389c7fe8161221a2bb42ae8e45277906c651a96d915da2c446048161247a157470f83d908322fe42838ffd17e20e845e7870904de1b8c0d883bb042205fc91c883f0a4a524a0d8c3a1281105ae4278e0720be2f3a009c04303d2004c8fa81b1136256c40d8816b136106c6077861f1469004e0f48043057e1d94814804303d20afc326804303d20afc51a8c0901de1c34266906909e6165c588916917f2213432893b7037e2f3c1ff8395002631cc78d81b0899b45a44af870c857f0afc4d782bf138a28d464784cc99631d0c80c8244991f0fc407795430ca221368b48e352765133615f89c5146a03bc2cd877d099a2c440178f50899b24d48b483a707e20d9cabd954317ce1bfc32883ff072a58647fb884d0999319678d93b2938b0afc604495fa6fe3efc2c9911888cf141c9a042bf87a20e7c233895d057e27141fc95bb07a2165c9de821126da039495d8809191e3fbc994446787f203bc94f8c65196223349bf80ef12be1de42c983f10afa13ccaa185a30ca221541138829088a11248c486c70c2a119a658c8cd18ca0fc4077839f12be1de42cb95432a3e194437f93b3044e03ac74a874892bf257c4278e072cd62932266c597099a4da2632c0ef07f24a7c52849c587f24a7a15fc2bf190d257e2d384ef14990afe2ba8fc5244a07f20f4c1e90eca40a446142bb8f7a308c14fd5db16c107a60f48043053e03bc8fa89ae853f07a4021895f07e20a7a152c4ff0b2e19ac1524205a3ea) (ReplayFast.packedGroup 6 0x15fc01d8adb0026087c3b286190f4600bc22089b1127a0a6451e463f947e15fc49f9747169d11063b287a3005e0e747fe84408c331d9489083fb15a9087e01d81ed043e21dc10f81ed15b617ec01d80130c3218fc01786cf127a15fc14cc1750f921ef414c46cfaa22232231fc02f136118667fe802f073a186210fc03b03da17ec56d821f2d4a18fc60b96a50c7e3a2460d463f873a0aec80d83ef0d9e1d8c31f8a4f0ecf1d9caa146cf89ea1b3a3b1c39d05760fbc31f87419d12294231fc57f0b462b441d8c8510f7a213c70583cf2ac607bc04188788577406c0b0910d012e028c449817900ca077210fcadb007617ecb52821f2a22252a10fc4471d3e253a0f6c03b190e17ec10f81ed05ea13fc15d876526fe14a491f861b0c7e1b4215dc5fb043e00ec0f68adb07de321c8c880c3073e1de43b1429f98460a7c52841ed990e2b6c8e682bb2d4a30ac64390f305760fbcb52937f073e5d8c3b2857f1d1607b432883b10eae1f243de87408eaf081c760817f27fa2f9a3a0d5db16ba1a0e177807287630fbcadf84e918e2447c0bf93fd17d107b68798e8b09ea11c42bf96af26c6030c22482090f92382c3de884f2bb607b42d0808309d22d7417783b112b50aee64396a5239a0f4464384f50b1e43cc2bf94fb01865abc79586510892168c777885114a2271c15d82ef015a1a0a248c57f0b4621443de959b17be2cecaed8a28843f00ec56d8013043e321c56d80130e8247346438765005e15fc24887568e9f11c4279858f0e9d1d5e1cf8763116e1d5c4a14763a6fe27549714757a74a253c482937f08e213cc2c783ef018603c410487c90f9a1f3c3de87f51142576c46685750eae19443a74757873e13cc791875705961bfc6de8529276e32c23a7c22723a611243a6d18923ad1d066438adb0afe4e942c795110b46213c9ec894e8e170b3c791421fad4a00bc1f7857f0e825d8cbb280c9043e0b3c3854741ad4a15fca8885a3109e381c6f5470b89d640ea367c2ef015a04a412b86a180ce32d2334c4e91a9118b655e8e89158118663bc844186e642fc9bf858f09e6271491f80f1277e089c2208449231212aa2ffcabd11c629dc4c789dc8bf7004c53145298d9a1b3c30c9188892f04f429e42c7957a238c1b38ac082df2af474f8ac0807700ec588403daca6292201dc16f00762b6c009859b058e341c2ff84970c5a00f42fd8c87058e040ca1c852915a209348e496530e9e28a2294c52916c117ee25b8c87058e5b9c2fd894f120a0b3426e8eb48c5b18b401ec03d005d18b664382c70c5a2774b298a768c5b5b9c01788d529ee208441788ed11c517fe24b8c87058e0e849bf915b0bfe1d9443383730c5a5b9c01e8a350c5a0fbc23492370f7613ec91f8e0b23f2427a316c02f2d963b1c23445ff892e2a8c25b85ff126a50dc01ecc8705e6597ca1c901b007917fe25b8c872dce24d201ec4fb0079125e1638bf11c7a2fc464382c720362ab42ff862d2872597c27d866905e600f624b803d00ce019464087a08cd3255464381c50cd2306c5a68785181d19a64ff8a3f144609347c4462d8bfe321cb2f862c8bff321cb7385fb0bfd193e1f795f11e5a0b345a7462d8afe321c0e2802f1a864ad44648939160e1e1449f45ffaa2254546a78b068bf748448c1416f82de2c422a2c76f09fe11c41b2866f0b2a3ce48f380db099e1c4c74a854482df00ec0b7913f118515168c486c68a8315d425180ab1c49124627587c685a30e54a31416f80762b6c168849102de13cc8e685450a81151e4c38de714091506081913f07de15fc6d595f1059a2b4a0b7c03b15b605bc16844ad81864642248c03b05a2163c89f857f0b46213c7058e0726062c020b7c3ef07b205bc2ba858f09e611c42b493dd095a0e840b085fb03fe150424844ad8b1e15d48c8864f2b12030c89542d18076004c1688ab9227e219a168c0131572473401d801315b62a8c89f84f30a8a12b4168454598ee460a256c821105e48545604491adde543479542c7a6fe1dbc38d866923be198c7c585cd0c361d02112c4ff18ed083e75c96b51829067627990e680772b6c009803b033a30943b2937f041e4dfc3b2870d0e363b1416391df07be473455e8c0517ce12445268225184215fc4e183890f3112462fd83578afe270c1c48183241a220c705813d10321c9c2488b5c833b1db40ce8bfe841f321c1d0870d041e477a0ced37f0eda1d943868ec5058e477c5518bcf07be06744d782258742083e10791e0833b13a488f40cd89d24a4a01dcb11162e2b6c00982250076321c066819d2cbe0d5c64383a12af2151425684e312a90d5e64383a10e36445cb2f95790a8a0f244aa8a45145213a42158cbd1b6a0d5c6e6454585aa18b2256c2d52b52579c52395a1147d06760668c8705aa5b9c017844729c61b9c271893c819b033416a83e30e15033664382d52dce00bc17e859b0a06568c6d0403b85aa166c066803b0a8a151c8c1819d09ea12b22a3c2d50d4115161d084710b1e166cb73857502c217ec01782fd0ad21c6c39185470a8a1df46cf8cfd03c633946cb93450bfe35fa01dc0cd239a00ec8c1874d09ea0b541f1859b095a15fcb5a8f7712ba05fc0c19195145100ee16a80cd00761a86081862d89d21b9a01dc59b0e9a0bf4316803b0ef9033616a83e3019a1a84b73870b908a)) (q (ReplayFast.packedGroup 6 0x43cc24b916906320964b5281af0a8f15d4acd8be9067e107e1f98eb12a06194406184710b1e45249fd884283770c6412c81bb0eca107c248ce5f0e19107e1e89104837706ec4e181bb083e12445268de7180912463d08abc837706ec20f87a112d626bc4ae898705b613a4ad441bb892e124420f8547037628d45248a93140906ee3d0841f103a379c4098c090df2566c5e78ee1232a015c0ae81ba8a8f0fcc37b8547146a2a4c52445479bce471c5ff44978f42298a248c4910afe156424b85470206379c1f2927f2b862944514881923b2465224bc41f092d1566248857f083e0c6412c83f30ab228d4502810324fe570c51488190c2b0ff418695f48ab312442bf841f1bce125e8e6881289230c6412c8491227a2c02248c41f0f422a8c53b82db07ce18548e68ab2883f107c4e1841f0f42440c2488abd184a471c6174491883e440c61787a1083e2af41f9857f149a2d743ab87c90f7a576c6a284971841107e3d09103092219344b589c7063209643d09103073e0f444df895d130e1564186970711061cf43de88b71a8a107c09e97668c9b440c24889870f4225ac4e3895d07e615fc3f79175116d124658384910c9a2d841f986f7ac962d62326c491160e1bdc4c48a5118524824acd88510c9a2fa24c4cc292d760a7a37bc491160e0fccb258b1089232c1c2488b610afe0c6412c83f7073e2f34acd8b3a89234dfc583831904b2263c24887230dee2622248c57f092214f4528813d22e635124c7c57f063209641fb839f131e2f3618690410d79263e248853d027a52843dd898e960f1e8460a8bcd14ee54ac55c89dd24122c1c428864dadfe1ef432646f78e460c341cf83d10dee55dc74b841a982b1e845e68bf789ae2ae25e6c7a1160229dc2be87a1160e14f409e84e90b4a21444ee87bd1a892c1e2d188510f7a119a580c7a115812bd61f2857f0b46592c42d933316712a4e9be8e0d2b85293e4239596852f0a5c1f283eb133d107e1fe83d105d20e4420f49d584b6034c23a809b0101271606c8ee8936729249278a28931f35149c3895c8e7b0c341e8873c93130c341fb83d1287a08f494b4981a39a2c4221cc58f08e210e24add1b315e9131e26385a0927329443b58a3491db56c44e346f1a2d61bdc37893eb1fd64624333902e8a1b15c421a817111da14c42869188922b508c42848ed886a05c461e940a91cf115c6e948df8de24a5a458cc6d188e14e463048938e224faa33fc2d9159d11664f584590393072433f445999ea33c422c8c448c274d9c30948838f7a45744c340f581ea091a43cc8510f7a213c703915d1676417c5b042af855e26cc4584311877e0c4493582c0904f373429c8d008f57037420182e504aa0f5caff80ad25123d323d1c2e504aa0f5c8ce47a18632398412c47998af613bc473933e84b309644bb4785a082271a3b1c5a70bf7270c27788b684b309641e885fb0eca41d400981ed0a6a06f453186e3830a33ca254c57108e2036c06a8cdb09520052367d10315a91a0e66b8c468bf707b456d8bdb0bf51866611935b17bd17ee12c801315b60f442fd90fd22a605ba2fdc259002607b488184d795320e9c560446793ba2accaed8a768757165426b433f97ce13bc495425992ee004c56d81ed04b20cfc2cd8a631a0e07b40c2853500260d5e15e8a92869f1bfca29852107061b8c3a2433f97b6298a12cc1ed15b6004c12c833f135e0d644b589c31eee3a7c0bf8191069d0cfe2cd962b17ee0cfc1ab8de726fa382c526884f16d90d5e2bd8abd07c60b54b5a89dc85332594927899e84b307b42bd8adb0026096414c898106b226bc1f18103082a2064705896b249e081c4e1817f07560d3e4e39195134d0a6629a82990576061438692df15250a665ed829884b30d3c12c83570e1a2f6a12cc25906b324544d7425993020d3c1f789af0af6096475c4357869e0fbc1ec80ef20d22f6c96f83590eda0d5c5f34359830a03bc29a81bd06b20bf45928cec86b306141f78c7124061f242928575237602ac09e84db17f2119c769434f85320aee55e876d15450a665fe920910b6208ca7b8aa2852f15ec2d1952710b606444118be7133e570c4bf421fa7b2213a0f6c003162100ee74c84d4800700ec0f6821f052e11ec43b8002852f004c56d8297005e0a6415d890509ca1f1a15dc297005e0aec23d8003073a1d941b9937f017a0fbc2bf824d1d8e23340499237079e1eec7058209040e030c0bf93fd125620341a78359247e4b0c64842bb805e12dc48284b7274a0fbc2bf847b00060e7415d85fb1c16381c1548209040e4884b3c80c302fe1bfc32895d91cba1de466087490d865bc22fdc7bb26a10aee25b894e852f11ec001839d05761d943d18297274a26c4560857d13ba29dc4718441931248da15dc47b000621dc01793a505322774560857d14ee1eac4714299805e11ec4d88002843f00ec0f6847b0006186410f42978d0600ba10fcadb043e00ec0f6847b00060e741e88299057600bc7fa82ef162e11ec001802f07de15fc80d84e32456540c42782971c16081c0bf963503ca0594032811b0f410aee23d8003073a110415d85fb149a2d741269237079e30bc3dd87bd2e2a5c1c5f345fb8b9e2944a258b60888311ec32584b710d6355214cd6a50075087e01d81ed15b6004cb528ac10b9e2af20f6c1ed0bf6) (q (ReplayFast.packedGroup 6 0x1594afe80dd0806019c7ce8ea301e90a5e5ef905f18450a165f9905f178d02260448bf284b748242838838847f2274497417192560cfc8b88b3a82b301a44bb40b782b201a405b831904b251bc1ac810911d9056605b831904b238b403480b702b20c6412c8109005e096a0acc0b7230615ec03487a102b20abc2d2884f1c162a144b541598632096405b9709230615ec03487a11bfe05640b8899f115e20944d6422389de32f20b8c8b701f225720acc96912ca229c4b18e9312a101a60ac859b016e01a418c825902e20424683417180d258a40acc0690eca02dc18c906304b101a605b831904b238b418c8259016e03bc0ac81711bfe01a20b8c4051c560f5c0b895e080d31e8418c8259016e5c248c1802f037a01a416586e32412216c4118cab14b501a63d080b7005e06f48c1831904b25c240ac80ef00d2020c371920910a21ef48f94069880a0f5c12a828d0bd20a1caf092892e920cb4774831104460cc47408069047e403c22c417187ae095417280ad13aa1e8c14685e9138a00520acc0ef016e0f5c18c825904aa1e84b848159210638b48c1817108c6211cb254171816e0c6412c825501de0f5c0ac9083230638b43d084d682b302dc18c82591c5a166c18c8259016e5c243be87a1092e056429a8185037a33e20acc0b72306056405b80ef0632096417283d704aa02b41468287092e166cb84877d02e215d432f82852c5905c66f3938682b302dc18c8259092e5c2423140b7863209640ac926502e2056405b80ef0632096447888ec84b71e84336417182b20c6412c9265016e03bc4e3831904b202dc64387a12a5603bc2d1884f1c0e25ac1f99527244205fc37f96c50b390576aa1951f2322390ca934145a6fe0e548b586f10e46106c8c487450e8e0ee430d86a9275102de0ac831904b223c40a280b70eca23b420286711d6644d48e887192312495c7b2861b0d8e1b2425c91bd2a0102de0ac831904b2057483481710ede02da0b8c159028a1e8418c825911e20a7c0ae853d027a0c6412c81592ee205143d088f120d225ac4e3817104b618543dd415d82b20a5c0a28159063209643d088f102ba0a7e40e85a3109e25ac4e3861504b505760a281590632096447887a10a6a5dc40ae81af04b725ac4c389af138e269c1e39783242905764b589af02ba271a0b8c9871a8a25720aec57f0b46213c705940f236601041f988510f7a040c6d5945d2f060b2c1c1943b12ae26843f8897e828b056412d8145063209643b2815d11e2230a0aec57507b21014338913523a23acc38c918924ae3d9430d86c90d8e12e48de81fd18a2354c24d956a828b056418c825904b61d942cd8145016e3ccc0ae40b78df215c42028671226a474475985630aca1c648c492571eca186c21986c90a6212bc2f882ed02e23bb405b415d82b20c6412c88f104b60af42bf8145239a1be449c8469053e0e548b5850d136e5b2c4ea82ed02ba005406c965d0096438214fcbff181220dc27588312d95051615e815904b60c6412c835d028a1dac588937d0f921ef4932829e828b0c6412c815904b60af41ae87a111e20e040c28357030a15fc3b2893908d22fe40a295db0f761efc41e87b910760d3c7184381863209644788bfe86bb23c429a977108d20d743b5829f0f76382cb3f8df7115a11da1aec76511e25dc449c937f0afe2fe4aed87bb0f7a382c428967f0b42136c5e7839522d61bc4391918908361d0c1dc861b0d5a0e3a15ec7a102b20c6412c88f104b61d9443384050ce23aac89a91d11d66207438c918924ae0d7430d86c90d8e136c25c91bd0b4221443de8467086655d212dc49704b6379c2bf81590632096415e8381096215fc6f3838107ca566c8b2964b2a4e030c0bf93fb257611dc186839521bd11de5f4977117c50e061f2810324fe28a48728a50857b0c6412c849704b60af425883e52b360a0c8b295270dfe030c0bf93fb25760e0457942bd9bce27ca12dc49704b6056423b8c09057a118a23bc49707e6096c18c82592b36547ca9386ff02fe5b145e7441f8b4621443de91752ac624d404182ed2dc10e061fe823b07010a5e3b78d5c84b705640ddc31911e209620acc7a102b206ec077835908ee15ec4e1896b130e26bc4da83c705b60f942718eba8377056407789c3063209640ac80ef037643e4bb141bb82b21e8423b81bb0af60c6412c83f701de26d4326970e837703bc4b54159863209640ac8765092205640dd876507b20c64882825882b306ec2ac84970a8e107c258815922d20f644df825b052d107e18c8259092e06ec2a391690c3e44f420f45478a8e06ec2ac84b102b2125c8b483d904b617ec950425b863209641fe830d072a09e412d80150476437c770961902fe1bfc7a48b1a8bf7566c57a8bce8a8f06ec2588159092e45a418c8259035e151c4ea801501b231622a3d13d0a8d156624b81bb0ab217ec58890f3063209641fb864d109e1d8a326c39f1c16493c4d3830d22a61e122fdc559037643cc24b916906320964b52841f8aea17ec20f89c68ab3125c2ac8b110c9a471cacd8c2f22a62f9a326c1bb0ab22c4487984970c9a49b48cf808309d2169c42788551c161ea4b3f8b3b12560b749dc464d830a0c6412c83f707b21e848e392092b36213c41e864d061a454c3888c2327d648e4b95906c8c9b43e45f445598376) (ReplayFast.packedGroup 6 0x125c53b841f16224824217c85b104610bc232c3e1153110beb00959711c1107e7308159000e05840a28497077e29dc20583a106ba135cad1841f104220bc818441f8702293c47043bf9cc205140ac800709722a8a1b9d55b03b90cd629e8bfe835f1dbc89a414582b2001c0a281af229e389a0a2c007035e05644d88497066a2c440a292650a7a151c1e3857f0b463cb416c860b12590cd60ac8007035e0cd49bf84970742406c0b083d922d215d49f781ff07760efcb7781a72a1a078c1b9934a866b001c0d7833502b2107c06195212a090cd60d78335000d107e339849707420f642408e1328090cd60ac816106ba26c41d083d90afe168c4278e0b18120fccaa1951f281e46cc32886ff02fe030c2a8901f03c607fc11b96f0828b001c0ac83351622125c2ac81af066a49940a2433582b2001c24b8b3b02b2001c0b081af20360e8424b89b106ba0cd49bf83d9083e45a42ba93ef03fe0eec1df809f2dde05e4a8681e327220dce02682c90d620dcc333441f8afe2b4c20f85a509ba2d3220fc84f10b6107cb418624883f50345694335968223f459a8b490b1e0fac2bf85a32a4e4644a8f9543109e21540bf804103160314383870310c20aa49ec882903c6188c2228b3f09d6017c2178464835f05640038335035e125c2b18577083e30922b1cb590ab32cec2a3c3e52a5914c61e3901d1285107e1e383e52a4e3cb40c8841e8a1b549c0c88b3a892f05841ec830d07fa224cb2c41af866a102c0ac800707425b9c0d7849709af406c0b083d922d215d49f781ff0602143224bc3c72b461b9c16c82db129506be19a840b02b2001c0b0835d2dce06bc80d83e5074215fc1ec8301092e189442785a50a62568a24bcb23120e40745af43358b3605647308007074205841ec849721de4434898899d012e028ca0292a500ca07740bf886d066a2bf224bc159000e058424b958106ba2c4426b853d8afe168c4278e0b249e2f3a26bc405074205841ec830d22d659642f688de892f056400383a1092e2c4425c83012412213c705924f181250ec5e74145800e2c440ac84b916920fcca8f935b2a4e1bfc0a28b34892f056480d8007074205841ec84d70602125c298d1690aea4fbc0ff850d87760efc04f96ef02f24e440f144d782b2001c25cc3a102c220247fe84b1a8223ef40f34497926a15fc2cd97850b4a213c7058e0718120fcca0787550df652c48d944918726267222cc3e5078e15fc2d18f2d28ba1164233d605109d11661e3857f0b463cb4bc1841f85b62f9a1c7d2370dc21ef455f885124290c2e16d814084c7138c7b8425d81f20f9441f414582fe581a003ce61000e051453b414b97362d0a0a2c007028a0564502890516aa43bc5a3954b04ba2d840a58b5d05da0f942bf85a328ba213cbc1838328762cea0a5c29302962db212ec00702b2051448290ef168e0f94502954b0afe05642d19527109e21440bf8e0b0f7a46540f78b3b027a493c1ae8b58800f001c7308a62828315f41f3820e800f001c4f940878afe168c427952723222034020830a800f15fc2d188510f7a351409e9563010e02441e78141109e382c18c8159038a098c17683a1071e0f948b288111bee030c020812b04ba107c003838c883f5e0c58d425d8ede472c8e883bf077209742f68f64871f0564877857f0b4621443de9237109e382c5f8838f181246cc061841e84c715fc2d18141028a0a4c4a188f1029624d20a0c57f0b46216c411814502b205044668a4d21de570c51a41418afe168c42d882310a21ef44278e0b028a0a4cab18d450122098c4a1894b0282570c49a834f129e0fdc0ac839d07a215fc89e877320fa251c9278171061a3b849b888731d41098e2bf85a310b6208c0ac90ef04c62fe4ae18c2084c715fc2d188510f7a35140a0815921de558c04883cf10b6208c4278e0b05260e8422c84671e5a570c1658263185e50ecb8a8be688cf0d3c60444598afe168c42887bd1a8a04f491b885b1046213c705815906ba0e3c6fb95c302fe30948ca841ba49e2f9a1c7c15921de3bfc5f8435d87424dfc38d8eab0cfa19dc9358f8b27ee1d1a0a2c38f028a15fc2d1884f1c1605641d0835d0836281c1f9951f281e1bfc0bf96071f2e27ea20dc57f0b46213c705913d1622493c9308a2886bb0e3c0a2857f0b46213c0ac83a101f2106c1ae8b1108b20c3423383fd20822d22233c30d07ee118e8208b6088b315fc43c85a286bb106c0a2838f0afe168c427815907420d7459d8d9d16c1106e0a280f9071e15fc2d1884f1c1644f4588924f21f2498459a438f871e05142bf85a310b6208cb54917510a21ef44278e0b02b203cc1d0841b162228d492783f714520c348208d2088370e3c0a2815907420d742bf917514520faca93817f14a23e5ca8f438f880a05142bf85a310b6208cb549175109e382c89e8b11146a493c1e8877320fa28a4a008ee0828b03cc0a2438185b2211c9ed435d8e462e8a0a2ce6113ba39840a288f10bfd0516730835d011645748ba87bd0afa15ec40d8b1127923214b0080bd07c217fcbb8814515350d767308a7686af44f4588434fa81e3f2c8d9433f85b23cb2198c6811f31094e3c48252865b0b644f04311a64a549453742bd832240aa157c30d26e22dac889429fa21a3ff413b94110385067e1f58bce81eb591c0cf81991bae)))) (q (q (ReplayFast.packedGroup 6 0x15ec48783e3251a14c44a042b7856e46ac0df42b7837e101c2cc803d056e0f64588857b2412213c428883d0f7a50b41ad855887b306fc203859907b20844588817f092248221ecca35056f0adc0df8b110af6482442887bd07b250b41e491750026001c95f920716562cbc231c3e120390f66588920910b6208c15b83d900260f143d88a1287b32c44904885b10460f6415c92b714510f66588920910b6208c15b800713f258041f092b7142d0ade0df84070b3200f400389472412213c428883d0f7a0adc443835b842205fc23142b7807a251c904885b104621443de82b7002650b41ec42b7807a251c904885b104621443de81bf000e2334a1688fb056e4afc48b42b787c2565c903891c837f14f415b81bf245e39841ad85470afa17b48ba8b408bdb15f42f645478a8e2fea1adc2b71cc2004c1e681bf245e14f401e890f1202251449883f1239209343c7881b0f1a249c18183ff234d06fe15b853d06b617ec0df8b548bf7307c5ab857b22e90d6e73080130a7a00f4487894706b624022f6c3e703562c8416985e989d63d9a2a3cb570f262e4a29ec03d056e151c29e857d061e16768b9942c8ac71c8caaf4559800e24648ba8b2c8a7b001c29e87bd10a24824588922f1811151e15b803d1cc2004ca1687bd10a24854009942d0f7a206c0a683c90a8e1ec45ce4547881631bcab4969086a30f9c1e4884f10a2216c70387bd10463af40f88dbb27b60d447d0453da85a24848ae8b32856f4ec415b853d245e28d229eca510afa168c4278e071622417c51442b78b2e387c15b43d9917e472446042b79cc2004c15b857d140e28ac3fd8a14856f398400983d9078a102c01e82b713fa32e215bc3d9119e15f415b43d987c60f9c50a42b7878a102c75c945d13fa0e14462403da99e00f2060c3ff07b100f6a6882b71cc200f48fa94d901810dde2be917907be2042060c013025a030460f8bdd16a22e343c78bf4818303041bb8bfa818303042868b3716de594c5e9450da0be380415c42b79cc2004c01e8a4729a2289415b94d914810ade82f88a310460ae428640c196ae2f8460883e1070a48a201ece61002600f4a1687bd1036214409682b72412004c29e80c11c3e15e42d1453da302004c15c92151679030615c8b7123922ce201ed1f51cc204b4a6c94d1018228c45088a01007a28e213dd3a504f50dde73094d116f62f241bb935e8a1b47d45174487870a385215bd1f5056d11f65ca8b5907e221dc1208c24856f001c15b847d1cc247dca6c94d107be2fb45a18b7d22b22f2a23ec01325d62e9a15bc57b0a0e3024187814d29a259240bf8487178e2cd482b87bb0f7e1ef42ad883b10a211f42cf40c1861e59240bf80c1090e279a060c57b147e281c5158a37142a0e1476d8821105e5bda023d2bf124e215c0618773212e030416582b70ca2011c487435ba7622514493901306b5135e8c08b108973398413d4497949a13bc4664491909e20f4231d6f524710f660d081e500a6019c18996ce876308ac9af4377968208ac5e4434b859a278219acabd09c62ab205fd0a12a8e39ac05f430f9cc2004a163c4a9094905be28783aa828b0644243408790a2216c3de88232392553a003c319000e07b456d8013010e05140b7857b0b46216c41191c9154505be0438319000e004c56d8159058e21dc881816e858f440c0438319000e004c56d8159061e26c4163430f8632001c0f6857b028a021c00988e322ea27720a2c0870632001c0098a76814730249ad8bce810f028c0a2831902b2021c0038adb03da15ec29a95110b46216c41191c9126a124419a40a382b2021c0b083d9000e2b6c1f783a12a22549c0bf8905221a419404b80a306e60c3c65a414586320564043800715b60e840f689b12b0232841f7952703222f9c74f8be8810f051404384630632001c56d83ef03da15ec29a95270b4605fc42d9195104647240b4414582b24f0c043c4630632001c56d81ed028a0ddc1a5857b0b46216c41191c9146a15ec2d1885b1046472442887bd049a552c7a0809118120fbca93818d2322032c043957a86ef0c640038adb03da118c0a283ef0af6549c2d1819110b6208c8e48bce828b001c0a283f5061a0c6456d83ef02b20e840f6857b2a22549c2d1817f109e57641bb9041129e30ec7f641458632001c56d83ef03da0564a8895270322051443b892a828b0c6400381ed0af6168c42887bd15b60fbca93819108c605640a28a29246e0ec460d8e9f17ad118e0038adb07de125c4af849708c6001c56d83ef168e040caf88b6088c70c640ac83a1000e07b490483f5061a118c42744978632001c56d81ed07de1432043c701010d10be7af925c883f10bc1dfc8e306bb5b5c55e4331ab2e27c20b4c169033f2ffc0c88bce82d315fc4278e0b1bee067c103400782b205a4003414582e228a2003ce6102b2001c0a2849706ba389cb73855d066206bc5fb438195322b0482f8ab8866339840a28159000e125c1ae96e71c4e0e0453b83bf083e169c26d80e10661107ea9585a2877f216c4118abd08ca565a1c0c15906ba43bc730814515450d76730814502b2001c1df841f09720d745889209092e499442d8823109e381c1c088e520be23621aec3bf097239840a28159000e05841ae88e309d65cdc56044b99cc2051453b441f877e39840a28159000e) (q (ReplayFast.packedGroup 6 0x904391857d2abe0d1c3a9889b11461ef441182b9047d090601e8053008e2c442c981a31eae1bfc0e786331269073e02981cf045f48bc58841cf82ce073c029803d16225bac975822f140e2d3c5a49307165108be0b3803d00a62c4497596eb039e294411785d1181108be1878bf282cf014c4c0803c80a7014c01e8167008e450ca088419076e4b541da81632462398498d800b0066009ca64852f0e76539417b8db082cf3b0c029c053045e059ca8480472af9059e117804700a602f40b38241079e0ea41a8808b22ba13940d587bb06661fcc703828503420ffc1cd92b722fa2de406183f1049a0b3c1d6880c86a30ea4120804700a602f40b3800707620d44049833286a3246c1fc83a321321de4175938d06a20edc81143b1875208bc02984dd0af6011c003891b125e0f9c2868925256e545479043a9848208bc0238053017a059c0e7808b09ca0c3c1998bf2861f1e4c97a8b8b256e2aba120c22f09d60c3a117c241045e014c2bd80470752011c0038b31120a47fc56443a9800e241c5a78b3306ef47ac2d24241940a08be02381670af627cc8b8822f07f20e8c84c877905d64e3400983b711ee408c1204351924a0ec4486422f8af627cc8b88053008e001c1a885a510a2216c3de8823047e48dc6a29563045e24fa1a8d17112362464049916f2b0d0c3e02388cc80a72b44029857b22ea27ca15bd2f10025014e0298047120905c60b88934845f0f2c1f38eb51bf6489a029c04702ce08bc47b83f9008e0e8c84c877905d64e3400983b700a6090649583b1122508be0238935008e059c4a7859725e2387c00981718a1a24aa0b3c047007a166c0b3817124621df411785030482305c2728d50848313bc6a8422f82e2059c02381cf1296011c4828047007a21ac8a1808308320f0c918857b0fd639849d88013164a242c2438908839f011c4a7417182e2165c0b3857b008e398470f8013039e08bc8ff824116962e1c1d88bd68483358c1b38b1e845f08bc60c8b5f129a45c2117c4ef1ac616948f58b4e83d71ef4b4441cf949a29440b381711cc2165c70f81cf03d6173c4fb41eb89ce284a0e7c0130af627fc5068a2305ba1954126850d0e56492c51641718b2e059c2bd80471cc2387c0098171079a253c0f581cf120624441d88928839f398402381cf0b9e23e20e7c4e31cc218c40e741eb91fe24ec4868c3f124905c646788cb117e232441688c082cf3b0c0b3416b89de0f24394416782ce15ec0b593b1008e05c20e7c57b220e244a0b5c1670af6011c0b581670af6165c7308e1f002628ac4fd8be7144228241e591c082d70fe42cb8e612762084c4628a2b13f62f9c50480c305ba275a0b3ce61007a011c0b383a32d9a03d4ad5872d1a12356a006c00d00d9059e2cd883281eb059c21a852e808f533c0968047018203d40b582b7039e2f6473081eb045d073e02380f5056e05ac2be81cf04810ade06094d91671090607a803d008e03046c994d9144d05ae06094d917c903d60608047167604b402380f502d615ec06081cf1cc22f645ba81eb87e209045f38877179d073e06083e71cc2004c5ba82cd23923d9c40d84db03d6020c7bc40c1abfa03020b5c03d1b2639840608a2881eb011c1d4829301822fa2023c16b039e011c15b80f5061e0e141bb8b5881eb00f46c994d91401011e096816b039e15f418783ed007a0f6407a8e61045e08ac44d87530dfe50a4023422fa9b22e5207ac3ed0afa0e141bb878f045e48a41a88083170a169406e80f51fe50f660b5803d1b26536452441cf82d6073ca6c8b5a839f00f40b583d9039e0ea423188771811073e01e816b07b2001c0e7812d07c20e149148c1a87b3364ca6c8a4a839f004caf58bbc82d705ac1498013039e417c451882307b20ae48fa8b4687b3073c82f889b02d60a4c009830507d252320e7cb61007a05ac09683d908c621dc0e78c0888c70a4c00983cb060a0fa409687fb23ea2fcc60380930c621fa21eccd9314a105ae1d48e61061e417c4518823057205ac43b8b8082d70ea482f88a310460c3c15c8e6123ea05aa1add597246e2eba060c39b01810ade5ac922f168d06fe1e2848682d72e0c2668b7e807b3984009803d02d63b0c95f91ab04e606fc588857b06b64a3459282b707b22d1c5f88c050796023c40b43d9800e3cd4b3b42b796ea2c9c5c082b717310d6e01e816b037e09cc7308ec3251a2c9417e864b10d636a215bc3cb08c505ae0df803d056e0d6c730816b162200f41b8d17b034644bc006815f25fe2bea0b5d3b1002623d41b8816b09de139460b975b17e105ae00983710afa167c427816b1c0e0fe482f975916ea1e645f343718afa001c1f38f350a1a3ae416c8b3a856f0adc1ad81bf007a39844a7801318122e745b08c1b07f25d641e5808f102e30ba15bc35b037e001c55d82b7162245ec8bc92eb01860f7c4a785b5082a207c3d48e6302162d840478c1a856f06fc2bd93b1056d0d6e761803c856f001c55d8b61129e2fa416c9554837f0dc401e404797fe11f4609403d837e3a3415b8acb007a06fc15b8e6100260d6c0239175056e2912023c90112620f2c95f8927060a011a1adc1bf2356398400983c5056e06fc01e8b110af60d6c4808b2107c640749468b5286b715ec1ad83d91ac61e4c9468b8e87b3004c1e28a0f07c64a3480e8a4286b7) (ReplayFast.packedGroup 6 0x2ffc90480a32a86213c1cd865127b20ea405d408780a6001404380cb89f602263378f991fd21dbc842861b230e1b1a043c0cb0112021c582815d15b607c41e4823283e3594c5b0415d942605740f8815d078a281c119c4dd041f5414373829b2b9107c61e282cd09ba1b9a0aec00713f213741e382cd0dcd021e065803d1b4a022400281f1010e0f2456d965314f215f426e815c810f272c4e689df09ba021cac641f1807a001c53f8a8914de021c90487fb15525acc54a40cb80a6022417684fb209a19cc5b184d3001e11e430893c68113014c1b280890196083c1e4803d1b4a2b6caf88007178a07c45b0420f8112032c01e8da5000e3e0452895f11425032e01e8089000a36948e6952b0195057601e94eb1d75032e01e94eb041d0226029800505da13fc093812500ca43049b2405380a630140ae847b011208cc02980f30482032c1708c04819715fc2d188510f7a001c5968b1d2e76560c1f7801d2322549c065902685c308cc2bf82410b4621443de80050ae2558c04182e109ea59447d7961d0c910b86079823304820af40298c08857b15fc2d18e9f012105a60cd801481130904119857f00a6168c42887bd011205a4131cb45246e2fba0b4c08902bb09040298b4704c62fc2044ceff048208cc2bf85a310a21ef44278e0b0526014c079800702ba0224a0791b3012213145964091909e382ca0788510f7a3514ab18091057905760028053046609042bf85a310a21ef47a0808309ea473474c84a509a64c64604816907e6057215ec12b050b382c1a7427b873606940f1424180a628d2119c03d00a62a8a117c81b1b11054601e8aac828300f453b4053800a05040a88233045e0f942bf80530b46214442d87bd10460902117c3e50afe1464029822f2d6a1b8416a8ac2846700f4231830f046629d466594d3155508ce003803d068e0f141198a6f14ce138c1f18cac846700f418783b10dc208ca0a8c14102a20012120c241000e0d6c597415184f615fc2d1885b104621443de83e52a4e4594149851901e607140a880531bf2122cac3427b807a001c1a3830f04f629d4555838f246e1ef440d88510572482454b9473156d09ee01e8a77061e00f43708a5c846720844178fd50b4d05060028233007a05042318005007a073c1e2827b10b6094441195c114cd09ee01e825da412473455c4251807a216c4118d88828300140a082338afe11ec28c85a3045e08cc029824183e22b3a119c00704822cba117c57f0b46216c41188510f7a0f94a939165038a570c0a883c500a63cb46fc9587029201d48c9877f0f35054602080071cb637e40a895868283001401e8abd045e00f40a082db0d1e3bfc3798a78828300f40a08eff007a2b02117c5a710b6208c42887bd0ae200f4003822f1dfe13d413d8285078a37e4ac380831da608cc6888321244e105c16d8a78845f00f453041af807a2a8a0cac9d314da2a8454e944b14f90016002803d15462fe42bf85a310a21ef40038a35285a2eaa04aca6d15422a7404987d08033415c9658fc2800b03cc0e28019035e1a14117819507b2094456583c907ca15fca16814d0f761ef404a96911c1609744288df7041248241708041000a1fe2128c33316ae1dbc89f91551e722d449598b36832b08bc1288195161907c61e483e50afe5ad440885a3109e21443de81ef03e20c6c7d0419587921a141f2857f01e60714a16814d0f761ef4b488e0b103621441668df704120ae49048195057a2e745ca932116e90af658d90e508ed09460038ae8849f0e1415e41959c0e01043aa87530bee093c40681952e2a0c247b1424f849e0944067422f940a15fc11785a2832b5c544068307032908be1a883c707ca213c42d83ad1046463c9ed82b9070608ba199c57f0b3906be00c8333035d00163cf87af000909061f2800710b6208c12093da86670f241f2857f1022549c2d1838302fe21443de8f9503dd090656282db15cd06be0298019807a0064120830f039e0f3c1999209156650b43de81af10362a0c8e4913f14e50f3e1ff83ce892329bc53a941514f1121e37081b72b2d0d1e5468a6915121b844e74241848200661a380188753163c19e41af835e164455c4347807a0d941a381ce803300f40e78019061e118c19985a707520534b48847d87c62a0a231cbfd18010c2e1f19694803300f477f8285061629c400c8a7886170a141ff8ab106162ad21ffd42d0f7a2144aa685a287b3001c59843cf9eba2a9c2d1885b0f8a48dc5384241807a09041878333066a169a1d8d1c914fe1b845404241800e2a341208a690dc22a221d6c85b10460ae48e4876f1426438c51443a989d22ac21a8c00713c90d2e01e81ce868f00f41878ac1242a0cce42883318f7a50b4559430f807a2722029c57f0b46216c4118052850b272c4ef830b13b509ee0038a8d14d20c2c5484241800e286c4fc8577139d08fea168af8845f0b2c4fa834b2d4e279a0e7c00714ad014e1f2833113c1011e1cd94c107fa429c00a403d807a3984029804704f500f6029928d007a011cad18047007a398417e8b250b36403201ec03d00a603d62cc9637080e1d8420380f52629068697b8e6482cf0684a13405380a608bc0e78053007a2c442c981a31eae4bac0b384eb0dfe158c37d416782ce00f4029804716225bac2c981a31eae4bac00986ff039e))) (q (ReplayFast.packedGroup 6 0xb64b268b0481172b041f39601104220bc76a8aac80ef23d403b800508320ed41e38053000e022c06580f1029e30a45dd8be305721e3c40c8b9505da4f920a7c3c7029d03c6065803d000a022c20c83b9076a54ac003849f078e03c49ad817522822dd2078cbc5049e2fa2067d52728ba05fc7ff4077807a54ac02980cb01e22c4434283c700ee2c6c0678b0c82eb0f941e395f0819f0f949048507109e156caf891652a860a0ca93846b08da01042fb80ce80ef1a141e38c1b181e0f949048507109e156c32791652a860a0c03b85f702b903c6065803d2a56014c078414f9826320c61240f187ca0f1c0788c83185e57c422c8b9881e3168c42d88232b86472460c8459170d032e01e8a6281170e6c6d940538196014c045964f1269032e4278e0b0196014c01e814f01e244f42618aa2829f213c70580cb00a600f4588857b01e22a8c0ba924f170249845e740cb8196014c5a340cb807a022c02980cb126a593c49a868522b611ec42788511c16381c6048aa302ea46cca079221222a030c06286510bee05743fe8537029d0576311865b0fce21d20a7d2e31621032e0298c05019657ec07840cb819603c401e805322b6213c42887ff181230147039115244217dc04580531c1646cc06380c5281e05d423d80071756194c1e58b812d2e2f3c0cf83050316503438191cd0b1e085c1948bf910c2053c23740cb807a2a8c029cad100a6032c078414b849e24aa078c08b11e9014e238808b000a15d401e80f100a613cc932876f26023ce48eb8faf0c723d92029c053007a052c01e80f10116169c20f926104a103c602984eb01e1052e2778abc80a7022c029414187ce5172078c2d9078e00f456083e719590256a4f8fb727e642ea045c005293e483c27a8540800b03c400280c30282052c04a808b046615fc3b792d107be08243e48b470f7a48dc5f840f18282052c0ae808b812a052c0a08005007a11c427981af1546022c2b891cd01e21654337822702f64efc80b8faf0c723b74969417b8cde1654113805523623da2078c03d000a05040a581af1546030c5a380f10f9246cc60440f18f7a457449a408b800e030c0ca8c090ede499407894bd277e2eac0bd808a835f02540a58141000a08cc0d78571239a073c12e816f01462ffa0d7c1af01fa30220d7c0c30329022e6458ce3029a022a0cac00723661f243de823f175502560a58141000a030c01e81af012a03840ca857f045e0fbc10487c90f7a098c002803d0282052c0d7809501c206542bf80c3045e0fbc70c422f96f22c74b858b7e835f0504602814b0282001406181af168e010c49a41af846600f40028141029608bc2b880c301c2073c0b781af1c3108ce01e8141154508be0038aa3168e030c021822f01c224d2117c57f17562fe4a1687bb1702382c95741cf89ea12a20d7c3f307de2e0a045c93101162d020a5ca35028306bc0a0814b01f223d20d7c03d14ee050401e81cf11aa052c0d7822f10361ef433a9586845f4f6c8e483e11b4a4ce453d41cf807a29dc0e7803d0282052c117926507ce2992117d2f511a1073e01e8141029606be11988e2828300140a0857f01860f941048e0b1032038456891c915b505060a0803d029606bc00280e11506594c55641af848203f401e8a77007a052c0d781cf1b4a0f2411791cd2a5653ac75c422f866208ba12ec19b204109060a583c9000a00f400380e108c6090453a8a6914ce0f8c20a96911032053427a8e0714e259ac2b884a902de29e2120c34b01c200f46c4881b10421ef4417942d04ba2aca0d7c0e10009052e00280c3000e052c187857f07ca08247058819035e22fc4fc83c5065a10520d7d6a91179052e002830f0afe030c1f282091c1620640708a052392284a07ed13f0a89021e3b784ff05da19c48e887130a51001601e8007000a021c07e814b035e29b447e8b3f165a07c62bf84e506ed06be01e8005010e03f4551857f22ea24d204ac007012a29b447e8b3f165a2d142bf968b2d11025604a857f035e5e148b841af925e5c2c4994095812a236c41a87c522b9052e0438b47007a021c0a5836522b603f48ba81f0829703f4043803d000a001c0d78a6d11fa2cb45a2857f079a13bc22385a5163a213c4288e0b0f7a07bca16813d168247340a59261007a29b40a58b49281e0e6c92841af81fa021c00281af0afe24d46b18c04835f021c0d740fd946a021e01e8005000e021c1e481f101f203f418895870f7a206c42887b1048209b45378a6914ce13948ff82b90b4a0b8453c426d81f200f418880bd19161dbc14d424183e200f40028087079203e407e83112b0e1ef440d87b110a202f40038347057209b4248824114ce0b86535857b28aa2c42136d5870f7a206c3e087ed191603e41e482d925ea3b2c0d583b1075e09b41918c8905c21cb47b442e1890e2afa07ec08703e203e401e800501fa0d9414d8a792a2e0d3214dc0f90356299207ec0f9007a001c1198a7514d213bc120857b1622473407e8a70848303e453a816b14f213bc1e48df52e320f84533926114d508ce07c915d0f7a21441ae41f1800a23d2043ca05061e021c065d69f2d51021e00288cc80a700f44714005800a014c065808681770c141d9924e810f021c05d8a3502bb2d1c01e915b17e245cc91b40bb807a001402980871546473460484ff07e6) (q (ReplayFast.packedGroup 6 0x216c70587bd104637dc6fc90d5186d00f601e8a6282eb165427a816f039e129433d90b0807b00140ba82e505e60b2c03b803d299e47dc05294d907be136c0cc917f17022bf4af68c0883330f347b3906f0af62c4a0bac0051c3a298a06bc85b10460ae457940cb8636032a052cca9014a3de203bc00500ee0bcc4f990d729e1034632194d50449032e1f8829481530bcc8e7885704fe035c068864103323e7486596dc8133597c03d408589f60bcc12a867301c245041fe911a80ef01dc00283d305de27cc86b80a903ee5d14090815301323bd203bcaff00ee001405483db03ee054c747921121ae02140028ae9078a026400a80db0242048c16584db0dcd021603b80051dee2af40028dff1dfa484477b8a8f078a2ab454183e305aa1054410882f02e901de51a8a4d019601dc04284e90afe0f14096c1ad1425021600284e90afe0f14a8285a50186216c411918f05720e0c61a8a2880ef01dca6789dc80ef277409694d129b2021427180768197293413680cb09c6287415e8adb00060abc14d42bd8afe48ac42784e3000a434400282e51c0e382ca8280c314a2572473d93f50ca212044d940cb943a09b40658adb00061d0427482af87ca15fc2d2884f1c16081c62489b28537579c5284263815a13d413140cb800a38b4065800509b628f4056826281970014868857f0b4a27d4ae48651053625540658a228537038417284f5223509b6002803d13b901de002803d1dee2a944f6857b0b3e213c42d8e07104601dc86689e2810b001477b803d1472021451f905f1445098e1728f9084b70e4c157425989e619aa12bc76f0c1d094e2cb960884874bc4121416f8ae205ba001c535000509461e98ff4812309840484069838a01a2120c31904b107b618c81ec827304e418b407f88f601fa04cc09904ad03be0e280ee847f0b9cb9341f187c657c20d6c76d2e3105460d689a881971dacbc1408b8eda4072042c005154a283416a83c51146208c04594d1144501de51b83c5142a28ac16a808a807b2a940094005812201dc002803d2462032c0428007140a29dc48281f11661051650296891661021604880851699032e002887700ee00141058091010a2d345ae8091007a001453b8b6107e6173c2718eb12a06194406180cb164d02161208005012202144828b5d09d613cc5714085812201dc01e823f000a0e8c12091cd162248244288a770f7a213c0a88e0b249e001c4828b3116762d8492e83cd2b065cec1fa90412b7e052409f80850606194c0a24241800a024443b84f50cd22d720a8c3fb02a1032e1fb82e91cfa062a048c0cb0afe08fc8ba88f5000a21dc002807701220fec1d187732c5a1bd4b91409181e6032c11f8b170afe13a42d28091163508fe0028077246227ca119d6a5162108be3168a8280771654238857109ea05bc254803a84170fec1d181518ee63afa0a2ce0b07e646cc129880c80ef01dc56840959c16503c222853905522c4203bcb0d000a4ddc01e8005028a054403b958107465dac04a858f0b3613ac6a485a70a06213c72884712dde112c0659161163502562c795810b36521c2d1884f1c16381c471894f129637aca07911523660aa491684e9122605fc32880c30896159c6a4817b291646dc04a4077828a05440038b1115d2032c00283a32b0201dc904884f1c16493c2158af3160a368c17d83f71ca25cbc58d4151800a4ddc0a2803d02a20f2c4f9814d032a17fa0a8c14502a2082a10bc2172a0e09a458142179af2376c6d44151800e00f40a280052d4a0542105c007162215ec50e9175123d0546aa688eb13ca358c5734091abce02420a2c005028a5a94002887702a106562bf89150b4505460a28005041643cc0ca803d000e50e40a8857f15d20f2c5798b171636205456d4151955a2b042be81508417032c0798b1b13e60af458b417b874607920a2c00510ee00140bd9581162e082c2bf814509c618c4002817b032a2b6c8838b1a841705ec0a28005007a5604a958151032b0f540c5c3a3221d054623d8ac1066a2af4ae78a82828b001443b8005031643cc0a88c13000a43cc60780052b02001487981451b460ba460d8c171d3e2e220a2c00521e62f640a28c1a82a300140c590f302a1062e002887702f7001400383a30196062c0ca83f502f615fc079820b0b4621443de942d0d720af4610420b8746294452683f307ea15fc27495ef0b3e284c42782e9221e382c70383b70772082cb3c80c30ca241820cac57f13e6168c42788511c161ef4a168c1d249e2f7a0c5c0cb000a0e8c003818b07f61dcc84b8421076e06540d7c71d1d421a9c1bc81a510e506565cf8bbb178206442748cbc8317032c0798007143a2f0415e8bc483032e7c5dd935b178905ee38e87731d42425c353903d034a0edc439837881e3140cb4d40cf8c624be203bd20910a21494283800704b6147c19283271a1d014e2bd857f153d001657f8ad101960014078818111e90016078807700a6001400380cb15d20f1c2bf818b02f62c341f2857f0856419c067418b82fe06a4815838515e505ee0b1850b08323dac0f081df076e025c0328fe682eb13742d341418afa05020a7c163226e3dac01990b68297052c48f4077819601dc078814f078e3cb41668ada829f0f1c6419265162d03c60298b0481170f84208407780ee00f4029808b078e) (ReplayFast.packedGroup 6 0x15ecac085950d2a1bfc5318977291e2bca163d63b01920fbc3fb420b86c205f60be803b07a641fc17191830eca082ca5682e105f5082e0be83d320fe27cc01d9183060e082c2778309058d082e0538abd05c60c1c053820b15b658ec3e487bd285a2c2a0bec7651cbe05f212bca4d138602a45f3417d84ae5a945888307062213bc96f89f302fa0c0c4c8842f130d095e3b28e5f060e0c9427796a5162215ec96f825713ba131c53b425789de082c2ca86950dfe0ca450983ef04ad0ca61848b91085e2d52192c7651cbe0c46b528b11060e029c1884317849a0dba188cb5d157a29342178b98860f1d9472f83072b0200ec3b2830fad4a251c4718913116e0fbc0c292030f9616548aa88030d2a24ac37f8c74860f1d9472f8306861315ecad2430780761d94b52894711c623344899355116e4554105892b29b6250a181c57b26e90bd61e6915d049a416c3dd42a3ac7603241f787cd0fea109c38540a7a74a029a0fcc30507d60d8a0e9c9af291e2f3a06dc2e7112d029e89f80a70eca397c01d87651e72479c2798713020a0bdc06d40a7a5be1d9472f80a6835f0f149fc40a780762c443b291e92a4215ec0538a830b42213c705924f16e9029e05383e9035d029e54c87c7014d06be5758a62814f00ec495409b9e5e410c0fc403b80760a8c56a403b835e21dc0ac8ae9035e46140d782f50eca01cc1c1803b10ee321c87982a313e625dc83887bf0f721eec705814309fe0d040e9805f024e04a4061809b014e3f44531818312b50abe4348ab8854706bcb52803b80762c420d7c1af2c5106ee07096ac835f230c01d913f162100ee01d82ae82fb25ac0548a9882b756945fc40899ca648e201dd275037606bc12080890546022401d81bb1d1606bcbb1815b02fa4d548fa976c83774b7c0dd81af04822ba20ddc1af007606ec17dcb75142602a44c842e185c227cc176c0a912ed06ee0dd81af00760b32170c9a714524d5454c42cd93e625dc9aa8a62835f0abc3b2817d059a531c81e83b7072e0fec0d742cd8eca05f41fd912115d205f40dd803b13e62bcc53194db058f082c58642af81122b520ddd1f502fb58a4044c08910ee06ec0be4295830a282a0bec08919460abc14a817d0076298c4f98ae92b324d54ac942af811221dc4bb4295a3ea022206dd18901b505f69d2808881b71b3436886630b6d02262cd8d0701fa022406d817d07ca03bc157417d81fa06c206dc0fd01121d9407791e912d502a60c4848e811303f405485350eca165433784fb23ce022406d80d51cce11346f984cf283a391a054c555015200ec0be83e50eca4b7c79c86ff04ae0a545ec887b181d0a562bd88a50322263459d4257948a21ec514417d81521d9496f92d11e720f7c37f817d178e21ec5f5417d8a6a067c45240a98eca397c3b2803b14c6004c054831906d500ee2cd825705c202ac879817d052a05d401d42bb9d3205bc1634295859a095c17090f306b2166c0be8295048215ec29a876505da0aec0c282fb0eda2fe45d592df0c6e2f3a17dcc211782051c60291b917810bb613f934322623c4478742e186a60b3612b8ad52b0258a412bc257059a43cc46142cd81de25dc43b88c304af03f412b42bd934e26444cd878b130d095e12b8352855f26d426e8c7103224b7c4d34257a99e0abc29a876525be19bc27d82571e72479c7a9844d01b6049c7cc82cb1c4e298c57485d315e50abeb6f8afe852b1d9472f82948537066c7dc42958eca294c29a870d09f6094682680e10ce60cf2112c85b10463b9c1f18a12841f00f41068013133604843d58006841b533c09085c323ea021c2bd8121007a26bc4e189c711ba14348e089a71ec22642043c295044a083c128806902422a3c1068a1d2dbe2eac9be8e0b1032021c8808fcd15b508360c280691bce566c5ed855317562e7c56d80c304190a56112820f04a201a454791c7178909b650e8de7151d0946090820f056d08be07e8120841f048407e822502420944879820f01ba08bc0908251041e0374879822514b240dc112420f824209448798225041e08bc107812104a243cc112826d17022a8c1f8964a84db08941078263a9da298a107c20f04a30894b5f8251146a29441d391851451094611296bf0af604841c583c529da29444ee806b24bd08be60494ed1581089601e897681bb0bb406e90c4841f170c0904199807a26ba0c5c2cb26b6050422c8508824300f41a940d1878a4702056c4e3035902161e281ad138501de4b5803d800a007417783d3074610741ef8085015a00f403b84db095a0492042c01d10ee09b403bc03d003a001417783d3074610741ef97290316094403b92771636540c758865119762b6a03bc03d0afe01dc00e800505de169442887bd07a60e8c20e83df2a06030c1b995bd024100f600e800505de0f4cb948877031642ac117401d95fe0014068803d04c6001404290d105260664274801c8333066426e8c1681a300f403b80d1019a2b6a068c005041e034458b420f807a0894107826d89ba48ea112c0050aaa083c112826d09ba306a136c077079207c2112c4dd1711083e03b820f15b64a4c58b420f80ee00141e4855515b6083c58d41cf984205345e0412b8dae19e437e401d80ee15fc07985a5109e214470587bd1bee561c6fc812b003a0a1458d41998afe01dc2d2884f10a2))))) (q (q (q (ReplayFast.packedGroup 6 0x26420daceff0241010e87c8042832f000c0028007133502eea478be68087010c0e282410176004c56d96a500062a3c5ed8bba8177065c02180ef017643cc0da96a5149106d683887bb1c161dccb5291f522aa0aba0cbc00300865afc07780bb21e6284c8fa800317b6277205dc2330006010c07780bb0b3209bc00993a52d7e284c24b877326861a542d38a290dfe213c182838707d206243cb40bb8086071412093a501762b6c48f8a8f000658ec705884f2bf62f0205dc04301761dcc0178b1111ea298c2bd800322c606d205dc0432d4a2c443b983fb000602ec0cb84ef0b4e213c7058801036a2a0c2ca91550ebe2a6437f848c836b58ecb3f8922832f1dcc02181c5061d02ee9d28b5d17322af4151894a808725dc8548042816f000ca8889dc808702dc1398003000a02dc00993a51386261c4c8895d008647d445b4043849a0f2c00180431ac64574061857b0f763e344df905b036a269a05bc773016d029e00180a6816f4554b5280bb0006001400380b7133502ee0018005132102de001800512d6000c00283ef130e26fc4d3824d079602ea053d0f30241000e0019629014e02da083c4f3011102de00188c2811319bc79c91e725ae1c4c8c44003820e000c367403b909e382c20d4003820e0774120909b0112041c0ee80130482000c05b803b0eca065c53b82e10112041c0ee8013016e277418381ec83bb0f443b290f0816f0b843b2810707a200ec05b839d1c662b6cb1d8e0b109e07e40f64197873a0f440b09121207a0a7c0ee83bb280d041e5748089820e022456a400f8416054c8048197001e30c2105ce8f262a0eec1ed81f72e9a07ea0cbc59702be054c8048f1b1fc105161cd9248820f065c0a282eb0eca08ac12181071622321c2ba867309e60bec2888528820f08ac3b2814505d6090c7ef83d528c214d40de829d041600ec038897701de0a542798cfb1a0a041c623420b8076082c12b88e30c6e24aa121c22b028a1d941638b110486321a163c765028a0fdc39782c6853b022446181450dda051404482ed078a0b3401d918308165b2c3b58303053a5b42176c089059a0bb449c808900765b2c8c1830917e20a74b444309828a0c0e173876527010bb6a378144859b0514166808905da24e401d96cb060e11a2176c2c705d90beeb56867309e611c42fc936285db0514166c06316210b1e2bd822b058e03bc4da820b12ba11044c342c7828a1d94121c2eb07ee19cc2798423298a14a41dc85c9253108aeba58145828a065e04488c2828b2b6c0cb80ef12ee08acbad81448457065c0a280ef05f625da0a2c19701de1d940a282f1212e25da0a2cad1032e03bc1708145136a3b1c4b54145828a0b840cb876521ea0fd453180892c763b1c3e4822b183505160cb82e1028a090c5888c8705c2065c0a28243162250e45318089007658ec76387c90c7e08ae1158bd8828b29dc18c963b0f921ef40a28b4c8487298c2178ec71479065e0cb824315b5065e6ff8196851b01849a34243832e09bc1218b1115a20b840cb857500760f2c167824d05da0fc4531963b01920b1c9438651060a1d3c579871507ea0e649e54243832e1d9417683f107aa41d456883cb049a298c05d8af2832f27cc0cb803b059a2c448c182e115b60f34568824305190bb60448b1a859b27cc0cb82fb05c20b34b8282ed134e13ac18142cd853a0b3217dc2e10eca0e8caf1938d076e0f0c18e89f315b62b44146d15d049a1eec82d8af2832f0b8401d8197051a460c56d89f3059a1eec705963b14c50b368ae9071130d0a361668a831426022456e83f32b3226420cbc2e10076065c5889183051a2a0c509857f136e2c9a146d43905c2022414689dd145258ec3e48a5104562812146d43905c20f3414683090f76382cb1d8a9905f629da184d15d285a2d5217ad15d285a2d5a146c3cd28720b8414683f105ea2a6453b8305062d0bd6285857105c200ecb1d87c90f7a560c09e8e0f19aa1bbc91f874e851b022456082e1011200ecb1d87c90f7a34820cbc1971426065c170828d05ea2e442758308851b0b843b2828c86231ef4b9d42f58112065c541857b05c200ec3b2831107e62c9c8ae87bb1c16493c17a8b7486230c1c594419785c2065c18889dd24ba382c42781f886231d94146857b062226dc53b4311885e49749058b54832f27cc1708765032e0a361e982f10e5e190c1de828d01065cec14ec7bd10a207e62bd9146832f0f34170832507e20c1c53b925d0f9e22841888b3b032e02ec384829d03f10c461888a76864b0b84044830716c10c462bd803b0eca0bd2183c57b136d0bee126905a848706d41cc82431ee50bd62b883a308e213cc1fa970505ea475c2538083277e4aac219973b0f76382c103817f0e2e48fc26986c70c0a4f1a17ac639243e4e0ca2042e1807623d212bc03b1285082e01d88b682fb15cca5f40898112166c053962a8153008c34e40898eca05f49a182730076082c04491830152095c2778977060627ca12bc0a702fa09cc3b29343041600ec0448257230502263b28e5f04161d940be91ef0dfe4d0c2cc82732d4a029c588857b0152095c27782e101de0c0c5148a13060a0fa40c4838718ea02244028a4510824a742de42e1934e26444ae82f5130d02a601d88cd116e02a4495420b82fa029c01d84b882fb082cb52817d1622) (ReplayFast.packedGroup 6 0x10c00e91830af6080401a8319015a00ec4a58b771a324c1c1f19691182e03d40e7403b806a000c021801d000a460c2bd83c5254e02b408280f500760f8c4898b892d164c12082c003020a13bc48989431a320c2a082c3c5035a56945c840ad949a125c096409f811200d40218003000a00748c1857b146a301449a84ef02b6169407a885103d62fc2044c003011208bc04f4089813e02241e280350086000c0568005021502b63b78f390e26479c3378003020a4374839810909b6186c19586e6813f00d400180ad007a048477f8089078a25744c881f913860b5420a9691103605343de89b92e76020c04f40cd8af6460a056c089006a010c001810b000a460c1e280350632000c2bd80cd24c202b41058107049e03e451440cd8af600d40fc80cd020d042e0f6895c820f27744718df5157903362bd83c5006a000c06692b511e5033601a894b119a03344894089800602241178089008609cc05dd753020d0226044804300060664021800323060a72044c0430006066429a80430006014c7b4871d126a2a8c6028bcf033e088a029c043053e24d201ac00300a6048407e800300a60484055809f00a6533c044810b0006014c0908575015600f401a83191dfe16542518233229607e43938e4d1dce02ec20088190e36309a085c0350112000c13140898006014c09080ab013e042c0018053024200f418c8089137e164438d80ba8217000c0298121007a00d418c820f01123bfc2ca80bb12d61c7415e40898006014c0908575015600f418c823302d9014e029928d0216014c01a814b01120e2c0b740df85b2037a0b7c0ef27fe010c0018b2501bd02260a580530112270c0298089000600d4085898711a626d41e2816f27fe26420b7c003108a1ec20a5c03500a6042c482894b05b6000c04488b70716211420b4139811225da085c053011237fc1a941078ede49940834109a30615ec084876f0086000c968810507be136ca858eba81bf5a7c20b40b585b20b7c53a405380a644fc0218053005e00d41e2913d164a000c0fc8415104220bc05a857f077d02d600181f91d71014e0298035078a1dbc0218b110af6000c93292d11e7245541ef80b5000a0d2467c8107000600142bd80ef116625ec75c40b58ede3ce438992d107be479c3378003020a437483984db0c360cac75d4053962200d40018053000a02d44b588e3071612fc55e40b5800600142bd83c529da0f9412b8eb880a72c446ff857b006a0f1418c800300a6498410580ad01162af41278be6815b052c47140538af6000c0fc803b157a252c95a8b988077022c49e80ad122500d6001803b0242014c05a871b0b22142c12f854b08e611d401a82b31cd21824a9d91ba816b000c01d812101fa014c38d8591000600ec090803d063202d405dc5750156128c119914b23763934a9d40b580a6000c01d81210aea2132029c03b299e000c01d81210156014c04fc59509ea05d407e82ba80a7010c01d8003007a014c09083190b46213c70585750156165407e84a30466452c3938e4d08020a5201dc09f045615d4017803b0fbe16e404484070b320c6402181b3227a11c41d58b2527ba144401f8935180a15d4328800309de169caca88550c5e1ea406f92f729023a4421b81ff042a0ee47ba409f808600ec9468c0500764a3405d8043162202240d893ff126a02d459284ef008606c49888471000626bc2d3885510a61ea43c887b9013e2f3c1c381892b2102d698893ff0b3258dc0b784710ae6101c05a87b5244612bc73c866118e6191431e974900b23d9401f86128177010c01d8089162224d418c928d036215d423883ab27fe141405d8b25008615ec60281b10006168c42987b910aa1e443d488510a4a2fe44d781470a3e10a404f8adf179d027e2ba84ef00064b64328869f0c5e12bc058809e817715d41d5840707b61c9c05a95610266198428b86db1d2200a436f926f1da64bdc1e084c104ea3102044c003001e001201dc03b0112164438d822b0a16097c01a84751cd2557424a8e648113010c029803b021604e40448f6924ca498437f89ad01762a82044c04303a637fc0448c0483a7000c07789ab12ca22bc25b898a827315cc18c8043000600140b196ab07b607fc13e813903a509f6001876f1e72479c38985ab20e64e2467586f504fa37c41938d7c83a7000c4998aa116fe5e143ca410b8086014c08581b11bfe0a347b492610dfe074c551428d8d0a014c592893509de2a8c4d7828d1701042e01d83190086000c0028935021604e67b48e5f0d2e498439681391e7d0a660018dff000900ee021803b227e44f40178204807709cc2ba804300062c440298935054637fc2d1884f1c160a64157926524c200ec55e42af808618a4044c4f30ede022214cc04300a6000c2d1884f1c160eac085971b1ed2397c9308133026e1cd47948298854715d40218003000a1c9ca8781532e360a7e602810b8006042a14ec005135d09ce139822b1622000c90442738b2a010c115884f1c1624d41398b0f052909ce021827324c20a56a9c8aa284e7000c314810b9546111c5c0409f8106027c7c3810a81bf020c058809f01be042a12bc775116a0b644c24243917612fc4ed4233a2965d0c1d5422b8006321c017800484170f9423241f987ca11f20f6c003135e22dc07c896a83bb26bc45b89870f26)) (q (ReplayFast.packedGroup 6 0x5c412c825d18c904e6001803d1269032e07b8003007a15f404f8013126a233406595210b49032e1e283f1109e214442d87bd1046560c20a80cb082504b6001803d000a460c4668943018f000c0634109878a0dea083c139013d03ee2b883d307f2165cb669637042202cc21a81671da212ba07bc01d1635031eb5d942c813f027c541810701ee027c00180fb007a090406389dd151e15f40019392818f041c07b809f000603ec01e8241151e029c1f8857d018e2a8a083c09f01f601de001807681ef02ec04fcadb000603ec01e8241013e04240a680f7000604b40438121020e47345dd412d8006021c090803d239a26fa07bc0fb013e04240a68003007a09040968003010e04842bf810701ee2eea083c003020d04b6001803d025905360a68003007a09040ad90711d122f020adc0030f650536001803d1d12270a096c00313720ccc4cd4109813e03ec001803d048200744e381071789027e04f80fb021204b40018121010e15fc07b8a48825b042404f8e891499042604f80d1803a2942063c3c5018d027e2bf83ef0006042407d809f007a0904068812d029a048400e950f0b1e4f6440c91c916ca2cc20a6c00301f6021c090803d0482543c79a80c7177504b6001803d013e03440438121137e543c2c7898727b23d52068c003010e029c5ff857f000603dc090409f8006029c2bf803d048204b40a6809f01a2056c5e080032bdd056e00183ef0afe04841e2838b24be3254a7e40d181a23a245dc40d18afe000c1c589930b45027e001857f007a270c068809e829b029c7448c048297029c0cc412d800600f409691c7000600f40a583c51335052e00181f0825b000c8e38e891359042607d8003007a090400e810902162f14001857f003a201c5b2410b800600f400e89c68213029c00e8c0881f703ec53141078f6641c2082c57f000618d207dc0fb15b503f66ff80ee81f7000ca8888f481ef168c2c7821e818f000c5d240bb803a2b02045c01d185d02161f9857f0006141ca8f91912a863fc438280c502b9014e00196ab0009010e744894a807700744a74025818a031c0018ed510a20fcc2bf83c51d72050401a80f701f63f94437878110ba1e1c218821b0f1a0c6c0124035878a022a00ec053006a00749038012803b014c9328003010a010c0ac801d01762b6c01d8a63000612dc582403b95b600ec1f18003010a001c0218159003a460c07e88e32a5a24aa01dc043000602140ac801d007502ee05d805281fb4ce40294085806a0214009920700a502160018053045e02149328052815b0f94598899b21ee5802042c053006a010c56d80ad01760212056c035123d02165478003096e2ec2029c08502b202b402940b78d02101498540ad8006001c2028e2b015a095472f8f690d020e8438c872d259a3dfc164837526920792056c3d707262dac12d830d1fde4dc46194085806a2f040298003036a00d405b808500a603f405693ff000609b40cb40fd816e021402991830af603f401a92a724c2273c46b8e93150d03f601a80b7010a03d6001891f01f22872066c91f17624c1450e40b780a6000c0da808500a600d405b80ad0aea03349ff8a8e819b00d404280ad00a60f940cb913d1ed20eac58886ff0a0a109205bc053006a02dc6ff8a8f1bda347a05bd1831bfe15ec029803500062ec4915884f1c1649849278b9e815b000c077800512fa22ac4698996810b00d40218baa80a700d40018013010a00f41208a8f0006021401e8241006a2f040018053006a2b6c042803d0482027c6f3857f02420f8c02182d5015a3cdc20a88191c1608240618a1d0aea02ac27a961d2952128a056c0031bce00d450e80030242165427a977a813f000c044c03d1335021601a8013010a01a45478043006a02140348adb00a6000c2bf80891e6e4ad448f4085806a004c531803515b6014c0098003010a027c07c84b7160a37fc05b409f929600d456d8053010a02248c183e309d215fc00185a5109e382c9278207189224aa044c053006a2b6c001891f01f212dc50e8dff176102162bf8003000e00144be8aed1155014e01a80430006014c01e8241175501f60348baa80a700d4009804300772a8c56d80032a22010c49a4035807603bc01a80fd006a00ec0778043017500d601d805301de3bfc01a803b000601f4a338053299e07e203ec053299e00d401d804302860f340018195154500d603e803b01de014c77f80350076021400189dd044a15fc2d1407da99e014e01d80530716022413f817f0682022473080350086022442b84070b320c6404f8b1123061c6c3ef918107ba01f42658d3d0a95027e01a80530af60f14056408980a600ec00180891bce5afca429183016a238a044c03b013e014c01a808906ad027e02980430076000c04f8de72d7e52148c188d4813f00ec0298035008602248c1820481130e2c00194ed0485014e0298e6100a6166401a80430076071400180ef063211c404296bf02862c448c1825f164a0bf466c4085806a010c51a40538076000c02980852d7e0d5a042c0350086000c01d805313a628cc463857f09de16944278e0b2cfe4984510403b81124a3401d8e61011100ee04494cf01ea010c01d809f000622dc4e1899103ba13bc066808481eb00ec01a895c813f00ec02189ae807702249468089013e000c00292a7078a) (q (ReplayFast.packedGroup 6 0x2c01280ef01e2036c01280ef001602bc27f8108815f000c04f802501be5de4410882f2c9e02bc47140df8016007401280ef01b6496c057809f0716000c53c80df11c903c697880db813e102c02940b191ee0b7c58c409b87fa5994180809b261a34cc686824b0e76203418f8d30815f000c012857f013e0e2c1e28807231d02ae0558043962219cc02140ab80160bac34281c500fe0a4c00e8003010a5c0c30c409f801639845318aff01ee009404f8b11014715f400186bd0b1e009407784710aea000c154844b27ba5d3a04fc003238d022e07e802480a70074001849e804b00944bb40359cc2002a012c09f004a014c045800b000600146f68013006a024627583e700061bec3848a98806b00d40058003000a37b412a83db04f22a3a01ac08b0026002c00180051bda15ec2868a990016036c1f3803514c1022e0058003000a37b40588aa280a700940058003000a37b405d40258532027c009857b0016000c002825507b60a4c00e808b26b6041429280530d0a0b9c05580a30122572431995050b4a009432885f70e02030c062884f058a382c1dd940f0a6e156c311815d0cb621bc5cf816107423c3442e83430c3210b428e40918156004c045800326b613945ec40258006004c9ad857b0122002c14995c90c6654142d285f70e02213c7058bd9281e063429b80250c46156a051c0ab000600140058013003a5d4405140ab8006001400580db00a7004c045800326b62bcc055808b00060014079800b00a603c471680ae81e3002c1fe8003000a0954017859b2b92541432880c301e20b22029c0f3011602ac00583fd00060fcc009857b000a0954149803500a603ec2728085181903ee00580032b9254144318651018657e2055c0130116000c9ad8005001600740558be709de47ec05140ab8116004c1f980030af6002c002825501e600bc2cd83fd01565e142d295031d62213c0618651289e03c611d823d01e1022e0058003000a004c00e808b01b6041c0c88d3b1979036e1ed80da8117004c00180fb020e064465e84ef0115041e00e8be881f703ec0058003000a00740838e2d1789041e00e83e5002615ec01a8c2e81b7444433982e707fa0c5406d40fb8016007460480b180065d4400240ab85c6368a04fc00b11ea000c01e80b1013e04842ba80ab1cc213d47d78f6d12cd027e04f80fb0162000c47a8121007a002c08384f5138604260dd8250820f000c01e83e702421fbc4df40b1800623d401e820f016225aa07dc003029623d2058c00311ea021c04f81210aea00f40ac80a7135e411c79a800b00064824427818b1e59027e00e800311ea00f44e34053800600141ed817d013a488c0b180530ae6002c12a83fd04ba011cbbe86ff04f61bec9c882e72b45010e2c792e301da0422009c003000a00f48c1400b95b6010c00580ef013e004c0018597016209bc07d84f3025a15c48e682591622457cb5f80c3020e190c09c412d8162002c07d809f01de09bc2cb804301e603dc1f8857d0026000c2d195432af6214432886ff0f7a14948af822720e2030c075812d230604e60018a0509d60184167963e825b000ca2d8a290a6a29140a385210ef23a541cc944681f7000c07d921301ed03ee00580ef013e02c413780f70026213c4288e070f7a59ac39240b18016010c05880f7013e004c001964f0197214442d87bd104641c4bbc8a348163000c058964f008502c600580ef0aea027c2cb80f707e215f40098003109e216c70388230eaa5de432880fb019613cc8af8253016210d47694107a1ce10d412940fb81ee15f41f88003109e381c3aa8651013e002c077859701f6543c8af80eb0212041c5884109844e15d423893dd089215a4b7785110e99041e07b857d07e2000c4278e070eaa194400580ef013e165c113844522be030c009885b10465de432b86590ea62144292883d0fe6010ca2d870117f22d1c0a3853b0a42093416781870dca0a8411c85be81f703dc4278e07013e004c005885b10465de4065d66b1809010e00580ef01ee15f404f80130006010c13791f527262332021c00b01de03dc1f8857d013e000c332800b01ee0fc42be809f0026000c6b489348017002c021809f019603dc2be80130006165c07d87790212041c8ff89732c6e13cc12c852905e204b2084c00b008603cc07b857d013e004c0838109230604b60019175130d042606389b8820f002c083895c81f7002c0218bb301ed002e0658003000a0f4c04f804301e60fe407b857d00260c642cb96cd26da084c00580c302120e8c855909b29920b2c07d805f2b46598a084c09f0196000c002804301e6460c08380f70026426c1b389f3018e3082021c0cb013e47d445b80cb013e47d402140fb88e203ea021c0f700060014065909b0085032e0658109025a000c16980f70afa041c1f885e912b904b64d781098196041c001809f0026042409c80f3000600148c1809f0b2e03dc009885f09e6190c51a80c7025a2fe209cc003013e004c084800301ee027c0098a3523fe2fc2065c107019603dc1f8857d013e004c0018139135e0f148e088b7041a5bec328967924be226c1c287bd029a2574152942d137105364de9181134904e60018121116d04b612c86c504a64eca065c0cb01ee000c01e80052306027c2cb857d002604e41e291c1129613cc09686430d8a) (ReplayFast.packedGroup 6 0xc54589991bce2e9a01ac005007647d401a803b00060014090802f175601ac379403b805e2a3c0178bc1006a00ec00183f3000a1fbc090403b800600ec01a91c7005e2eea01dc02f00060224002c03b0afa0014017802500060afc021403b800a00bc012801d0006248450f86cb1665001601a802f00a600ec0059183000a000c4cd8d1f238e0e9c3218a8f01422e7a029c03900a6001401d802f0006018c021806901de01dc07c81ab056e29a203bc02f175501a64ca81ab12f9001601d800b00060014ae88003000a018e01d802f004a002c5d580f51cde2a3a029c025003a00bc00580031242287c5d680f91cc22a4201dc02f0016000c01c8053006a15f45e0891f09de358c59891fb0075014e01c802f01be010c5e0816b1755010e017891e807739845474039805e009450e403581be00be0058003005e00d401c80530afa00ec1e685a3109e21443de907100860ba403183ed060a550c40686510496413c03b4063800600f44b1820d2bd6268a021c57d0006168c42887bd20e200f4021403b80a600e401a8003005e0094005803b00c60e9c03495eb13b901a601289d880c700948fa89d08077000c017803d00a615f401d40538072000c017800b014e014c83887bd10a2168c2bc8dd70175014e0178039000600f4005801d12da0834af589c0807300d4017805301e6018c0348003004a566c8e38039144d01a60798063000600f4012895c80c715fc005829300060f340ca85a3029204fc4278851050a0c42029c003005e00f4012801d01a20f340ca8143138d00d6001802f006a15f402985a30006002c14980f3109e21443de973b2b06052409f828520e200f44b5820d2b9a26fa029c02f00a6018c8fa802513b9018e005802f00a60ba401a857d00060e64a1d86bc80a700d42be8003005e00f401dc09f015a168a01cc3f300061d9c0904035800600bc090800b014e00d401c810a806b029c1e68003005e00f4005801d00fe00d40a18195017657346144039a0e21ef442885a3239a000c090801d1ec254aa01ac003007a00744dd89c1066657344b6402f800600d401780390afa00ec2d188510f7a41c42be80030b46213c70388b7134e45d482f9183130d010e4d789a7070a3ada01dc039010a00d401780250016000c4ae88cd14520e9c588803b0b4e018c24b403b804a0e1c1f6857d0006213c4298e0b1c0e1ee4b3f875313ba1bfc88e94aa807300d401780a70016007400189c717d2123cacd817f242e2b02017c00b003a000c0028013005e0954904884f1c0e00e401d83f700d100ee00180132412213c703803920be035c5e740398006004c904884f1c0e382c002802f0016007401c82e307a62fa492780428073000c009920910b6208c00e800318120ae45f44035807200d403e803b000615f42d188510f7a41c41cc800b116e45d47258986807700d403e800b079a007400189c72d7e050c5888195293a2b0201ac0350073000c01c857d00a600ec2d188510f7a41c44bb403b80a600e404f803a80a700e42be800b07fa000c002825500fa23d41cd805307ce05ac07c82832d6a550c37f82cb0ca25304162889714c6022c58b4053810a000c002807d00264824428803911ea47fc3de9583027a5cec041800b17e2014c1738643051650840d0408b81c608fa01dc025146900e600e8003014e00e401d80a323062c44045918101f22b02051c01d00065b0201dc01d000622e449b80a32d7e135a01cc085014e009446e800b003a000c0028013241221443de973b2b06020c09e803b00a60b9cb688643051600e40d040a3803a000c45c8de711c9021600e8003015602142be85a3109e214470387bd00fa028ca168296815b00940658958810b0074001894f014e02b403f836d010902ae00180ab0afa168c42887bd00fa50b458640a187fa09541e98e4f078202cc050831301d2363c00a40ab803a029c05580a7001601fc58880a30afe527405d40ad814e0074055c013018e308a053c02501a1028e8c18013004a000c2d188510f7a41c4ac1942d037245d44c1409f878a009400181410716254a03fc01d00065afc03f408b804a00740018a37126e2d248ba800b003a39848ad4085a306004c00e907105ea22e203fc0c7137501f601289f280d30f4c171930d008742ac1c040358006002cae58004804b009404f800300d202bc01a80a701163cdc00580db01de03740788141071215f454780fb173d00d601a80af004a01a45478025038a01f402180f7001603bc05180af00d2000c92d91cd015a2c4203ec043014602bc0128069003a03bc005800317560f5417591cd2e060602021c0f70016007401280ef0146496c0578069000601f40218a9114d215f41f383c72dc5010e0128069015e002c07780a324b603dc03e80ab176a03dc005802501de028c34281c500fe0a4c0428042815700740018b3315760cfa03ec025015e01a454780a301fa03dc01280ef001601f41ea80aa80fb02bc03e802481fb002c00e8025015e01a40018bad07aa0bacacd9703174103ee1f9800b0006168c796846728b9028e057802501de01a40058003014637fc07d8a8f08b22cc207dc01d000624845488bc315760b7c79640a381ee03c4057802500d22f045d58a8f09de20dc0518bba81ef02bc0128069123d03c6057802500d2037e00e8bc4815f)))) (q (q (ReplayFast.packedGroup 6 0x5cfc76784db00c601346108c1717ce023c97c86210431013616c8069181e2f7c0478631070a0132034d6a91032381c88a86531c1646cc062940f0082206c41582d904322f6497492fa80c7001458880070b0e15bc2d787652d52206416c83e50eee003c79a95e501363c1202ecc1b185e308c04780ce80a74fc405c404d882e207c3d48791021e1a8c22f8d3e808f126c315403ba10200ec6ee845d1b8900ee2309544801f0014588800f007331ec003400f87b600145888e8f001e095401c80070b0e15bc76790bd1ce25cb42d784db0022069c04187771bc200ec1ef804d0e6a19440f2805f11ea2bfc023805185be2c5a023c6ff0eca2c6c3a893a3113d00ee888914502f25dcc00a40399d1e0f6c39181a9008e407c04e81fc801f003c0028b1100721c8c38d840900a200ec01ec587216500ee0028b1100721c8c38d840900a2525c38a871f1d1e37fc1ed841920e600eca5e86dd007a52cc21e8062807b52f473a403b800a2c4401c87231d1e0f6c5b48179007a0da401d81fb03be157cb76806c807700ec0ed805c807b000c747800516222da40bc803900a21c8c38d81e103ca00ec02796ed15ca4cc49f3803d005e1abc56c8d071b2d01460028b1100721c6c1ed80070ade42f400887d71e2a01360d3858f0b5e112cb7687350ace52cc26c40399d1e001458883db246600e4a5e8051009a37f40fb8ecd203e06a40eb8069227e10240294069800a2c4491980390b1e01446fe855f0a96407c25e83db03ee0754738968d005d00e60028b111d1e0f6c5b481790aa2459c80f81fb089600e2031c0230e6a1cc4a3582710be1014e1e086d90e8a1d1c91a92c4809b069c02a8550807b2edc359933080770f6c0af81531ce900e60af815317a100160029133000d00160028007224a001c2b790b5007200ec01e8007000a5cb429a804d17822f1459887691cc22a3cb5496b10301013601c891e807b001c2b790b5000e00147088039151e5cb429a8bc51cda5cb42b78bc10ed23b3c01e818080772eac01cc007000a4494003856f216a001c84380071cb200e4003856f000a013439d805312c20c0401d81630832450c29783b5282200cc78382468077001c029803b0eca00e4b968b1b00d25cfc0314069800e014c021d73f0085014e003876500725cb40028e1100d22bfc42380531032381cb514069800e001470880392e5a30244a78c2f05be01da026c0070eca00e40028535009a3984035973f00d2010c031c64b00c601f45f38b3b17b22f7c31886d480fb22a405a81be8087192c0218bf10daa2fe2035c163228650440354069800a001c730804d00725cb40348c0880d722240f08277038501a64a78b6105b201da026c0070eca00e4b9680051c2242f4034804d00922bfc4238b1b00fa194416182cb00d501f62c087551146208c029c06300a62f9c4548abc80ef2fa42e98ac080d3001c73690bd00d20792035c1bf15e501a602c973f1bb1018e495888f11c5014e1e28e2e808730145a3863117e100e6003839b000a396401c804302c639b42584043800a001c1cd80391cb215bc76785890a6a00f40214039911240fc9f9815f02a600e2021c0070ade00144b0839b07fa14d413b94111f7a079c0af81f309263a6c0fa403d8b120ff42b783db04aa42f474d83c1002208ec07685171d5a384a01cc039002900ee730800480730edc9b84025a1721052002c007226600145b38007211200e4003972d0ade44cc00280251b225c74baa8bc516621d945e084e71a2d009601c8007000a00ec01e8039000e44cc0028a8f17563cdc012403da26639c46ff8083151e2eac5d880c905a638e201dc0072e5a44cc0028bc48073001c8998005123d00d60018bbe800b001401a803920ee1a342b78d912e5a5c74baa8b7517021d945ce8b25037d00e60018b97006b00d4002800720ee1a342b78d912e5a5c743b28fa709b600ecbaa8ec305a600e42c081bf17ce2cec8d18bd8807330bc5b08be91836023c1c28038807730246028581211600ec7618bf0807722140078b46807318c43ed403592260014017856f2e3a00d4017856f000a41dc6c8972d125634643b281bf129d00d6002802f0d1a24d2017c003129100760018aee800b001c8748005078a14d40fc801d12262e6454182df0b06174c5ba802f173a1da420a839b1032039c703884b21b602546a3402f80060074b968b96803b00141e2800711ea00bc2c0801d14c500be003802f2e5a2b02017c8f5000a0f1400380258b060076b3992b4800b00148448006800b0014009ce59000d0016002800321d2300a002c00500162a8c49a8b8117e2301406482d7002639b48a1864b05fa4b1c5a38631197d004e602865501922fc42b78bf92e7e10ac7678dc91989002e0018c02800b000c0029581211230b2002c0030009001e0018b14800b300cb968c088007002c730801d0006001400381590016386c01e8013004a00d40178aa30122238a01ac00502b2004c001803d000e002c70d935b1c5a2f3c07c892a805f002c00180051c5a001a012c02513ba00740018005000e0564005802500264d6c7168a28803b029c001800502b200f4003800b1c3600744a78ac101f23022002c005006a00bc651800a805f001401a800b007200bcaf58003010e2eea01cc00b006a000c0028121005e00f401c80870376) (q (ReplayFast.packedGroup 6 0x2c420a1c3fd0289039e1c880e68197047c06540c789fa031a057c025015d029631580a482831da412440198816006209fc1111c5104e63528fe2807b03cc01e4135a40a001a098c4891e4d04b69eb8006824355dc951410f85f2009417f410b8ee21f92021c04319e504260488abc820f58c40e0410585b22bda07fc1e7038225da04ac9eb03920252056c1df015903f62418c1701fa34b46a6869b1abd03f607e86910d26349a07ecd411a56352c07dc699192d015e02b837881f3324c07c8c8d04ce327207cc26504d235d207bd3ed02e503d63bb879c81e30e9462540ef8792103c40d87bd019a4754a168c0e815b02b44bb40eb8aca16ba074c0bd01fd039e18683f50bc903962c285d481bf05dc056407780ee25da042c06501090376a9a80dd01be3182064c0c9065e2f52071c56b1fba414203ed05102ed00d6070803480ef05dc0e0403589f20492017c56d08e2373a00ec94b126a1da44a740018bfa0002005cd031b6e072c6304003a2f6000c0d181e503c20394a9180eb1cce0dc4a6c95a6800748bc97594d907060e6c1d081a30b26038c7ab901f2d0e0dc4017800b003a01dc01a807d000650b471b81ae81c71cd40d1917b000e41642d9855f097a51b206fc45518cd037623088e681af157c80a40d1876a4c22065c1151f1e57a47cc40c9865e060c55440b98eba27ca012c2ef15fe02e4003811f215a009417282cb019216cc3b289770b1235ec4f983c903f24f0458640c9817204540039379023e212430485b30eca009472c89770b1235ec06d90ad02320bcc17282cb29a24234b2491f71e3e35bc78a913b07760ef4147961b005608c40a88ec92ece120c6ad8955082a206c3de80c9272e27a2064cc0b17a61c2460840b9804a25dc00384f90b661dc40038f4b09f216cc72c80c905e60b94065873f0fca469478080b92059032e00384f90b1235ec0648e5900f600ea064c025000e42b42c484f90b6635ec0bb81c10e7e25c46708cdd08c2310a056ccdf18a2071c6794025800e0bbc57f80ad212a1d9427c90ad004a0b2c1f289f30792105440c881b1c161ef406440ad815a298a064c3e52b0e07bc041813d0406048a062c56b000d03067a58006804b031400381150232047c03380650b66036c52a86a1004a399c2b5850f0a5a14ac39d86f503c210fc0649092804b046408a811f000e031403382f305ca032c00381150232047c06d8a550d4203440aa90d705ca0bbc0129439011100960338119000e424c21e8115023e036c52a86a101a204bc7d88131026605542d980c50182435c17982e505de0b2c130840904e2035c0128da50b0e153c37f8d1d0e5a1c5438f85f10b9a4de4973865107860374701875081bb120c60d40d785de2bfa068c115000e047c032811901ae078403380db14aa05e406840db8ac23ed206bc5b300ca1cd40ec80cf01a3212471f9378819f407c76740cba186031c6b7887c81930a0413a81150232019c17282ef0196158452a86a11f3a0322065c28104ea001c08a8119023e0b941778efb0b5a159452a86a10193066c09a94e8818f15b4a0d90d2818b001c08f87710b650306003811f227102ee3b8858b20a102e678a92dd25ca4d3c70291ae816b44cc4bb409b8ade001404d40afa19630e2056c04d000d02ae04086a0814f366c62d40a5aa6217ca051c4f91af502863b29058809b13e4a6c804c813f1dec814409d9e320ab4853409ba0b2251a04ac68319fd024e5b08c2f0c62306a048d30f1559023e50187c31475022e00c83a48113006457f40879a3a4512042c1d91fcd01fe6a9807f1bd2370203fc45508a100061aa86d30cba1c3c000888d0fc63bca001c00315b101f60018b0880ef000c4f7406b80f20444a2f4069acc246da01ec56f1c4e00f2031c783006e39fa02ec4052069014e35b864a808315bc91e4019800e432401289f30032010472c8c1b0fa61b82020d0af185d006601289f32d7a00643b482db07ce534cbab40198ed20f1c857858100a6162427c8e591af6010400c905314c5006616d8769037e01a40608bd917be00645ba404184c22a3c020960f20a6024c3f58b6680a71da4ae188191c16381c8d99115018619449bc40419cb22ec2012c9f3004a30a402e805316b2010455c4053879216148e08b9500a60b94566405da15e3092012c02516c227ccb5e8025008201745e283c91b4a162427c90951af61d945ce8c2305aa51a2012d6bd13e6009427c804d97523d2a012c06314ee1da42c083e7079201ac27c80e1009a21f416582b505560ac4012406b879247045934069955a1da42c08a8315664cfc283889b1142203c3de847f20a9018e2c0805d0792470456d405d85ca014e27c804d9e9603847c7887d024e019471f4043ac06356a020c4f9014900f601e8e590082002a01ec005162200f42b98053259d00f602080051622010c01e800a8087000c007804100862c52020c007000a2c4472c814f2e7e0dc42c3856f0b5e1ddc00780410c962ab45598abd261e1b52020c007000a2c442c3856f0b5e1ddc0078e592e7e01045aa8b4d16ba10ac16f83011a4501060028b11000e161c2b785af0eca5aa440d882b1cb21ddc0078041176a2ec4b0792fa8083001458880070b0e15bc2d787652d522064705972d0eee396440d882b00ba46cc062940f0082003c703911505b2) (ReplayFast.packedGroup 6 0x11342c480fd0c1a03540b4837c80ab015407140838eca02fa001c0072212000a00ec01d16b9000e0458083000e25dc001873f2129000e00380a1215e043c00184f91e8a00ec31591c4820b423ca0b408b810625dc05083a101162bfa065c73f007502e63c180b8817f03c401282cb016e0424047810307ca342a05ccc691b8e114c6ea408392ee02fc0808007215e04b4050810f019216cc3b280cb01c2048c04180f1059602dc42380b88197001c06d80a1004a045408c806700ca39049bc86a102f20ad4155810503c102fe4bb80f1004a032c08c81e5017e040688480068197032c0804105aa5e0f7474140cb800e032c7a5410192ee028400390af021e03c40f280ff214204bc2ab810081fb048c07e957e820313e409140f583ca03fc01d812f28f503c600390af0142398408740c989f2001a047c08f140a18c451e40b781422bfa059c55d0abe3e4a058c62b2c2a04a2052c111020d01ee6ae85a92a2501e6391961880a30e5437c9488808315b46c84015864233a2008c011002a01444bb806118960104270807a80830104008807912ee01840288bf1014a25543db89e880f7004400a807b1ac225da052c0a51619010600883a5000e005403d815b00f225dc1658fa70ade01849458c4f00823d0c270963101923112052c015002225dc030805101e20054008897700c2014462e86f90632146403c833700f6004403c897700c2005463184ed09c20414052407b802a004403c8977016201ec1d28aff066e1be428c831900c20b7c16c80a598d6315c2ec821d0fb21f5444088650dd616ec369861718da1cdc633407b802202c41d2807912ee018400a80b3014a0b64582937300f62b42052c0b3002201e44bb8061002a0b2c042811b014a4dcc57b40b3800e13dc08b40b1802225dc0308051002a312a03cc00709e203d408d815304aa15b416593e12b8a3d0c03c8b1080a32bfc0088977081a0b7c003801500c20e24578877718a900560798071002300540088f25000d00560a6805115fd00461658011000e053400a80b109ee046c0a9802f019e0954b068c390d560b0c1608cd318fd02c60088100805f12f40ac4015859613c427b80150236054c2f3825519ce0ed40e88f6f2531005616591e509ee3a14145811a8023001c0a6803d01e605740088ef90066005427b84bd005e00c68d280ce805f05540a6815d002a03cc003803d00224e7416580bd098212f477c80330062057cb1294312ae900560ae80f3000e053401e815500224e7416580bd2cc23b3405b8ef9006600c40af803b286216cc01d80150d6a469200ac76502aa03cc16582892c4a0ed43398aff05be02c47048a60802303cc0ae815f029a001c2b68011016600cc08d819d09e2481435a803a802303cc0ae815f000e055400a801100aa00ba03ccd3701e64dec16f80b115e24d6c530402f9efe13c49028d650216037200ac56d02be01e4785801509e210e40178133026e145428781e302c23e0c226803b0b825c920b0d20509e21cfc06e415f804e4b820aec007029a00f40798d8d004e01b4b30804f10b1056e16586e882b3395c25d82c2800b0014588415582a205347308152820331440808c8482a703cc44a813a829b448c003411b82360b7416f8ac6823719fc57e411795f20b7c58540fd8c12132c22680e3aa8e048a050c0070ef64252044c589000d021627b80068093012400340759e26001a035c56f000a4164588404989ee3c4a022c3d1073a44b200ecabd149a0f94a69401787fa5862006c3a302a2000e00381d903b60074006858d1f62045c108804924e24b841da83bd080600b4013810f019e396400184bd050e11348cc80fc801b001c006802d002e396421e4017800e07640ed8f85008a2c44021873502a5003600381db001a14bc39d80e2801b005c00381d903b600340358ab30a361cc4588901f20b101ae39d851b1565003600e80cf009e001c0ed8535089a3d4c2c485c90b8205346a98d5d014212cc2d484f9001a055200ec00703b21cfc39b85890b5e407c7d58144802f007400b8045000e07642c48e592c2a15ac2d78b110e6a010a022c02d000e013c76f908f00d9005e00e8085000e01140678017009e38fc11b85891cb2036c03584d4808b00740ec8fab0e6e051200bc01d010a001c0ec80170236022200bc0cf1622354c05084bd009e01b400b8f531ab6212c6798caf1a3632140c6818f00ea1f8402241558e7614bca8d8568829b1d942d7856b0742144a067c1551aa5028669f845b1a9100760a8800703b20e0c1cd814d025a395c050801d1aba1cd40678d5b09f212f425d894b126a253c70b891305860b2c20b88191c16503c495835f1a3500763b290950039028600381d9025a161c0a880a10abe3c74077cd371ab902860ec800703b639647c283a102a202141c180a115fe0f940778c172cae2932077c0f305be03bc4f941559bc6351a0a9c73110fd054686c8006829f396460b414d8b0e153469a855f0b5d052e2b58d808293162426841479c7e03549bc411b80ca13e47a580d72a3a1a8406a8b7281d71584075409b8aae390204bc8271b81021600381d903b600f44448027010a001404d8b11200634d2042c1db0ade07ec1db88890236025c06b808482772bf447782d715ad045e2c6821107763ec403381171f36035c09d41458086))) (q (ReplayFast.packedGroup 6 0xb2026c2550112493407892630e72469429780d10052055c7dd4045a4e200b602280d1224100ae7e496c701261cfc07f40218d821b0c0414019804a115c22e8dc0802b008400c80830eca00b405f8087009a01b4894802b00f6036c01b811f017e0134041800d0e7202ec02a8db91a220d1457487590029008601680bf0096013ca36855f012653840674019801a34e4006806300520784048802b038a351c2a18e570a9200646898cdf0042354a04ec0af0e91008619080210fb2202c68d80cb1ab5006605f8605013a021430e8019025d018e05f804d00d9011e05f804d018a142c2f78a1900d900b605f804d005a17bc800402d817e0134016800d202202fc02696c303aa51b406b804700c5035668e812f12f102861e48338806f034c06a80a1006e035c05f8149007601340ea854d009e44a20a4c0830176034c03291a481970d541c640a181a6019404180bb234a035406980650106032c05081478eca01ea065c0d300ca0354a9880ca82831cfc04140cb83ce032c0414037806e128209ec003060104de044804c826734fc6a3844f1a9104be2ef80230e890146688844f1ae5001e0288006801f003c00340198032001a03dc07b000d01ae03580068247052c00340418082001a08fcfcf000d03ae0758006806b00d4003411d9e06001a03ec07d000d046e5708006813f027c00340c7818e001a06bc0d7000d036e06d8006823341640034117a6f2001a031c063000d0456869800680bb0174003403d807a001a089cdef000d042e6b38006820f359400341059f3e001a080d655000d03f66bd800681eb417400340f1a0a2001a071d0eb000d0376448800681b3212400340d59e8a001a069cecf000d02fe2c3800681771ddc00340b989e2001a05bc771000d02be3bd8006812716bc00340878b5a001a033c5a9000d01962b68006809b001c02690d30006351c0648d7b1a9202c42278d3e809b001c8578007016e13e484a876501ae036c7d58f45009a181486980671f8e01940438d1d23361ce430e87710d42153c05780d502fe07549e3851b0ca235545598f47012502de00390d3000603242d98d7b0b5a1d94058807a816b42bc00340a38146001a04ec4b31dc5025e2a4957480173a542a8800b162222c4229809680ab015404e893c8167000c0934033800600b401940ab9a72072c67940a18bce110a04ec4df00aa252a04dc21709062d32048c09b073658cc0488ef08137001c0d484f901663b3a048c44b2252470a028c39915c21dec37c96ff00a24b243a58721285e1872019c0330251003e899800e811f2b242158aca81170324041c5b3000d02066ef8dc7089e375202bc0030251015627684e1182d014e7439334804b370c63184531ba100662d485688007000c5888007215e001c7a5802500aa192c6aa812d0abe0154003910900a600642c380f1014200941658091011e02dc04983e52a96590420a4055ace2001a029d0cf000d00660508aff000e442400c80a1003b04b469b4019804a03c400382cb003a053a00bd0fb000d000e05b8019000603c4003801700a608b402a8ab30a0e015c6df842b14b9015e11689dd00ab4df43e487bd13e64e5c5864053800e3cec00cc055000e015c08c888b00320094041864b1aa90066041801900a6000c01280b70126023c9be8ad10f92382c3de8819246e050460b4057810601540018053030a14d40e280f1000e026c06480dd011606f4438830d010208842d981c10e721ccc78b824500ad020604185350006014c0c280550136032406e80f1038a022c2448fc7004a192c003888b0906305c29a80f100aa000c02981850032020c04d80c9011621c4012864b013a02ac04080930d163d1a040c08118d102ae89c8006813b0094325800318c636e46ef81cd016e024c3b480be8137001c27c809b0076181499a8d011a0a1174623409b820a001a045cd031a0a115c623408381422bfc00380550c3e014c001802505964df40818e0b10320ce43b285890b610066003858b0ee216c405b802500aa192c045853501e2000c0e28007243a06f400c8053030a0b2c0418cf68117001c2b7888b023a5712041d37d0f921ef4081808f21fe4e5c1c48bde80ab0b2c0018053000e009405080548103115c6ea405595fe3cd49be90ff1c160e241c58819173e2f04598921d02822f12029c0f114c5006605d800680130024226401788e2001c2c484fd240a1aec35891e502261352001c0071cb2001c4bb8003002e13e400380db003204040508025215e0e6c08783dd00a6015408a80d301b2532407a405587fa048c720809d0d41014e00381191fb203d200cc10100a604647788019016d014e0508007019216cc360810f07fa001c06d85b307361ccc15390a7238a04540554017800625dc00b8065023e046408a8007004a035c06d80530d42444c14d405387260c340408e41077a0ee4a0381d52755005e4bb80030726001c05a81e501fe38840d481a503360594889801710e601540298ffb10f9014e00385b30eca04f401280dd00a61b0405f80b880ab03fc09e80a1004a001c08e85012af2051caba810f00a6026c05c808301d5005e1c9800703ca069407f91130352388405080550a0255e40a395750036005c08740558726001c0f281a501fe444c06d81490726079407f81650352212c003802500aa) (q (ReplayFast.packedGroup 6 0x740008067088a00cc00984490992014ca19801e804702fc01180170176000402a8d48802f00ac03a800100560e6401c839f001e1114019801d026a12f44bb8fdb007600fc00b80de807f31342a18f4f20f6048cb80403b80021114019801d099100ae0a8812d01dd007601d81510e7e04d48d2800f00b61cdc1d0800d003a34dc00080890b8a1d7c3ad805d076a0ef401f810f0c761784a7280a6803b000402d803b0e7e04d40078151234a00346aa808900d61cdc302861d0bc6007474a8f832cc2018c3af875b00ba034425d802b10d5018e007805f82a234da00ec03b02a2016c007801c80b71cfc6ae403b8076006439f897700c2315439f8019028200ec02d8135234a2c146aa897700c202240788ea926e6376425d8c210d12314a02dc73f009500ee39f803a80b3000447a403b8076020a02bc00f12ed00a67d68fa3005101467ad8532809f0f441cf83f5061a1c8c16880790242465a023c08901e1010e0db8414805b4f4c4f94015826e0054027800d2c15005600a802d0e6615440a2402d802a004c010808902a2033caab849d087a3a1421f804d0bd63564689800d03c234e42918323096a4d645e04015810602e400a802d011203c4b0a80cf1ea600343a4402d82a200547d58b110152010a00ac015023211149d0400f801e01d2011c065010d003e007801300a1003e06e800f001a011c7d58023005a402a028c00f008e003402880cf1ea60272028c089001e03d4b0a400f8026003c05783a3013a1d2c0f381e50a4e3decaba400f80a2054405783a301ba04bc007861c80a31814023933502f5011e0a88047015e0e8c097902d008e02bc08c855f02a23474802404780a2004c023800d015e1d2c52f8015088a033a028c3a303ca079c0098051013a1e0c04b405183ca069c05f80c50a160a44a64404d8026597a025c085010501164b88c788047177c01180af0e8900ee06488f4806f46d48d4403580ca024a015c0f305ee03a2014c1771dd60f44993400380e6000c0384027860238ec087401f8f0602b200cc0710003022400080c9000603f408a80b08003032400180290106035c0008019024e015c01580bf0e661cfc2a7963101fd000606481330002044406380c9010600842418029000640e410b828b1699000609b80c9010600a400f8003007604940159039004e1ce429a8cb31cee1ccc39f8ccf196e33440008cc28053032404181470181007e00f8037019200d403f804f026e412a00fc0c9005208d401a803700fe013c09b80c3237e007a01ac037005202d400180451d4e012c7d5853501161ce4399873f006a36bc6d68d0d0002365201ac0b5006a030c0268117002604e407d8d54809b032405a8045006e012c7d585351d4e00a46b880830e721ccc39f8dcb1b9a00046da404b8186032406c4045818603243028fa8806f030c01b4029805200d60648d48805300d422d8d530052030c01b86052072346c05a81370192000c73b861d2336009c61c84ab013500de06480b2806b00a406180c90006360c093861100b6000c6cc80f3026e00d46e2869b0bae35c40378ee5004e0a4c3d68c98806b04dc0018e771d3a009c01a4029816a0324001807f003207a409b804b0052360c7d286071cee35c48cd80270102362c01b40298096032400c8137000601fc05a844f1b0a3e943038e770c3a466c01380290bbe30e425580f90089012e0648019026e000c03f80b51b86361c7d286071cee014430e919b004e00a413585df187212ac022c52f011d00ee6628cc7089e332201bcc9f1932113c64d401f8192000c079804b008a3ecc01d8265006e3ecc22d85db003d00ee0018da708b6366201bc04d1b89008605d80208063122476b402585aa23a2010c021004a49e40184025804a00840e8844506fe00ce00a80708043008407f90450066469401d4033804203fc82281d100ce376402981e512ee02ac62840218e7e00cc01d80212a6100ce39f81d100ce54040199045099100ce02980ac804b03240318025011200cc3b280c100f6035c399854f0055009605b81d100c600cc3b29335018201ec39f85dd006e0384012403783a2000c060833b1f32192c04480a3266a00dc4bb854900b20294094805f0b9646943a340638066018c03f403380662262031c1390239017e677806e809b01346c1401f9b8a35dc6668485003d013622d85f50fba3312025cc9f1bba368466491ad1b0d011664c845b194900963238f6f0c4d0066012801918be113c630402b80063eac7c1812680430314069400f8c0204740838089008a019c0158765005a008430386030006018c08783010e72003c034804d0006041c08e8301001e01a40878e610216003402f81d100aa0b2c02580c301da4b849389129259a490c28d83c3156601b4086894280db1e943d387a91c161ef440f91b306721afa025ce610b8e17049f38e13200a050c588804b0085018e3008107023a0224022806700563762022c02d0042000c18085c10c02041c0448093018a10ec01081d1000600b407584d900d604746ec8003001a01a49388d1524860f5c095402d804218042e085c9000601d405783a301d601ac68a802d0112041c26c8101234a01a4022404b80964284036402d804201d41d180af1a2a18042e085c900060e8c0f3902503ca02bc0758089020e136408091a52c62) (ReplayFast.packedGroup 5 0x43b280030016001c00280090e91001e0018007001e002c3b28135000a003400480ce801f002c0968765026a00140068f5309920026097800e8007000c02f40078eca011a000c0070002054403280551aba019c6a440078012004c0718003000e004457f8015002e5dbc02c4017aada01640c98a50802b054402c80070026000c004801115fe005452683e70059005602c815107ce4c1c9e98b988023000c57f8e6101c6004400a8ac100b205441f393d31579005602c8151260a1ef440d87bb011a0014adc80a10596005490c943b17cd005602c81512b7230ba008ce61000a038c4ee801112ee29440a88a4d00b20b7c0728a2907fa00541e281031c5a287200ac015067205fc0c288191e522c4482094a1061a05da008c0e314a2000402c8005002205fca0787c91c161ef440c96a9140a00541e280cd009a0264ad08a44802b054402c940f1c16206419c82df14990026009800317e201640a880070026305c00280e312aa0b7c0048e61008620647058015002205fc556940f183500560a880590002255460b82df0086207c3d48005000625dc03093b9002e00540388c4b1c5a14fa00bc059000225dc0308229265500260098b8902a2016460b82d70526000c0048d28800f0164003801900b2001c4b78976801f054430e400b816e479a004c151021d001e007803c8007001404480af01e202240008057000e02bc089800f00120544001805102ee3d6c014809f1ce6035400d800a800702bc02b81c1001e000a004c0af001200340678001011202740578113001e002400b80511ef63ca402b4017815e00342644009811202bc01a4007815e001c391809d025e1d140a8804f0c3a1814082812a800f02bc09a80af000e012c00b400781120004004800700ae02bc089800f017a5984a0f80e726c203dc04a4017815e52b40448009000e015c05781131622192c00a8ca70212061463e4015800200da004c0890002015c1fa80af0226003c7ed80090236027c210807700fa0f4c09f80370089001e000800f0062015c0e08089001e1224057811302623b240248006802300540f2400d800a3aa4b80874a801302bc0204005803e001400e9500800b001400e800900321322004c01d002e008c0028085011202e425d9417018a000400c80931aae31446a9802112ea1a1c6aa40058002005c00680050046007405c80092cc211342e08f7d099100260118017001a0e841cd801d0992000405c94210976003c25e808510960044017813d004e034424c81d100110046007810f004a00446944025801e043c69480011296009409d4023803a53d400fc00d0031005e00b80230e6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38857 : (runProg 6 (evenMask 217) (s38857,get4 s38857 0) p38857).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 43] [12] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 54, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h44 h46 h62 h80 h84 h100 h103 h108 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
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
  have u36 := (R (R (R (R (R Z5380 u20 20) u62 62) u84 84) u100 100) u126 126)
  have u13 := (R (R (R (R Z6321 u16 16) u44 44) u80 80) u108 108)
  have u77 := (R (R (R (R Z6322 u16 16) u44 44) u80 80) u108 108)
  have u61 := (R (R (R (R Z6323 u16 16) u44 44) u80 80) u108 108)
  have u125 := (R (R (R (R Z6324 u16 16) u44 44) u80 80) u108 108)
  have good : Claims4 f s38857 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3572,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z724,Z5096,Z724,Z724⟩,⟨(R u93 Z1592 93),Z5742,(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u113 Z2602 113)⟩,⟨⟨(R Z244 u77 77),Z3847,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1136,Z5231,Z1136,Z1136⟩,⟨Z1934,(R (R Z6935 u16 16) u80 80),Z1934,Z1934⟩,(R u103 Z2833 103)⟩,⟨⟨Z365,Z4806,Z365,Z365⟩,⟨(R Z1253 u84 84),(R (R Z5372 u20 20) u84 84),(R Z1253 u84 84),(R Z1253 u84 84)⟩,⟨Z2076,(R (R Z7355 u44 44) u108 108),Z2076,Z2076⟩,Z3011⟩,⟨⟨Z513,Z4955,Z513,Z513⟩,⟨Z1412,(R (R Z5540 u62 62) u126 126),Z1412,Z1412⟩,⟨(R u45 Z2394 45),(R (R Z7581 u44 44) u108 108),(R u45 Z2394 45),(R u45 Z2394 45)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3618,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z907 u17 17) u20 20),Z5127,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨(R Z1655 u80 80),(R (R Z5848 u62 62) u126 126),(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2682 49)⟩,⟨⟨Z283,Z3885,Z283,Z283⟩,⟨Z1169,Z5264,Z1169,Z1169⟩,⟨Z1967,Z7011,Z1967,Z1967⟩,Z2865⟩,⟨⟨(R Z400 u80 80),Z4837,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1321,Z5424,Z1321,Z1321⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z7423 u16 16) u80 80),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,(R u124 Z3034 124)⟩,⟨⟨Z544,Z4995,Z544,Z544⟩,⟨(R u124 Z1455 124),Z5597,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R Z7660 u44 44) u108 108),(R (R (R Z2457 u16 16) u44 44) u46 46),(R (R (R Z2457 u16 16) u44 44) u46 46)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3719,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R Z983 u81 81) u84 84),Z5172,(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,⟨(R (R Z1762 u97 97) u100 100),(R (R Z6741 u44 44) u108 108),(R (R Z1762 u97 97) u100 100),(R (R Z1762 u97 97) u100 100)⟩,Z2773⟩,⟨⟨Z299,Z4754,Z299,Z299⟩,⟨Z1196,(R (R Z5312 u62 62) u126 126),Z1196,Z1196⟩,⟨(R u103 Z2013 103),Z7117,(R u103 Z2013 103),(R u103 Z2013 103)⟩,Z2884⟩,⟨⟨Z466,Z4885,Z466,Z466⟩,⟨Z1355,Z5457,Z1355,Z1355⟩,⟨Z2229,(R (R Z7447 u16 16) u80 80),Z2229,Z2229⟩,(R u124 (R Z3099 u108 108) 124)⟩,⟨⟨Z563,Z5046,Z563,Z563⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R Z5648 u62 62) u126 126),(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u113 Z2506 113),(R (R Z7734 u44 44) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3774,(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1095,(R (R Z5204 u20 20) u84 84),Z1095,Z1095⟩,⟨(R u36 Z1837 36),(R (R Z6849 u44 44) u108 108),(R u36 Z1837 36),(R u36 Z1837 36)⟩,(R Z2813 u39 39)⟩,⟨⟨(R u103 Z336 103),Z4780,(R u103 Z336 103),(R u103 Z336 103)⟩,⟨(R Z1224 u20 20),(R (R Z5343 u20 20) u84 84),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R u36 Z2043 36),(R (R Z7196 u16 16) u80 80),(R u36 Z2043 36),(R u36 Z2043 36)⟩,(R Z2942 u125 125)⟩,⟨⟨Z497,Z4923,Z497,Z497⟩,⟨Z1383,(R (R Z5508 u62 62) u126 126),Z1383,Z1383⟩,⟨(R u109 Z2315 109),(R (R Z7478 u16 16) u80 80),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3261 u125 125)⟩,⟨⟨(R (R Z614 u80 80) u108 108),(R (R Z5073 u20 20) u84 84),(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨(R u29 Z1554 29),Z5692,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2551 113),(R (R Z7799 u44 44) u108 108),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3582,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z748 u13 13) u16 16),Z5103,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1604,(R (R Z5752 u62 62) u126 126),Z1604,Z1604⟩,(R u113 Z2613 113)⟩,⟨⟨Z256,Z3854,Z256,Z256⟩,⟨Z1143,Z5238,Z1143,Z1143⟩,⟨Z1943,(R (R Z6943 u16 16) u80 80),Z1943,Z1943⟩,Z2842⟩,⟨⟨(R Z375 u16 16),Z4814,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u29 Z1261 29),(R (R Z5398 u20 20) u84 84),(R u29 Z1261 29),(R u29 Z1261 29)⟩,⟨(R Z2107 u33 33),(R (R Z7379 u44 44) u108 108),(R Z2107 u33 33),(R Z2107 u33 33)⟩,Z3018⟩,⟨⟨Z522,Z4965,Z522,Z522⟩,⟨Z1419,(R (R Z5557 u62 62) u126 126),Z1419,Z1419⟩,⟨(R u109 (R u103 Z2410 103) 109),Z7611,(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3656,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z929,(R (R Z5136 u62 62) u126 126),Z929,Z929⟩,⟨Z1712,(R (R Z5862 u62 62) u126 126),Z1712,Z1712⟩,(R u113 Z2719 113)⟩,⟨⟨Z287,Z4736,Z287,Z287⟩,⟨Z1177,Z5279,Z1177,Z1177⟩,⟨Z1972,(R (R Z7021 u44 44) u108 108),Z1972,Z1972⟩,Z2871⟩,⟨⟨(R Z405 u80 80),Z4845,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1328,Z5430,Z1328,Z1328⟩,⟨(R Z2183 u108 108),(R (R (R (R Z7427 u16 16) u44 44) u80 80) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3044⟩,⟨⟨Z548,Z5001,Z548,Z548⟩,⟨(R u29 Z1469 29),Z5604,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨Z2475,(R (R Z7668 u44 44) u108 108),Z2475,Z2475⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3735,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z988 u81 81),(R (R Z5181 u62 62) u126 126),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R u103 Z1808 103),(R (R Z6781 u16 16) u80 80),(R u103 Z1808 103),(R u103 Z1808 103)⟩,(R Z2782 u126 126)⟩,⟨⟨Z308,Z4759,Z308,Z308⟩,⟨Z1200,(R (R Z5318 u20 20) u84 84),Z1200,Z1200⟩,⟨(R u103 Z2021 103),(R (R Z7145 u44 44) u108 108),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2888⟩,⟨⟨Z476,(R (R Z4896 u62 62) u126 126),Z476,Z476⟩,⟨Z1359,Z5463,Z1359,Z1359⟩,⟨Z2235,(R (R (R (R Z7461 u16 16) u44 44) u80 80) u108 108),Z2235,Z2235⟩,(R u124 (R Z3103 u108 108) 124)⟩,⟨⟨Z568,(R (R Z5057 u20 20) u84 84),Z568,Z568⟩,⟨(R u29 Z1503 29),Z5656,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u113 Z2512 113),(R (R Z7750 u44 44) u108 108),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3811,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1111,Z5209,Z1111,Z1111⟩,⟨Z1871,(R (R Z6864 u44 44) u108 108),Z1871,Z1871⟩,Z2818⟩,⟨⟨Z343,(R (R Z4785 u20 20) u84 84),Z343,Z343⟩,⟨Z1235,(R (R (R (R Z5350 u20 20) u62 62) u84 84) u126 126),Z1235,Z1235⟩,⟨(R u36 Z2047 36),Z7269,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R (R Z2969 u60 60) u62 62)⟩,⟨⟨Z501,Z4933,Z501,Z501⟩,⟨Z1395,Z5520,Z1395,Z1395⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7488 u16 16) u80 80),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3273⟩,⟨⟨Z671,(R (R Z5079 u20 20) u84 84),Z671,Z671⟩,⟨(R u29 Z1564 29),(R (R Z5707 u62 62) u126 126),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2555 113),(R (R Z7824 u44 44) u108 108),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3594,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z773 u77 77) u80 80),Z5109,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨Z1628,Z5801,Z1628,Z1628⟩,(R u113 Z2617 113)⟩,⟨⟨Z264,Z3866,Z264,Z264⟩,⟨Z1147,Z5246,Z1147,Z1147⟩,⟨(R Z1950 u46 46),Z6960,(R Z1950 u46 46),(R Z1950 u46 46)⟩,Z2852⟩,⟨⟨Z380,Z4822,Z380,Z380⟩,⟨(R u93 Z1287 93),(R (R (R (R Z5406 u20 20) u62 62) u84 84) u126 126),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2121 109),(R (R Z7403 u16 16) u80 80),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3024 u60 60)⟩,⟨⟨Z531,(R (R Z4977 u62 62) u126 126),Z531,Z531⟩,⟨Z1440,(R (R Z5570 u62 62) u126 126),Z1440,Z1440⟩,⟨(R u109 Z2420 109),(R (R Z7617 u44 44) u108 108),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3675,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z933 u81 81) u84 84),Z5142,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1731,Z6713,Z1731,Z1731⟩,Z2750⟩,⟨⟨Z291,Z4742,Z291,Z291⟩,⟨Z1181,Z5294,Z1181,Z1181⟩,⟨Z1976,(R (R Z7081 u16 16) u80 80),Z1976,Z1976⟩,Z2875⟩,⟨⟨(R u65 Z440 65),Z4852,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,(R (R Z5441 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2187,(R (R Z7431 u16 16) u80 80),Z2187,Z2187⟩,(R u124 Z3082 124)⟩,⟨⟨Z555,Z5011,Z555,Z555⟩,⟨(R u29 Z1477 29),(R (R Z5623 u62 62) u126 126),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2485 u80 80),(R (R Z7672 u44 44) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3759,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u29 Z1051 29),(R (R Z5192 u62 62) u126 126),(R u29 Z1051 29),(R u29 Z1051 29)⟩,⟨(R u36 Z1821 36),(R (R (R (R Z6786 u16 16) u44 44) u80 80) u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,Z2787⟩,⟨⟨Z328,(R (R Z4768 u20 20) u84 84),Z328,Z328⟩,⟨Z1205,(R (R (R (R Z5325 u20 20) u62 62) u84 84) u126 126),Z1205,Z1205⟩,⟨(R u103 Z2025 103),(R (R Z7156 u44 44) u108 108),(R u103 Z2025 103),(R u103 Z2025 103)⟩,Z2892⟩,⟨⟨Z483,Z4904,Z483,Z483⟩,⟨Z1364,Z5488,Z1364,Z1364⟩,⟨(R Z2239 u108 108),(R (R Z7467 u16 16) u80 80),(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R Z3233 u61 61)⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z5061,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u93 Z1527 93),Z5662,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2523 49),(R (R Z7769 u44 44) u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3467⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),Z3821,(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1122,Z5215,Z1122,Z1122⟩,⟨(R u109 (R u103 Z1899 103) 109),(R (R Z6886 u16 16) u80 80),(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,Z2822⟩,⟨⟨Z347,(R (R Z4790 u20 20) u84 84),Z347,Z347⟩,⟨Z1242,(R (R Z5359 u20 20) u84 84),Z1242,Z1242⟩,⟨(R u103 Z2058 103),(R (R Z7298 u16 16) u80 80),(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u124 Z2976 124)⟩,⟨⟨Z505,(R (R Z4939 u20 20) u84 84),Z505,Z505⟩,⟨Z1402,Z5526,Z1402,Z1402⟩,⟨(R u109 Z2360 109),(R (R Z7524 u44 44) u108 108),(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u124 Z3296 124)⟩,⟨⟨(R (R (R Z695 u13 13) u16 16) u46 46),(R (R Z5084 u20 20) u84 84),(R (R (R Z695 u13 13) u16 16) u46 46),(R (R (R Z695 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1568 29),(R (R Z5723 u62 62) u126 126),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2574,(R (R Z7831 u44 44) u108 108),Z2574,Z2574⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3614,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z901,Z5116,Z901,Z901⟩,⟨(R Z1632 u16 16),Z5813,(R Z1632 u16 16),(R Z1632 u16 16)⟩,(R u124 Z2659 124)⟩,⟨⟨Z276,Z3881,Z276,Z276⟩,⟨Z1155,(R (R Z5256 u62 62) u126 126),Z1155,Z1155⟩,⟨Z1962,(R (R Z6994 u44 44) u108 108),Z1962,Z1962⟩,Z2856⟩,⟨⟨Z391,Z4827,Z391,Z391⟩,⟨Z1307,(R (R Z5414 u20 20) u84 84),Z1307,Z1307⟩,⟨Z2136,(R (R Z7415 u16 16) u80 80),Z2136,Z2136⟩,(R u124 Z3030 124)⟩,⟨⟨Z539,Z4985,Z539,Z539⟩,⟨(R u124 Z1446 124),(R (R Z5582 u62 62) u126 126),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u109 Z2424 109),(R (R Z7645 u44 44) u108 108),(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z960 u17 17) u20 20),Z5159,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1758,(R (R Z6724 u44 44) u108 108),Z1758,Z1758⟩,Z2763⟩,⟨⟨Z295,Z4750,Z295,Z295⟩,⟨Z1186,(R (R Z5301 u62 62) u126 126),Z1186,Z1186⟩,⟨(R u103 Z2008 103),Z7106,(R u103 Z2008 103),(R u103 Z2008 103)⟩,Z2880⟩,⟨⟨(R u65 Z452 65),Z4869,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1348,Z5448,Z1348,Z1348⟩,⟨Z2209,(R (R (R (R Z7437 u16 16) u44 44) u80 80) u108 108),Z2209,Z2209⟩,(R u124 Z3089 124)⟩,⟨⟨Z559,(R (R Z5040 u62 62) u126 126),Z559,Z559⟩,⟨(R u93 Z1486 93),Z5639,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u49 Z2495 49),(R (R Z7705 u44 44) u108 108),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3763,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1077 93),(R (R Z5196 u20 20) u84 84),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u36 Z1828 36),Z6821,(R u36 Z1828 36),(R u36 Z1828 36)⟩,Z2805⟩,⟨⟨Z332,Z4772,Z332,Z332⟩,⟨Z1215,(R (R Z5335 u20 20) u84 84),Z1215,Z1215⟩,⟨(R u103 Z2029 103),(R (R Z7190 u16 16) u80 80),(R u103 Z2029 103),(R u103 Z2029 103)⟩,(R u113 Z2928 113)⟩,⟨⟨Z491,Z4910,Z491,Z491⟩,⟨Z1374,(R (R Z5497 u62 62) u126 126),Z1374,Z1374⟩,⟨(R u45 Z2306 45),(R (R (R (R Z7471 u16 16) u44 44) u80 80) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3242⟩,⟨⟨Z599,Z5067,Z599,Z599⟩,⟨(R u93 Z1532 93),(R (R Z5678 u62 62) u126 126),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2531 49),(R (R Z7779 u44 44) u108 108),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3826,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1128,Z5221,Z1128,Z1128⟩,⟨(R u109 (R u103 Z1912 103) 109),(R (R Z6902 u16 16) u80 80),(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,(R u103 Z2829 103)⟩,⟨⟨Z357,Z4799,Z357,Z357⟩,⟨(R Z1249 u84 84),(R (R Z5366 u20 20) u84 84),(R Z1249 u84 84),(R Z1249 u84 84)⟩,⟨(R u103 Z2065 103),(R (R Z7306 u16 16) u80 80),(R u103 Z2065 103),(R u103 Z2065 103)⟩,(R u124 Z2988 124)⟩,⟨⟨Z509,(R (R Z4951 u20 20) u84 84),Z509,Z509⟩,⟨Z1408,Z5533,Z1408,Z1408⟩,⟨Z2382,(R (R Z7547 u44 44) u108 108),Z2382,Z2382⟩,(R u124 Z3308 124)⟩,⟨⟨(R (R Z719 u77 77) u80 80),Z5089,(R (R Z719 u77 77) u80 80),(R (R Z719 u77 77) u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z5736 u62 62) u126 126),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u49 Z2588 49),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3575,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z745 u13 13) u16 16),Z5098,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u93 Z1593 93),(R (R Z5745 u62 62) u126 126),(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u113 Z2603 113)⟩,⟨⟨Z247,Z3850,Z247,Z247⟩,⟨Z1139,(R (R Z5233 u62 62) u126 126),Z1139,Z1139⟩,⟨Z1936,(R (R Z6938 u16 16) u80 80),Z1936,Z1936⟩,Z2835⟩,⟨⟨Z366,Z4809,Z366,Z366⟩,⟨Z1254,(R (R Z5385 u20 20) u84 84),Z1254,Z1254⟩,⟨(R Z2082 u100 100),(R (R Z7363 u44 44) u108 108),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3012⟩,⟨⟨Z518,Z4959,Z518,Z518⟩,⟨Z1413,Z5541,Z1413,Z1413⟩,⟨(R u45 Z2395 45),(R (R Z7590 u44 44) u108 108),(R u45 Z2395 45),(R u45 Z2395 45)⟩,Z3320⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z5129,Z926,Z926⟩,⟨(R Z1656 u80 80),(R (R Z5852 u62 62) u126 126),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2693 49)⟩,⟨⟨Z284,Z3886,Z284,Z284⟩,⟨Z1170,(R (R Z5266 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1968,Z7015,Z1968,Z1968⟩,Z2866⟩,⟨⟨(R Z401 u80 80),Z4838,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1322,Z5425,Z1322,Z1322⟩,⟨Z2171,(R (R Z7424 u16 16) u80 80),Z2171,Z2171⟩,(R u124 Z3035 124)⟩,⟨⟨Z545,Z4996,Z545,Z545⟩,⟨(R u124 Z1458 124),Z5599,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u46 46),Z7662,(R (R (R Z2458 u16 16) u44 44) u46 46),(R (R (R Z2458 u16 16) u44 44) u46 46)⟩,Z3390⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3722,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z984 u81 81) u84 84),Z5174,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,⟨(R Z1763 u97 97),(R (R Z6749 u16 16) u80 80),(R Z1763 u97 97),(R Z1763 u97 97)⟩,Z2776⟩,⟨⟨Z300,Z4755,Z300,Z300⟩,⟨Z1197,(R (R Z5313 u20 20) u84 84),Z1197,Z1197⟩,⟨(R u103 Z2015 103),(R (R Z7121 u44 44) u108 108),(R u103 Z2015 103),(R u103 Z2015 103)⟩,Z2885⟩,⟨⟨Z471,(R (R Z4887 u62 62) u126 126),Z471,Z471⟩,⟨Z1356,Z5458,Z1356,Z1356⟩,⟨Z2230,(R (R Z7452 u16 16) u80 80),Z2230,Z2230⟩,(R u124 Z3100 124)⟩,⟨⟨Z564,(R (R Z5052 u62 62) u126 126),Z564,Z564⟩,⟨Z1500,Z5649,Z1500,Z1500⟩,⟨(R u113 Z2507 113),(R (R Z7741 u44 44) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3456⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3793,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1098,(R (R (R (R Z5206 u20 20) u62 62) u84 84) u126 126),Z1098,Z1098⟩,⟨(R (R u36 Z1839 36) u44 44),(R (R Z6856 u44 44) u108 108),(R (R u36 Z1839 36) u44 44),(R (R u36 Z1839 36) u44 44)⟩,Z2815⟩,⟨⟨Z340,(R (R Z4782 u62 62) u126 126),Z340,Z340⟩,⟨Z1229,(R (R Z5345 u20 20) u84 84),Z1229,Z1229⟩,⟨Z2044,(R (R Z7201 u16 16) u80 80),Z2044,Z2044⟩,Z2946⟩,⟨⟨Z498,Z4925,Z498,Z498⟩,⟨Z1386,Z5512,Z1386,Z1386⟩,⟨(R u109 Z2318 109),(R (R Z7482 u16 16) u80 80),(R u109 Z2318 109),(R u109 Z2318 109)⟩,(R Z3263 u125 125)⟩,⟨⟨(R Z615 u108 108),(R (R Z5074 u20 20) u84 84),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨(R u29 Z1555 29),(R (R Z5696 u62 62) u126 126),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2552 113),(R (R Z7800 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3585,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z750 u13 13),Z5104,(R Z750 u13 13),(R Z750 u13 13)⟩,⟨Z1606,Z5796,Z1606,Z1606⟩,(R u113 Z2614 113)⟩,⟨⟨Z261,Z3855,Z261,Z261⟩,⟨Z1144,Z5241,Z1144,Z1144⟩,⟨(R Z1945 u46 46),(R (R Z6945 u16 16) u80 80),(R Z1945 u46 46),(R Z1945 u46 46)⟩,Z2843⟩,⟨⟨(R Z377 u16 16),Z4815,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1278 u17 17),(R (R Z5399 u20 20) u84 84),(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨(R u109 Z2110 109),(R (R Z7382 u44 44) u108 108),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z524,Z4968,Z524,Z524⟩,⟨Z1425,Z5558,Z1425,Z1425⟩,⟨(R u109 Z2411 109),(R (R Z7613 u44 44) u108 108),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3665,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z930 u81 81) u84 84),Z5137,(R (R Z930 u81 81) u84 84),(R (R Z930 u81 81) u84 84)⟩,⟨(R u36 Z1723 36),(R (R Z5864 u62 62) u126 126),(R u36 Z1723 36),(R u36 Z1723 36)⟩,(R u113 Z2720 113)⟩,⟨⟨Z288,Z4738,Z288,Z288⟩,⟨Z1178,Z5281,Z1178,Z1178⟩,⟨Z1973,(R (R Z7070 u16 16) u80 80),Z1973,Z1973⟩,Z2872⟩,⟨⟨(R u1 Z408 1),(R (R Z4847 u62 62) u126 126),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1329,Z5431,Z1329,Z1329⟩,⟨(R Z2184 u108 108),(R (R Z7428 u16 16) u80 80),(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3051⟩,⟨⟨Z550,Z5003,Z550,Z550⟩,⟨(R u29 Z1470 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R Z2482 u108 108),(R (R Z7669 u44 44) u108 108),(R Z2482 u108 108),(R Z2482 u108 108)⟩,Z3399⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3739,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1042,Z5182,Z1042,Z1042⟩,⟨(R u103 Z1809 103),(R (R Z6782 u16 16) u80 80),(R u103 Z1809 103),(R u103 Z1809 103)⟩,(R Z2784 u126 126)⟩,⟨⟨Z314,Z4764,Z314,Z314⟩,⟨Z1201,(R (R Z5320 u20 20) u84 84),Z1201,Z1201⟩,⟨(R u103 Z2022 103),Z7151,(R u103 Z2022 103),(R u103 Z2022 103)⟩,Z2889⟩,⟨⟨Z477,(R (R Z4899 u62 62) u126 126),Z477,Z477⟩,⟨Z1360,Z5477,Z1360,Z1360⟩,⟨(R Z2236 u108 108),(R (R Z7462 u16 16) u80 80),(R Z2236 u108 108),(R Z2236 u108 108)⟩,(R u124 (R Z3104 u108 108) 124)⟩,⟨⟨Z573,Z5058,Z573,Z573⟩,⟨(R u29 Z1505 29),Z5657,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2515 113),(R (R Z7751 u44 44) u108 108),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3463⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3813,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1114,Z5210,Z1114,Z1114⟩,⟨(R u45 Z1879 45),(R (R Z6866 u44 44) u108 108),(R u45 Z1879 45),(R u45 Z1879 45)⟩,(R u103 Z2819 103)⟩,⟨⟨(R u103 Z344 103),(R (R Z4786 u20 20) u84 84),(R u103 Z344 103),(R u103 Z344 103)⟩,⟨Z1236,(R (R Z5351 u20 20) u84 84),Z1236,Z1236⟩,⟨(R u36 Z2048 36),(R (R Z7277 u44 44) u108 108),(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R Z2970 u60 60)⟩,⟨⟨Z502,(R (R Z4935 u62 62) u126 126),Z502,Z502⟩,⟨Z1396,Z5521,Z1396,Z1396⟩,⟨(R u109 Z2356 109),(R (R Z7494 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3274⟩,⟨⟨(R (R Z692 u13 13) u16 16),(R (R Z5081 u20 20) u84 84),(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1565 29),Z5718,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2556 113),(R (R Z7826 u44 44) u108 108),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z774 u77 77) u80 80),(R (R Z5113 u62 62) u126 126),(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨(R Z1629 u16 16),(R (R Z5805 u62 62) u126 126),(R Z1629 u16 16),(R Z1629 u16 16)⟩,Z2626⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1148,Z5247,Z1148,Z1148⟩,⟨Z1954,Z6973,Z1954,Z1954⟩,Z2853⟩,⟨⟨Z382,(R (R Z4824 u62 62) u126 126),Z382,Z382⟩,⟨(R u93 Z1292 93),(R (R Z5407 u20 20) u84 84),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2122 109),(R (R (R (R Z7404 u16 16) u44 44) u80 80) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u124 Z3026 124)⟩,⟨⟨Z535,Z4978,Z535,Z535⟩,⟨Z1442,Z5571,Z1442,Z1442⟩,⟨(R u109 Z2421 109),Z7629,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3677,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z934 u81 81),Z5144,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1755,(R (R Z6716 u16 16) u80 80),Z1755,Z1755⟩,(R Z2756 u62 62)⟩,⟨⟨Z292,Z4745,Z292,Z292⟩,⟨Z1182,(R (R Z5296 u62 62) u126 126),Z1182,Z1182⟩,⟨(R u103 Z2004 103),(R (R Z7088 u44 44) u108 108),(R u103 Z2004 103),(R u103 Z2004 103)⟩,Z2876⟩,⟨⟨(R u65 Z441 65),Z4855,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1344,Z5442,Z1344,Z1344⟩,⟨(R Z2188 u108 108),(R (R Z7433 u16 16) u80 80),(R Z2188 u108 108),(R Z2188 u108 108)⟩,(R u124 Z3083 124)⟩,⟨⟨Z556,Z5025,Z556,Z556⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z5624,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R (R Z2486 u80 80) u108 108),Z7684,(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3760,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1065 u17 17),(R (R Z5193 u20 20) u84 84),(R Z1065 u17 17),(R Z1065 u17 17)⟩,⟨(R u36 Z1822 36),(R (R Z6789 u16 16) u80 80),(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2789⟩,⟨⟨Z329,Z4769,Z329,Z329⟩,⟨Z1209,(R (R Z5326 u20 20) u84 84),Z1209,Z1209⟩,⟨(R u103 Z2026 103),(R (R Z7157 u44 44) u108 108),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R u49 Z2895 49)⟩,⟨⟨Z486,(R (R Z4905 u20 20) u84 84),Z486,Z486⟩,⟨Z1368,Z5490,Z1368,Z1368⟩,⟨(R Z2240 u108 108),(R (R (R (R Z7468 u16 16) u44 44) u80 80) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R Z3234 u61 61)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z5062,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R u93 Z1528 93),Z5673,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2524 49),(R (R Z7776 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3488⟩⟩,⟨⟨⟨(R (R Z193 u84 84) u100 100),Z3823,(R (R Z193 u84 84) u100 100),(R (R Z193 u84 84) u100 100)⟩,⟨Z1124,Z5216,Z1124,Z1124⟩,⟨(R u109 Z1905 109),Z6889,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u103 Z2823 103)⟩,⟨⟨Z353,(R (R Z4795 u20 20) u84 84),Z353,Z353⟩,⟨Z1243,(R (R (R (R Z5361 u20 20) u62 62) u84 84) u126 126),Z1243,Z1243⟩,⟨(R u103 Z2059 103),(R (R (R (R Z7300 u16 16) u44 44) u80 80) u108 108),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2982⟩,⟨⟨Z506,(R (R Z4943 u20 20) u84 84),Z506,Z506⟩,⟨Z1403,Z5528,Z1403,Z1403⟩,⟨(R u109 Z2362 109),(R (R Z7532 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,(R u124 Z3297 124)⟩,⟨⟨Z714,(R (R (R (R Z5086 u20 20) u62 62) u84 84) u126 126),Z714,Z714⟩,⟨(R u29 Z1569 29),Z5724,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2576 49),Z3536⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3615,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z903,Z5123,Z903,Z903⟩,⟨Z1650,(R (R Z5816 u62 62) u126 126),Z1650,Z1650⟩,(R u124 Z2665 124)⟩,⟨⟨Z277,Z3882,Z277,Z277⟩,⟨Z1158,Z5257,Z1158,Z1158⟩,⟨Z1963,(R (R Z7002 u44 44) u108 108),Z1963,Z1963⟩,Z2859⟩,⟨⟨Z392,Z4829,Z392,Z392⟩,⟨Z1310,(R (R (R (R Z5417 u20 20) u62 62) u84 84) u126 126),Z1310,Z1310⟩,⟨Z2156,(R (R (R (R Z7416 u16 16) u44 44) u80 80) u108 108),Z2156,Z2156⟩,(R u124 Z3031 124)⟩,⟨⟨Z541,(R (R Z4989 u62 62) u126 126),Z541,Z541⟩,⟨(R u124 Z1449 124),Z5583,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨Z2435,(R (R Z7653 u44 44) u108 108),Z2435,Z2435⟩,Z3372⟩⟩,⟨⟨⟨Z88,Z3710,Z88,Z88⟩,⟨Z979,Z5161,Z979,Z979⟩,⟨(R (R Z1759 u97 97) u100 100),(R (R Z6733 u16 16) u80 80),(R (R Z1759 u97 97) u100 100),(R (R Z1759 u97 97) u100 100)⟩,Z2764⟩,⟨⟨Z296,Z4751,Z296,Z296⟩,⟨Z1190,Z5302,Z1190,Z1190⟩,⟨(R u103 Z2009 103),Z7110,(R u103 Z2009 103),(R u103 Z2009 103)⟩,Z2881⟩,⟨⟨(R Z455 u77 77),Z4872,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1350,(R (R Z5452 u62 62) u126 126),Z1350,Z1350⟩,⟨(R Z2211 u44 44),(R (R Z7443 u16 16) u80 80),(R Z2211 u44 44),(R Z2211 u44 44)⟩,(R u124 Z3091 124)⟩,⟨⟨Z560,Z5041,Z560,Z560⟩,⟨(R u93 Z1489 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u49 Z2496 49),(R (R Z7713 u44 44) u108 108),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3764,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1082 93),(R (R Z5197 u20 20) u84 84),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u36 Z1830 36),(R (R Z6822 u44 44) u108 108),(R u36 Z1830 36),(R u36 Z1830 36)⟩,(R Z2810 u39 39)⟩,⟨⟨(R u103 Z333 103),Z4773,(R u103 Z333 103),(R u103 Z333 103)⟩,⟨Z1216,(R (R (R (R Z5338 u20 20) u62 62) u84 84) u126 126),Z1216,Z1216⟩,⟨Z2030,(R (R Z7191 u16 16) u80 80),Z2030,Z2030⟩,(R u113 Z2933 113)⟩,⟨⟨Z492,Z4917,Z492,Z492⟩,⟨Z1375,Z5498,Z1375,Z1375⟩,⟨(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R (R Z7472 u16 16) u44 44) u80 80) u108 108),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61),(R (R (R u45 (R Z2312 u13 13) 45) u46 46) u61 61)⟩,(R Z3258 u125 125)⟩,⟨⟨Z605,Z5069,Z605,Z605⟩,⟨(R u93 Z1534 93),Z5679,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2532 49),(R (R Z7781 u44 44) u108 108),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3827,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,Z5223,Z1132,Z1132⟩,⟨Z1924,(R (R Z6917 u16 16) u80 80),Z1924,Z1924⟩,(R u103 Z2830 103)⟩,⟨⟨Z359,Z4800,Z359,Z359⟩,⟨(R Z1250 u84 84),(R (R Z5368 u20 20) u84 84),(R Z1250 u84 84),(R Z1250 u84 84)⟩,⟨(R u103 Z2066 103),(R (R Z7336 u44 44) u108 108),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2992⟩,⟨⟨Z510,Z4952,Z510,Z510⟩,⟨Z1409,Z5535,Z1409,Z1409⟩,⟨(R u45 Z2383 45),(R (R Z7548 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,(R u124 Z3309 124)⟩,⟨⟨(R (R Z720 u77 77) u80 80),Z5090,(R (R Z720 u77 77) u80 80),(R (R Z720 u77 77) u80 80)⟩,⟨(R u93 Z1583 93),Z5737,(R u93 Z1583 93),(R u93 Z1583 93)⟩,(R u49 Z2589 49),Z3546⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3578,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z746 u13 13) u16 16),(R (R Z5100 u62 62) u126 126),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u93 Z1594 93),(R (R Z5748 u62 62) u126 126),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u113 Z2604 113)⟩,⟨⟨Z249,Z3852,Z249,Z249⟩,⟨Z1140,Z5234,Z1140,Z1140⟩,⟨Z1937,(R (R (R (R Z6939 u16 16) u44 44) u80 80) u108 108),Z1937,Z1937⟩,Z2840⟩,⟨⟨Z369,(R (R Z4811 u62 62) u126 126),Z369,Z369⟩,⟨(R u29 Z1255 29),(R (R (R (R Z5388 u20 20) u62 62) u84 84) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R (R Z7370 u44 44) u108 108),Z2083,Z2083⟩,Z3016⟩,⟨⟨Z519,Z4962,Z519,Z519⟩,⟨Z1414,Z5553,Z1414,Z1414⟩,⟨(R u45 Z2398 45),(R (R Z7598 u44 44) u108 108),(R u45 Z2398 45),(R u45 Z2398 45)⟩,Z3321⟩⟩,⟨⟨⟨Z61,Z3620,Z61,Z61⟩,⟨Z927,Z5131,Z927,Z927⟩,⟨(R Z1657 u80 80),(R (R Z5858 u62 62) u126 126),(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u113 Z2708 113)⟩,⟨⟨Z285,Z4733,Z285,Z285⟩,⟨Z1172,Z5267,Z1172,Z1172⟩,⟨Z1969,(R (R Z7016 u44 44) u108 108),Z1969,Z1969⟩,Z2867⟩,⟨⟨(R Z403 u80 80),Z4840,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1323,Z5427,Z1323,Z1323⟩,⟨Z2180,(R (R Z7425 u16 16) u80 80),Z2180,Z2180⟩,Z3038⟩,⟨⟨Z546,Z4998,Z546,Z546⟩,⟨(R Z1460 u84 84),Z5601,(R Z1460 u84 84),(R Z1460 u84 84)⟩,⟨(R (R Z2459 u16 16) u46 46),Z7666,(R (R Z2459 u16 16) u46 46),(R (R Z2459 u16 16) u46 46)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3724,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z985 u81 81) u84 84),(R (R Z5176 u62 62) u126 126),(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,⟨Z1765,(R (R Z6764 u16 16) u80 80),Z1765,Z1765⟩,Z2779⟩,⟨⟨Z302,Z4756,Z302,Z302⟩,⟨Z1198,(R (R Z5314 u20 20) u84 84),Z1198,Z1198⟩,⟨(R u103 Z2016 103),(R (R Z7130 u44 44) u108 108),(R u103 Z2016 103),(R u103 Z2016 103)⟩,Z2886⟩,⟨⟨Z472,Z4888,Z472,Z472⟩,⟨Z1357,Z5460,Z1357,Z1357⟩,⟨Z2231,(R (R Z7453 u16 16) u80 80),Z2231,Z2231⟩,(R u124 (R Z3101 u108 108) 124)⟩,⟨⟨Z565,Z5053,Z565,Z565⟩,⟨(R u29 Z1501 29),(R (R Z5652 u62 62) u126 126),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2508 113),(R (R Z7748 u44 44) u108 108),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3458⟩⟩,⟨⟨⟨Z172,Z3794,Z172,Z172⟩,⟨Z1107,(R (R Z5207 u20 20) u84 84),Z1107,Z1107⟩,⟨(R (R u36 Z1840 36) u44 44),Z6862,(R (R u36 Z1840 36) u44 44),(R (R u36 Z1840 36) u44 44)⟩,(R u103 Z2816 103)⟩,⟨⟨(R u103 Z341 103),Z4783,(R u103 Z341 103),(R u103 Z341 103)⟩,⟨Z1230,(R (R Z5347 u20 20) u84 84),Z1230,Z1230⟩,⟨Z2045,Z7237,Z2045,Z2045⟩,Z2966⟩,⟨⟨Z499,Z4926,Z499,Z499⟩,⟨Z1389,Z5515,Z1389,Z1389⟩,⟨(R u109 Z2319 109),(R (R Z7485 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3264⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R (R Z5075 u20 20) u84 84),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R u29 Z1556 29),Z5697,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2553 113),(R (R Z7801 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3589,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z771 u77 77) u80 80),Z5106,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨Z1624,Z5798,Z1624,Z1624⟩,(R u113 Z2615 113)⟩,⟨⟨Z262,Z3857,Z262,Z262⟩,⟨Z1145,Z5243,Z1145,Z1145⟩,⟨(R Z1946 u46 46),Z6950,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2844⟩,⟨⟨(R Z378 u16 16),Z4817,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u93 Z1281 93),(R (R (R (R Z5401 u20 20) u62 62) u84 84) u126 126),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u109 Z2115 109),(R (R Z7399 u16 16) u80 80),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R Z3022 u60 60)⟩,⟨⟨Z525,Z4970,Z525,Z525⟩,⟨(R (R Z1437 u20 20) u60 60),Z5566,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2412 109),(R (R Z7614 u44 44) u108 108),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3330⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3668,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z931 u81 81) u84 84),Z5139,(R (R Z931 u81 81) u84 84),(R (R Z931 u81 81) u84 84)⟩,⟨Z1729,(R (R Z5868 u62 62) u126 126),Z1729,Z1729⟩,(R Z2731 u125 125)⟩,⟨⟨Z289,Z4739,Z289,Z289⟩,⟨Z1179,(R (R Z5283 u62 62) u126 126),Z1179,Z1179⟩,⟨Z1974,(R (R Z7074 u16 16) u80 80),Z1974,Z1974⟩,Z2873⟩,⟨⟨(R u1 Z414 1),Z4848,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1335,Z5432,Z1335,Z1335⟩,⟨(R Z2185 u108 108),(R (R Z7429 u16 16) u80 80),(R Z2185 u108 108),(R Z2185 u108 108)⟩,(R u124 Z3079 124)⟩,⟨⟨Z551,Z5008,Z551,Z551⟩,⟨(R u29 Z1473 29),Z5607,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7670 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3756,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u29 Z1044 29),(R (R Z5188 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R Z1815 u97 97) u100 100),(R (R Z6783 u16 16) u80 80),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R Z2785 u126 126)⟩,⟨⟨(R Z322 u39 39),(R (R Z4766 u62 62) u126 126),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1203,(R (R Z5321 u20 20) u84 84),Z1203,Z1203⟩,⟨(R u103 Z2023 103),(R (R Z7152 u44 44) u108 108),(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2890⟩,⟨⟨Z478,Z4900,Z478,Z478⟩,⟨Z1362,(R (R Z5479 u62 62) u126 126),Z1362,Z1362⟩,⟨(R Z2237 u108 108),(R (R Z7463 u16 16) u80 80),(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3211⟩,⟨⟨Z579,Z5059,Z579,Z579⟩,⟨(R u29 Z1506 29),Z5659,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7752 u44 44) u108 108),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,Z3464⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3818,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1116,Z5211,Z1116,Z1116⟩,⟨(R u45 Z1880 45),(R (R Z6867 u44 44) u108 108),(R u45 Z1880 45),(R u45 Z1880 45)⟩,Z2820⟩,⟨⟨(R u103 Z345 103),(R (R Z4787 u20 20) u84 84),(R u103 Z345 103),(R u103 Z345 103)⟩,⟨Z1237,(R (R Z5352 u20 20) u84 84),Z1237,Z1237⟩,⟨(R u36 Z2049 36),(R (R Z7295 u16 16) u80 80),(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R Z2972 u60 60) u62 62)⟩,⟨⟨Z503,Z4936,Z503,Z503⟩,⟨Z1400,Z5523,Z1400,Z1400⟩,⟨(R u109 Z2357 109),Z7503,(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3284⟩,⟨⟨(R (R (R Z693 u13 13) u16 16) u46 46),(R (R Z5082 u20 20) u84 84),(R (R (R Z693 u13 13) u16 16) u46 46),(R (R (R Z693 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1566 29),Z5719,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2557 113),(R (R Z7827 u44 44) u108 108),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3596,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z776 u77 77),Z5114,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1630 u16 16),(R (R Z5809 u62 62) u126 126),(R Z1630 u16 16),(R Z1630 u16 16)⟩,Z2628⟩,⟨⟨Z270,Z3875,Z270,Z270⟩,⟨Z1152,Z5249,Z1152,Z1152⟩,⟨Z1957,Z6974,Z1957,Z1957⟩,Z2854⟩,⟨⟨Z385,Z4825,Z385,Z385⟩,⟨(R u93 Z1293 93),(R (R (R (R Z5410 u20 20) u62 62) u84 84) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2128 109),(R (R Z7410 u16 16) u80 80),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u124 Z3028 124)⟩,⟨⟨Z536,Z4980,Z536,Z536⟩,⟨(R u124 Z1443 124),(R (R Z5575 u62 62) u126 126),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 (R u103 Z2422 103) 109),(R (R Z7636 u44 44) u108 108),(R u109 (R u103 Z2422 103) 109),(R u109 (R u103 Z2422 103) 109)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3679,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,(R (R Z5146 u62 62) u126 126),Z936,Z936⟩,⟨Z1756,Z6719,Z1756,Z1756⟩,Z2757⟩,⟨⟨Z293,Z4747,Z293,Z293⟩,⟨Z1183,Z5297,Z1183,Z1183⟩,⟨(R u103 Z2006 103),Z7099,(R u103 Z2006 103),(R u103 Z2006 103)⟩,Z2877⟩,⟨⟨(R u65 Z446 65),(R (R Z4857 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1345,Z5443,Z1345,Z1345⟩,⟨Z2189,(R (R Z7434 u16 16) u80 80),Z2189,Z2189⟩,(R u124 Z3085 124)⟩,⟨⟨Z557,(R (R Z5027 u62 62) u126 126),Z557,Z557⟩,⟨(R u93 Z1484 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7690 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3761,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u93 Z1070 93),(R (R Z5194 u20 20) u84 84),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u36 Z1824 36),(R (R Z6792 u16 16) u80 80),(R u36 Z1824 36),(R u36 Z1824 36)⟩,Z2796⟩,⟨⟨(R u103 Z330 103),Z4770,(R u103 Z330 103),(R u103 Z330 103)⟩,⟨Z1210,(R (R Z5328 u20 20) u84 84),Z1210,Z1210⟩,⟨(R u103 Z2027 103),Z7169,(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R u49 Z2907 49)⟩,⟨⟨Z488,Z4907,Z488,Z488⟩,⟨Z1369,(R (R Z5492 u62 62) u126 126),Z1369,Z1369⟩,⟨Z2241,(R (R (R (R Z7469 u16 16) u44 44) u80 80) u108 108),Z2241,Z2241⟩,(R Z3235 u61 61)⟩,⟨⟨Z593,Z5064,Z593,Z593⟩,⟨(R u93 Z1529 93),Z5674,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2526 49),(R (R Z7777 u44 44) u108 108),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3824,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1125,Z5218,Z1125,Z1125⟩,⟨(R u109 Z1906 109),Z6893,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u103 Z2827 103)⟩,⟨⟨Z354,(R (R (R (R Z4797 u20 20) u62 62) u84 84) u126 126),Z354,Z354⟩,⟨Z1247,(R (R Z5362 u20 20) u84 84),Z1247,Z1247⟩,⟨(R u103 Z2060 103),(R (R Z7301 u16 16) u80 80),(R u103 Z2060 103),(R u103 Z2060 103)⟩,(R u124 Z2986 124)⟩,⟨⟨Z507,(R (R Z4948 u20 20) u84 84),Z507,Z507⟩,⟨Z1406,(R (R Z5530 u62 62) u126 126),Z1406,Z1406⟩,⟨(R u109 Z2364 109),Z7534,(R u109 Z2364 109),(R u109 Z2364 109)⟩,Z3299⟩,⟨⟨Z715,(R (R Z5087 u20 20) u84 84),Z715,Z715⟩,⟨(R u93 Z1580 93),Z5732,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2579 49),Z3540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3616,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R Z5125 u62 62) u126 126),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R Z1653 u80 80),(R (R Z5841 u62 62) u126 126),(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R (R Z2677 u84 84) u100 100)⟩,⟨⟨Z281,Z3883,Z281,Z281⟩,⟨Z1161,Z5259,Z1161,Z1161⟩,⟨Z1964,Z7004,Z1964,Z1964⟩,Z2860⟩,⟨⟨Z395,Z4834,Z395,Z395⟩,⟨Z1315,Z5420,Z1315,Z1315⟩,⟨(R (R Z2157 u44 44) u46 46),(R (R Z7419 u16 16) u80 80),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,(R u124 Z3032 124)⟩,⟨⟨Z542,Z4990,Z542,Z542⟩,⟨Z1451,(R (R Z5586 u62 62) u126 126),Z1451,Z1451⟩,⟨Z2443,Z7655,Z2443,Z2443⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3716,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z980,(R (R Z5163 u62 62) u126 126),Z980,Z980⟩,⟨(R (R Z1760 u97 97) u100 100),Z6736,(R (R Z1760 u97 97) u100 100),(R (R Z1760 u97 97) u100 100)⟩,Z2770⟩,⟨⟨Z297,(R (R Z4752 u20 20) u84 84),Z297,Z297⟩,⟨Z1193,(R (R Z5308 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u103 Z2010 103),(R (R Z7111 u44 44) u108 108),(R u103 Z2010 103),(R u103 Z2010 103)⟩,Z2882⟩,⟨⟨Z459,(R (R Z4874 u62 62) u126 126),Z459,Z459⟩,⟨Z1353,Z5453,Z1353,Z1353⟩,⟨(R Z2212 u44 44),(R (R Z7445 u16 16) u80 80),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u124 Z3093 124)⟩,⟨⟨Z561,Z5043,Z561,Z561⟩,⟨(R u93 Z1490 93),Z5642,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u49 Z2499 49),(R (R Z7714 u44 44) u108 108),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3452⟩⟩,⟨⟨⟨Z139,Z3767,Z139,Z139⟩,⟨(R u93 Z1083 93),(R (R Z5199 u20 20) u84 84),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u36 Z1831 36),(R (R Z6832 u44 44) u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R Z2811 u39 39)⟩,⟨⟨Z334,Z4775,Z334,Z334⟩,⟨Z1217,(R (R Z5339 u20 20) u84 84),Z1217,Z1217⟩,⟨(R u36 Z2041 36),(R (R Z7194 u16 16) u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u113 Z2934 113)⟩,⟨⟨Z495,(R (R Z4919 u62 62) u126 126),Z495,Z495⟩,⟨Z1376,(R (R Z5504 u62 62) u126 126),Z1376,Z1376⟩,⟨(R u109 Z2313 109),(R (R (R (R Z7473 u16 16) u44 44) u80 80) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R Z3259 u125 125)⟩,⟨⟨(R Z612 u80 80),(R (R Z5071 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1552 u126 126),Z5687,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u113 Z2549 113),(R (R Z7797 u44 44) u108 108),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3829,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z5224,Z1133,Z1133⟩,⟨Z1925,(R (R Z6925 u44 44) u108 108),Z1925,Z1925⟩,Z2831⟩,⟨⟨Z360,Z4802,Z360,Z360⟩,⟨Z1251,(R (R Z5369 u20 20) u84 84),Z1251,Z1251⟩,⟨Z2071,Z7342,Z2071,Z2071⟩,(R Z2997 u126 126)⟩,⟨⟨Z511,Z4953,Z511,Z511⟩,⟨Z1410,Z5536,Z1410,Z1410⟩,⟨(R u45 Z2385 45),(R (R Z7551 u44 44) u108 108),(R u45 Z2385 45),(R u45 Z2385 45)⟩,(R Z3314 u126 126)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5091,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u93 Z1590 93),Z5739,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2590 49),Z3559⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3579,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R (R Z747 u13 13) u16 16),Z5101,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u93 Z1595 93),Z5749,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R u113 Z2605 113)⟩,⟨⟨Z255,Z3853,Z255,Z255⟩,⟨Z1142,Z5235,Z1142,Z1142⟩,⟨Z1940,(R (R Z6941 u16 16) u80 80),Z1940,Z1940⟩,Z2841⟩,⟨⟨Z372,Z4812,Z372,Z372⟩,⟨(R u29 Z1260 29),(R (R Z5389 u20 20) u84 84),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨(R u45 Z2084 45),(R (R Z7378 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3017⟩,⟨⟨Z521,(R (R Z4964 u62 62) u126 126),Z521,Z521⟩,⟨Z1416,Z5555,Z1416,Z1416⟩,⟨(R u109 Z2409 109),(R (R Z7605 u44 44) u108 108),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z928,Z5132,Z928,Z928⟩,⟨(R Z1658 u80 80),Z5859,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u113 Z2713 113)⟩,⟨⟨Z286,Z4734,Z286,Z286⟩,⟨Z1175,Z5278,Z1175,Z1175⟩,⟨Z1971,(R (R Z7017 u44 44) u108 108),Z1971,Z1971⟩,Z2868⟩,⟨⟨(R Z404 u80 80),Z4842,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1327,(R (R Z5429 u62 62) u126 126),Z1327,Z1327⟩,⟨Z2182,(R (R Z7426 u16 16) u80 80),Z2182,Z2182⟩,Z3043⟩,⟨⟨Z547,(R (R Z5000 u62 62) u126 126),Z547,Z547⟩,⟨(R u29 Z1468 29),Z5602,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R Z7667 u44 44) u108 108),(R (R (R Z2461 u16 16) u44 44) u46 46),(R (R (R Z2461 u16 16) u44 44) u46 46)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3733,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z986 u81 81) u84 84),Z5177,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,⟨(R (R Z1791 u33 33) u39 39),(R (R Z6772 u44 44) u108 108),(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,(R Z2781 u126 126)⟩,⟨⟨Z305,Z4757,Z305,Z305⟩,⟨Z1199,(R (R Z5316 u20 20) u84 84),Z1199,Z1199⟩,⟨(R u103 Z2019 103),(R (R Z7138 u44 44) u108 108),(R u103 Z2019 103),(R u103 Z2019 103)⟩,Z2887⟩,⟨⟨Z475,(R (R Z4892 u62 62) u126 126),Z475,Z475⟩,⟨Z1358,(R (R Z5462 u62 62) u126 126),Z1358,Z1358⟩,⟨Z2232,(R (R (R (R Z7454 u16 16) u44 44) u80 80) u108 108),Z2232,Z2232⟩,(R u124 (R Z3102 u108 108) 124)⟩,⟨⟨Z567,(R (R Z5056 u62 62) u126 126),Z567,Z567⟩,⟨(R u29 Z1502 29),Z5654,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2511 113),(R (R Z7749 u44 44) u108 108),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3460⟩⟩,⟨⟨⟨Z178,Z3797,Z178,Z178⟩,⟨Z1108,Z5208,Z1108,Z1108⟩,⟨(R (R u36 Z1843 36) u44 44),(R (R Z6863 u44 44) u108 108),(R (R u36 Z1843 36) u44 44),(R (R u36 Z1843 36) u44 44)⟩,Z2817⟩,⟨⟨(R u103 Z342 103),(R (R Z4784 u20 20) u84 84),(R u103 Z342 103),(R u103 Z342 103)⟩,⟨Z1231,(R (R Z5348 u20 20) u84 84),Z1231,Z1231⟩,⟨Z2046,Z7240,Z2046,Z2046⟩,(R (R Z2968 u60 60) u62 62)⟩,⟨⟨Z500,Z4931,Z500,Z500⟩,⟨Z1394,(R (R Z5519 u62 62) u126 126),Z1394,Z1394⟩,⟨(R u109 Z2322 109),(R (R Z7487 u16 16) u80 80),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3272⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R Z5076 u20 20) u84 84),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨(R u29 Z1557 29),(R (R Z5703 u62 62) u126 126),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2554 113),(R (R Z7802 u44 44) u108 108),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z772 u77 77) u80 80),Z5108,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R Z1627 u16 16),(R (R Z5800 u62 62) u126 126),(R Z1627 u16 16),(R Z1627 u16 16)⟩,(R u113 Z2616 113)⟩,⟨⟨Z263,Z3861,Z263,Z263⟩,⟨Z1146,(R (R Z5245 u62 62) u126 126),Z1146,Z1146⟩,⟨(R Z1948 u46 46),(R (R Z6952 u44 44) u108 108),(R Z1948 u46 46),(R Z1948 u46 46)⟩,Z2850⟩,⟨⟨(R Z379 u16 16),Z4819,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1286 93),(R (R Z5402 u20 20) u84 84),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u109 Z2116 109),(R (R Z7400 u16 16) u80 80),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3023 u60 60)⟩,⟨⟨Z530,Z4975,Z530,Z530⟩,⟨(R (R Z1439 u20 20) u60 60),Z5568,(R (R Z1439 u20 20) u60 60),(R (R Z1439 u20 20) u60 60)⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z7615 u44 44) u108 108),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3672,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z932 u81 81) u84 84),Z5141,(R (R Z932 u81 81) u84 84),(R (R Z932 u81 81) u84 84)⟩,⟨Z1730,(R (R Z5871 u62 62) u126 126),Z1730,Z1730⟩,Z2734⟩,⟨⟨Z290,Z4740,Z290,Z290⟩,⟨Z1180,Z5284,Z1180,Z1180⟩,⟨Z1975,(R (R (R (R Z7075 u16 16) u44 44) u80 80) u108 108),Z1975,Z1975⟩,Z2874⟩,⟨⟨(R u65 Z434 65),Z4850,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1336,Z5439,Z1336,Z1336⟩,⟨(R Z2186 u108 108),(R (R Z7430 u16 16) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,(R u124 Z3080 124)⟩,⟨⟨Z554,(R (R Z5010 u62 62) u126 126),Z554,Z554⟩,⟨(R u29 Z1474 29),Z5621,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7671 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3758,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u29 Z1050 29),Z5189,(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R u36 Z1819 36),(R (R Z6785 u16 16) u80 80),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R Z2786 u126 126)⟩,⟨⟨(R Z323 u39 39),Z4767,(R Z323 u39 39),(R Z323 u39 39)⟩,⟨Z1204,(R (R Z5323 u20 20) u84 84),Z1204,Z1204⟩,⟨(R u103 Z2024 103),(R (R Z7155 u44 44) u108 108),(R u103 Z2024 103),(R u103 Z2024 103)⟩,Z2891⟩,⟨⟨Z479,(R (R Z4903 u62 62) u126 126),Z479,Z479⟩,⟨Z1363,Z5480,Z1363,Z1363⟩,⟨(R Z2238 u108 108),(R (R Z7464 u16 16) u80 80),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3216⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z5060,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u29 Z1508 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨Z2522,(R (R Z7753 u44 44) u108 108),Z2522,Z2522⟩,Z3465⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),Z3820,(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1119,Z5213,Z1119,Z1119⟩,⟨(R (R Z1894 u33 33) u39 39),(R (R Z6868 u44 44) u108 108),(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,(R u103 Z2821 103)⟩,⟨⟨(R u103 Z346 103),(R (R Z4788 u20 20) u84 84),(R u103 Z346 103),(R u103 Z346 103)⟩,⟨Z1241,(R (R Z5358 u20 20) u84 84),Z1241,Z1241⟩,⟨Z2050,(R (R Z7296 u16 16) u80 80),Z2050,Z2050⟩,(R u124 Z2975 124)⟩,⟨⟨Z504,(R (R Z4938 u20 20) u84 84),Z504,Z504⟩,⟨Z1401,Z5525,Z1401,Z1401⟩,⟨(R u109 Z2359 109),(R (R Z7505 u44 44) u108 108),(R u109 Z2359 109),(R u109 Z2359 109)⟩,(R u124 Z3295 124)⟩,⟨⟨(R (R (R Z694 u13 13) u16 16) u46 46),(R (R Z5083 u20 20) u84 84),(R (R (R Z694 u13 13) u16 16) u46 46),(R (R (R Z694 u13 13) u16 16) u46 46)⟩,⟨(R u29 Z1567 29),Z5721,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2558 113),(R (R Z7829 u44 44) u108 108),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨Z35,Z3613,Z35,Z35⟩,⟨Z900,Z5115,Z900,Z900⟩,⟨(R Z1631 u16 16),(R (R Z5812 u62 62) u126 126),(R Z1631 u16 16),(R Z1631 u16 16)⟩,(R (R Z2650 u20 20) u60 60)⟩,⟨⟨Z275,Z3880,Z275,Z275⟩,⟨Z1154,Z5254,Z1154,Z1154⟩,⟨Z1961,(R (R Z6975 u44 44) u108 108),Z1961,Z1961⟩,Z2855⟩,⟨⟨Z386,Z4826,Z386,Z386⟩,⟨(R Z1304 u81 81),(R (R (R (R Z5413 u20 20) u62 62) u84 84) u126 126),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2133 u97 97),(R (R Z7411 u16 16) u80 80),(R Z2133 u97 97),(R Z2133 u97 97)⟩,(R u124 Z3029 124)⟩,⟨⟨Z537,Z4982,Z537,Z537⟩,⟨Z1445,(R (R Z5579 u62 62) u126 126),Z1445,Z1445⟩,⟨(R u109 (R u103 Z2423 103) 109),Z7642,(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3699,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z959 u17 17) u20 20),Z5147,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1757,Z6723,Z1757,Z1757⟩,(R Z2759 u62 62)⟩,⟨⟨Z294,(R (R Z4749 u62 62) u126 126),Z294,Z294⟩,⟨Z1184,Z5299,Z1184,Z1184⟩,⟨(R u103 Z2007 103),(R (R Z7100 u44 44) u108 108),(R u103 Z2007 103),(R u103 Z2007 103)⟩,Z2879⟩,⟨⟨(R u65 Z447 65),Z4858,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1347,Z5447,Z1347,Z1347⟩,⟨Z2205,(R (R Z7436 u16 16) u80 80),Z2205,Z2205⟩,(R u124 Z3087 124)⟩,⟨⟨Z558,Z5028,Z558,Z558⟩,⟨(R u93 Z1485 93),Z5637,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u49 Z2492 49),(R (R Z7698 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3762,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u93 Z1076 93),(R (R Z5195 u20 20) u84 84),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u36 Z1825 36),(R (R Z6799 u44 44) u108 108),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2802⟩,⟨⟨Z331,Z4771,Z331,Z331⟩,⟨Z1211,(R (R Z5329 u20 20) u84 84),Z1211,Z1211⟩,⟨(R u103 Z2028 103),(R (R Z7181 u44 44) u108 108),(R u103 Z2028 103),(R u103 Z2028 103)⟩,(R u113 Z2921 113)⟩,⟨⟨Z489,Z4909,Z489,Z489⟩,⟨Z1370,Z5493,Z1370,Z1370⟩,⟨(R u45 Z2303 45),(R (R (R (R Z7470 u16 16) u44 44) u80 80) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R Z3237 u61 61)⟩,⟨⟨Z594,Z5066,Z594,Z594⟩,⟨(R u93 Z1531 93),Z5676,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2529 49),(R (R Z7778 u44 44) u108 108),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3825,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1127,(R (R Z5220 u62 62) u126 126),Z1127,Z1127⟩,⟨(R u109 (R u103 Z1911 103) 109),(R (R Z6894 u44 44) u108 108),(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,Z2828⟩,⟨⟨Z356,(R (R Z4798 u20 20) u84 84),Z356,Z356⟩,⟨(R Z1248 u84 84),(R (R Z5364 u20 20) u84 84),(R Z1248 u84 84),(R Z1248 u84 84)⟩,⟨(R u103 Z2064 103),(R (R Z7302 u16 16) u80 80),(R u103 Z2064 103),(R u103 Z2064 103)⟩,(R u124 Z2987 124)⟩,⟨⟨Z508,(R (R (R (R Z4950 u20 20) u62 62) u84 84) u126 126),Z508,Z508⟩,⟨Z1407,Z5531,Z1407,Z1407⟩,⟨(R Z2381 u126 126),(R (R Z7546 u44 44) u108 108),(R Z2381 u126 126),(R Z2381 u126 126)⟩,(R u124 Z3307 124)⟩,⟨⟨(R (R Z718 u77 77) u80 80),Z5088,(R (R Z718 u77 77) u80 80),(R (R Z718 u77 77) u80 80)⟩,⟨(R u93 Z1581 93),Z5734,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2586 49),Z3542⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z3617,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5126,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨Z1654,Z5842,Z1654,Z1654⟩,Z2681⟩,⟨⟨Z282,Z3884,Z282,Z282⟩,⟨Z1167,Z5262,Z1167,Z1167⟩,⟨Z1965,(R (R Z7009 u44 44) u108 108),Z1965,Z1965⟩,Z2864⟩,⟨⟨Z398,(R (R Z4836 u62 62) u126 126),Z398,Z398⟩,⟨Z1316,Z5422,Z1316,Z1316⟩,⟨(R (R Z2158 u44 44) u46 46),(R (R Z7422 u16 16) u80 80),(R (R Z2158 u44 44) u46 46),(R (R Z2158 u44 44) u46 46)⟩,(R u124 Z3033 124)⟩,⟨⟨Z543,Z4991,Z543,Z543⟩,⟨(R u124 Z1452 124),(R (R Z5596 u62 62) u126 126),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2456 u44 44) u46 46),Z7659,(R (R Z2456 u44 44) u46 46),(R (R Z2456 u44 44) u46 46)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z981,Z5164,Z981,Z981⟩,⟨(R (R Z1761 u97 97) u100 100),Z6740,(R (R Z1761 u97 97) u100 100),(R (R Z1761 u97 97) u100 100)⟩,Z2772⟩,⟨⟨Z298,Z4753,Z298,Z298⟩,⟨Z1195,Z5309,Z1195,Z1195⟩,⟨(R u103 Z2012 103),Z7113,(R u103 Z2012 103),(R u103 Z2012 103)⟩,Z2883⟩,⟨⟨Z465,Z4875,Z465,Z465⟩,⟨Z1354,Z5455,Z1354,Z1354⟩,⟨(R Z2214 u44 44),(R (R (R (R Z7446 u16 16) u44 44) u80 80) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u124 Z3096 124)⟩,⟨⟨Z562,(R (R Z5045 u62 62) u126 126),Z562,Z562⟩,⟨(R u93 Z1493 93),(R (R Z5645 u62 62) u126 126),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R Z7717 u44 44) u108 108),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,Z3454⟩⟩,⟨⟨⟨Z141,Z3773,Z141,Z141⟩,⟨(R Z1091 u81 81),(R (R Z5201 u20 20) u84 84),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u36 Z1834 36),(R (R Z6841 u44 44) u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,(R Z2812 u39 39)⟩,⟨⟨(R u103 Z335 103),Z4777,(R u103 Z335 103),(R u103 Z335 103)⟩,⟨Z1221,(R (R Z5341 u20 20) u84 84),Z1221,Z1221⟩,⟨(R u36 Z2042 36),(R (R (R (R Z7195 u16 16) u44 44) u80 80) u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u113 Z2939 113)⟩,⟨⟨Z496,Z4920,Z496,Z496⟩,⟨Z1380,Z5505,Z1380,Z1380⟩,⟨(R u109 Z2314 109),(R (R Z7474 u16 16) u80 80),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R Z3260 u125 125)⟩,⟨⟨(R (R Z613 u80 80) u108 108),Z5072,(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1553,(R (R Z5691 u62 62) u126 126),Z1553,Z1553⟩,⟨(R u113 Z2550 113),(R (R Z7798 u44 44) u108 108),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3830,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1135,Z5226,Z1135,Z1135⟩,⟨Z1928,(R (R Z6934 u16 16) u80 80),Z1928,Z1928⟩,(R u103 Z2832 103)⟩,⟨⟨Z363,Z4804,Z363,Z363⟩,⟨(R Z1252 u84 84),(R (R (R (R Z5371 u20 20) u62 62) u84 84) u126 126),(R Z1252 u84 84),(R Z1252 u84 84)⟩,⟨Z2072,(R (R Z7346 u44 44) u108 108),Z2072,Z2072⟩,Z2999⟩,⟨⟨Z512,Z4954,Z512,Z512⟩,⟨Z1411,Z5538,Z1411,Z1411⟩,⟨(R u45 Z2386 45),Z7577,(R u45 Z2386 45),(R u45 Z2386 45)⟩,Z3317⟩,⟨⟨(R Z722 u77 77),Z5093,(R Z722 u77 77),(R Z722 u77 77)⟩,⟨(R u93 Z1591 93),(R (R Z5741 u62 62) u126 126),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2591 49),Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38857 ok38857)
