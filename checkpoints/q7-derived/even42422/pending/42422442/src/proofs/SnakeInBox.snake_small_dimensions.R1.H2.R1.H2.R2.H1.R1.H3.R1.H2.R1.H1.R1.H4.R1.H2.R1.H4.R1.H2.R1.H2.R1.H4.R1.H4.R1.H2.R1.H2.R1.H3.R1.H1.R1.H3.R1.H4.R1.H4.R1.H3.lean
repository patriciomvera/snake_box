import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s37164 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473751) (lf 7674584203072756809742) (lf 57349)) (node (lf 8486322024707295297670) (lf 1134999475544096796) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 936859236700815496) (lf 138550008840270) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15906676901) (lf 882790748645785614) (lf 15906676901) (lf 15906676901))) (node (node (lf 92368171745412) (lf 878301993364799516) (lf 9076626829067826954262) (lf 92368171745412)) (node (lf 93091568025196665124454420) (lf 9298113862040845713436) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 6510223437) (lf 7379517383576880857140) (lf 6510223437) (lf 6510223437)) (node (lf 140203773485231) (lf 936839992360697894) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3557007381) (lf 12886327363) (lf 8781695115361749106744) (lf 3557007381)) (node (lf 516123) (lf 9371846796239801221150) (lf 516123) (lf 516123)) (node (lf 135804653068487) (lf 1008916280579457096) (lf 135804653068487) (lf 135804653068487)) (node (lf 16577781975) (lf 138004547862616) (lf 16577781975) (lf 16577781975))) (node (node (lf 14832345229) (lf 1008916280780783688) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115941660810297348) (lf 1135017068535447624) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6510338135) (lf 16845045787) (lf 6510338135) (lf 6510338135)) (node (lf 3375385) (lf 8560181037701221892104) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1597587) (lf 3514795) (lf 9002947934765865107470) (lf 1597587)) (node (lf 1044936279962452104) (lf 105564794486812) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 59928820162573) (lf 98967724081204) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577798375) (lf 1130504671472320532) (lf 16577798375) (lf 16577798375))) (node (node (lf 5167620109) (lf 92369580482590) (lf 6789149506826970382372) (lf 5167620109)) (node (lf 9002857884217955877012) (lf 1144006674933071902) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14430150867) (lf 9371846808334429126708) (lf 14430150867) (lf 14430150867)) (node (lf 893009) (lf 1130533261190987832) (lf 893009) (lf 893009))) (node (node (lf 954862087519248516) (lf 954862082686738484) (lf 1044942872669519940) (lf 954862087519248516)) (node (lf 2056363) (lf 9298167906335885885470) (lf 2056363) (lf 2056363)) (node (lf 6510288981) (lf 1135023667215827028) (lf 6510288981) (lf 6510288981)) (node (lf 2056315) (lf 5460866824533992112136) (lf 2056315) (lf 2056315))) (node (node (lf 15101075613) (lf 117653516173379) (lf 15101075613) (lf 15101075613)) (node (lf 56630151012359) (lf 1144037461929738336) (lf 56630151012359) (lf 56630151012359)) (node (lf 1144037465621446814) (lf 1130511267736879112) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3195173) (lf 9003056017858387312648) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3277173) (lf 9002749779680795328532) (lf 13221568645)) (node (lf 1062944631225090188) (lf 9297969746852769595420) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306960662733) (lf 112163072360524) (lf 130306960662733) (lf 130306960662733)) (node (lf 15638241449) (lf 1130504671606538262) (lf 15638241449) (lf 15638241449))) (node (node (lf 5301723143) (lf 1008893184392585246) (lf 9002947946860493013028) (lf 5301723143)) (node (lf 135802102669479) (lf 918829992099020830) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 9371954894725486215220) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329169461) (lf 1130534361507938372) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 963857191810515078) (lf 1135014320695902262) (lf 1098987168514900038) (lf 963857191810515078)) (node (lf 9298023808193998979228) (lf 12886327464) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1827019) (lf 9371954905720602493000) (lf 1827019) (lf 1827019)) (node (lf 14093884496544902529118) (lf 6789068426640514777096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1315106069256880132) (lf 1008923970718318659) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 57729259987013) (lf 954862088592457780) (lf 57729259987013) (lf 57729259987013)) (node (lf 106994141370981130044981282) (lf 1130537656016338952) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359035) (lf 7674521151578461880332) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764917767) (lf 3539325) (lf 9002947938064399990804) (lf 4764917767)) (node (lf 3691421747) (lf 1008911880117026844) (lf 3691421747) (lf 3691421747)) (node (lf 100949364644900102929465414) (lf 1144026467216113740) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 891802896575283236) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 663567) (lf 123158389915744) (lf 9076861025044543668262) (lf 663567)) (node (lf 3825655861) (lf 7379517371482252951582) (lf 3825655861) (lf 3825655861)) (node (lf 1761367) (lf 9298077847537477845046) (lf 1761367) (lf 1761367)) (node (lf 139104664330421) (lf 114355115524123) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1261056277933637652) (lf 123158187999299) (lf 9076861048134287851600) (lf 1261056277933637652)) (node (lf 1581245) (lf 100066833055798) (lf 1581245) (lf 1581245)) (node (lf 6241820701) (lf 1008923970718318670) (lf 6241820701) (lf 6241820701)) (node (lf 16980385985) (lf 7674584199774221926408) (lf 16980385985) (lf 16980385985))) (node (node (lf 1324087979878400006) (lf 6641539521041959993372) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 57729796874249) (lf 12886310990) (lf 57729796874249) (lf 57729796874249)) (node (lf 1876069) (lf 76974069055500) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 9076861010750892507148) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3359067) (lf 9076536752677232869390) (lf 1138821)) (node (lf 101716168335497) (lf 819749700650844188) (lf 101716168335497) (lf 101716168335497)) (node (lf 1044949476249731208) (lf 1135023665873649748) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 9003074085041038983332) (lf 936833944174329870) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 109962438189190) (lf 900805692213452828) (lf 7674737329858134196246) (lf 109962438189190)) (node (lf 134702322573477) (lf 9371909845535072895004) (lf 134702322573477) (lf 134702322573477)) (node (lf 663625) (lf 9297978767246163886132) (lf 663625) (lf 663625)) (node (lf 131407344877742) (lf 1062940781927301158) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 46732801187861) (lf 116561320198228) (lf 891820484265033796) (lf 46732801187861)) (node (lf 1548467) (lf 9298077834343338311710) (lf 1548467) (lf 1548467)) (node (lf 999917328870719638) (lf 954875284074168396) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9372058511608756486326) (lf 1062977065811017832) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960965571011592206) (lf 1144024269602144328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 125908377215173) (lf 1135019267558703180) (lf 125908377215173) (lf 125908377215173)) (node (lf 6376054863) (lf 698136016694919176) (lf 6376054863) (lf 6376054863)) (node (lf 3391773) (lf 8560226073697495678984) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3228003) (lf 1098956382189322254) (lf 1409359877)) (node (lf 11611234443) (lf 954858788983832604) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 1135006073821823028) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16040911047) (lf 936830094608564244) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 819741998096760862) (lf 7674674287159932289060) (lf 95118293049477)) (node (lf 65424767508519) (lf 105564660285470) (lf 65424767508519) (lf 65424767508519)) (node (lf 14430134419) (lf 9298077846437966217268) (lf 14430134419) (lf 14430134419)) (node (lf 7986913395) (lf 891820488761327684) (lf 7986913395) (lf 7986913395))) (node (node (lf 5838725143) (lf 1135006070465912884) (lf 8707908145663846449220) (lf 5838725143)) (node (lf 8389107765) (lf 98967590600756) (lf 8389107765) (lf 8389107765)) (node (lf 778333) (lf 1144031965982212182) (lf 778333) (lf 778333)) (node (lf 2089211) (lf 7674476113383164837896) (lf 2089211) (lf 2089211))) (node (node (lf 15033958558) (lf 138546787237955) (lf 15033958558) (lf 15033958558)) (node (lf 98531217821735768159698950) (lf 12886327468) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 12986944728738600517712) (lf 1130517864806744072) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3162407) (lf 5534662810227242549260) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 8560117993903508357140) (lf 11074183301)) (node (lf 96218744414351) (lf 7527091322972686172188) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886822541) (lf 123158188638304) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040960235) (lf 137998776336406) (lf 16040960235) (lf 16040960235))) (node (node (lf 96217938911367) (lf 11544101027) (lf 9076861023945032040484) (lf 96217938911367)) (node (lf 135801968418967) (lf 1008901984646594590) (lf 135801968418967) (lf 135801968418967)) (node (lf 117112149942421) (lf 105565330718774) (lf 117112149942421) (lf 117112149942421)) (node (lf 13724936101521842143284) (lf 1130517868967493702) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1543675913) (lf 112163071557699) (lf 9076861042636729712710) (lf 1543675913)) (node (lf 12953575607) (lf 123156980629600) (lf 12953575607) (lf 12953575607)) (node (lf 2056403) (lf 1144026463994495052) (lf 2056403) (lf 2056403)) (node (lf 115457101795695841518534718) (lf 666607517547266056) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 125905692598437) (lf 1144031961552699459) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120453641) (lf 1144013272942362676) (lf 44535120453641) (lf 44535120453641)) (node (lf 1876163) (lf 1130481581190922252) (lf 1876163) (lf 1876163)) (node (lf 3178821) (lf 7674674273965792755724) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208302727) (lf 3441023) (lf 1098959680724205588) (lf 11208302727)) (node (lf 12282388627) (lf 8265042150715703230492) (lf 12282388627) (lf 12282388627)) (node (lf 100949364644899552838074382) (lf 138550143057998) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1135037413930598572) (lf 137999715860516) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 663561) (lf 12886310979) (lf 8707746009480191049784) (lf 663561)) (node (lf 12416639157) (lf 900825489194156062) (lf 12416639157) (lf 12416639157)) (node (lf 48934106488855) (lf 1144014369366589494) (lf 48934106488855) (lf 48934106488855)) (node (lf 69826975260759) (lf 1044949473161969744) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 253979) (lf 138551552901244) (lf 1071984262045827160) (lf 253979)) (node (lf 581699) (lf 112163072311372) (lf 581699) (lf 581699)) (node (lf 15101305045) (lf 1144037459110920270) (lf 15101305045) (lf 15101305045)) (node (lf 3227907) (lf 7674674271766769500168) (lf 3227907) (lf 3227907))) (node (node (lf 100617059377319) (lf 7822131141761518780444) (lf 100617059377319) (lf 100617059377319)) (node (lf 99135754527527676485861384) (lf 138551351410812) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 1130534357749841932) (lf 7047258149) (lf 7047258149)) (node (lf 3457357) (lf 7674512145478718750734) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138823) (lf 3490139) (lf 882783598196326414) (lf 1138823)) (node (lf 128105521160357) (lf 94568469610524) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 1144031964640034902) (lf 15772262603) (lf 15772262603)) (node (lf 7047274535) (lf 1130531059349127182) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 954848888547205148) (lf 8560226081394077073430) (lf 9597722763)) (node (lf 134702591025317) (lf 94569275572254) (lf 134702591025317) (lf 134702591025317)) (node (lf 123159329734856) (lf 105565196501044) (lf 123159329734856) (lf 123159329734856)) (node (lf 7449976937) (lf 1130537658029604902) (lf 7449976937) (lf 7449976937))) (node (node (lf 99516339626117) (lf 138550143377532) (lf 9002902928456405270596) (lf 99516339626117)) (node (lf 1564851) (lf 1134993975838097438) (lf 1564851) (lf 1564851)) (node (lf 9076798001593970114710) (lf 1144026468424073292) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023657) (lf 1108013062084804712) (lf 2023657) (lf 2023657))) (node (node (lf 10671546511) (lf 963882483530252364) (lf 10671546511) (lf 10671546511)) (node (lf 117111747289221) (lf 138549740404814) (lf 117111747289221) (lf 117111747289221)) (node (lf 6375989279) (lf 1130485978969063432) (lf 6375989279) (lf 6375989279)) (node (lf 3522845) (lf 9076734907762302648328) (lf 3522845) (lf 3522845)))) (node (node (node (lf 2483134469) (lf 3178857) (lf 7674521155976508391444) (lf 2483134469)) (node (lf 15771984011) (lf 1144009973333737500) (lf 15771984011) (lf 15771984011)) (node (lf 130306155323595) (lf 918834391219273782) (lf 130306155323595) (lf 130306155323595)) (node (lf 15503777959) (lf 1130531059751780372) (lf 15503777959) (lf 15503777959))) (node (node (lf 774704907278172292) (lf 900806791725080606) (lf 7674728330355460833316) (lf 774704907278172292)) (node (lf 93696104730989123407855638) (lf 954857689606422558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327403610195) (lf 1144013269854961716) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880275) (lf 107758045659163) (lf 16577880275) (lf 16577880275))) (node (node (lf 100615985488019) (lf 105565331415094) (lf 936857580050448454) (lf 100615985488019)) (node (lf 12953559197) (lf 112161730134092) (lf 12953559197) (lf 12953559197)) (node (lf 778315) (lf 8265060189303468556360) (lf 778315) (lf 778315)) (node (lf 14020088513050675347548) (lf 5460875831733246869512) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 352291) (lf 963886874261880899) (lf 352291) (lf 352291)) (node (lf 1035945575462789314) (lf 117659422523478) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1585320401323098192) (lf 137997836812296) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3326247) (lf 639588118806249484) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1006706695) (lf 3187075) (lf 7674728321559367811092) (lf 1006706695)) (node (lf 131403384938639) (lf 8264961085922410414108) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854109071898132620) (lf 954873083842953288) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023324234301610) (lf 1130534358420930582) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 95668115988618) (lf 12886278307) (lf 882796792335859750) (lf 95668115988618)) (node (lf 135801968320663) (lf 864790095105261598) (lf 135801968320663) (lf 135801968320663)) (node (lf 134705007206549) (lf 1135012671428460598) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576213) (lf 1044943975603830854) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5972877321) (lf 13087801422) (lf 1098992666073038928) (lf 5972877321)) (node (lf 12819292335) (lf 105565197238324) (lf 12819292335) (lf 12819292335)) (node (lf 9224371956932425629850) (lf 9298122895628379537484) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2089213) (lf 9076464691784659927048) (lf 2089213) (lf 2089213))) (node (node (lf 99517413499013) (lf 1135030264486920288) (lf 99517413499013) (lf 99517413499013)) (node (lf 48933703852101) (lf 100067101491254) (lf 48933703852101) (lf 48933703852101)) (node (lf 1892547) (lf 738675560435449868) (lf 1892547) (lf 1892547)) (node (lf 3162439) (lf 882782498684698636) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13355835527) (lf 116561319460899) (lf 7305649325995941199894) (lf 13355835527)) (node (lf 1482805) (lf 8265060165114212745244) (lf 1482805) (lf 1482805)) (node (lf 5436465229) (lf 1144030865262624852) (lf 5436465229) (lf 5436465229)) (node (lf 1135037413527748780) (lf 1130534359360454692) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 14161191059) (lf 116561320181844) (lf 9076689898154307928120) (lf 14161191059)) (node (lf 106115288703145) (lf 963875883977457694) (lf 106115288703145) (lf 106115288703145)) (node (lf 65427317907527) (lf 9371909859828724056118) (lf 65427317907527) (lf 65427317907527)) (node (lf 13798732086116386390070) (lf 1071971070926241872) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 1269899) (lf 918844288233209928) (lf 1108015258624950360) (lf 1269899)) (node (lf 1630403) (lf 123158188589152) (lf 1630403) (lf 1630403)) (node (lf 14832804045) (lf 9372081013107238862932) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 9076626821371245559816) (lf 3416479) (lf 3416479))) (node (node (lf 127005875314855) (lf 810740302372831260) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035271) (lf 1144024268058640456) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 698140415144149006) (lf 7852564549) (lf 7852564549)) (node (lf 3457359) (lf 7305586271203111387150) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 9076689875064563744782) (lf 1204363)) (node (lf 1044936279962468516) (lf 1135001674567352348) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1679437) (lf 819754099905314868) (lf 1679437) (lf 1679437)) (node (lf 7986798663) (lf 1130538755930636302) (lf 7986798663) (lf 7986798663))) (node (node (lf 7453250302387237781643) (lf 1134992876326379548) (lf 1044917583902081046) (lf 7453250302387237781643)) (node (lf 6936804533563976614036) (lf 105564391850014) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123159329734856) (lf 1135012671294242868) (lf 123159329734856) (lf 123159329734856)) (node (lf 909417) (lf 1130517868027969592) (lf 909417) (lf 909417))) (node (node (lf 810733704834072708) (lf 105565196410932) (lf 8707800059272789360708) (lf 810733704834072708)) (node (lf 1466539) (lf 9371900839435329765406) (lf 1466539) (lf 1466539)) (node (lf 53332287348809) (lf 138551351017550) (lf 53332287348809) (lf 53332287348809)) (node (lf 2007225) (lf 1130537662727225452) (lf 2007225) (lf 2007225))) (node (node (lf 8191210140077751713934) (lf 1144026463994478659) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8412670170696942895236) (lf 1144030864859971668) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375)) (node (lf 3473695) (lf 1098953083654438920) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4630814725) (lf 3285391) (lf 6789140490831622602772) (lf 4630814725)) (node (lf 130304812884133) (lf 810733700068573212) (lf 130304812884133) (lf 130304812884133)) (node (lf 130305886871693) (lf 1008906383766847542) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257865) (lf 1130537656821645332) (lf 15638257865) (lf 15638257865))) (node (node (lf 7527046286980775231620) (lf 86866653634590) (lf 936838888352776228) (lf 7527046286980775231620)) (node (lf 101717107957927) (lf 1144008873956327454) (lf 101717107957927) (lf 101717107957927)) (node (lf 64327403610133) (lf 8265105214304626065460) (lf 64327403610133) (lf 64327403610133)) (node (lf 2007157) (lf 1130531062973005892) (lf 2007157) (lf 2007157))) (node (node (lf 118208171532423) (lf 918834384642531382) (lf 9002947965552190685254) (lf 118208171532423)) (node (lf 16980091061) (lf 123156846411872) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 7896161336625625464904) (lf 1810635) (lf 1810635)) (node (lf 114852565098911132447113276) (lf 639585919782993928) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1400995) (lf 1135023662652096579) (lf 1400995) (lf 1400995)) (node (lf 1035945575395639430) (lf 105565197271092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15101305041) (lf 1130533257969762312) (lf 15101305041) (lf 15101305041)) (node (lf 3424565) (lf 7674512144379207122956) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1543626759) (lf 3416479) (lf 936830092259754004) (lf 1543626759)) (node (lf 1071961176664260750) (lf 918839887569453084) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 44535523106831) (lf 954875282866208844) (lf 44535523106831) (lf 44535523106831)) (node (lf 139104127639757) (lf 1130494776941264932) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 122893) (lf 112163273637964) (lf 8707800042780114944038) (lf 122893)) (node (lf 9076626847213796245654) (lf 8264952079822667284510) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1098999269653364884) (lf 9298059833138968330294) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443547861) (lf 1071965573368102982) (lf 16443547861) (lf 16443547861))) (node (node (lf 5973155861) (lf 117660630409302) (lf 9003056057440805912656) (lf 5973155861)) (node (lf 17114325167) (lf 1135006073419169844) (lf 17114325167) (lf 17114325167)) (node (lf 8389402717) (lf 9372081008709192351820) (lf 8389402717) (lf 8389402717)) (node (lf 2089153) (lf 7674521149379438624776) (lf 2089153) (lf 2089153))) (node (node (lf 8412490009117514285188) (lf 1144052856904466556) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 48933166948361) (lf 1135007173199233078) (lf 48933166948361) (lf 48933166948361)) (node (lf 1925283) (lf 891797947766325260) (lf 1925283) (lf 1925283)) (node (lf 3293511) (lf 8781587004781436207116) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 95668451639324) (lf 7305739397988488773654) (lf 1122313)) (node (lf 64325255864341) (lf 1008892084881047580) (lf 64325255864341) (lf 64325255864341)) (node (lf 6510223439) (lf 1135030263077634144) (lf 6510223439) (lf 6510223439)) (node (lf 8523735143) (lf 882796796832153638) (lf 8523735143) (lf 8523735143))) (node (node (lf 7748434236364146507923) (lf 123158389948512) (lf 8781587028970692018232) (lf 7748434236364146507923)) (node (lf 864792845495992488) (lf 900806792127774750) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 103367511432038939215151126) (lf 918844288031883336) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577880247) (lf 127553751547992) (lf 16577880247) (lf 16577880247))) (node (node (lf 10478164998020038606860) (lf 954873085252239432) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 109962437705800) (lf 46734412161093) (lf 46734412161093)) (node (lf 14832738461) (lf 9372081019704308629600) (lf 14832738461) (lf 14832738461)) (node (lf 3383707) (lf 8560172030501967134728) (lf 3383707) (lf 3383707))) (node (node (lf 6715398561535624495238) (lf 918826693429919772) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912455598217) (lf 1008918478260535372) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241477) (lf 747682759824424974) (lf 15638241477) (lf 15638241477)) (node (lf 3539285) (lf 6125057700878335901710) (lf 3539285) (lf 3539285)))))) (node (node (node (node (node (lf 548871) (lf 3490135) (lf 738668410120208398) (lf 548871)) (node (lf 101716168335525) (lf 1144006674798854172) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560226109437932765320) (lf 139649520484430) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547845) (lf 1130511268139532302) (lf 16443547845) (lf 16443547845))) (node (node (lf 109960357789828) (lf 105564056289308) (lf 7674728322658879438870) (lf 109960357789828)) (node (lf 101716973740197) (lf 9371900838335818137628) (lf 101716973740197) (lf 101716973740197)) (node (lf 663629) (lf 7822239241346715402292) (lf 663629) (lf 663629)) (node (lf 140203773452463) (lf 1130517866820010022) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704491029) (lf 13087801518) (lf 8781713129760258621496) (lf 5704491029)) (node (lf 1007679) (lf 918821190637289502) (lf 1007679) (lf 1007679)) (node (lf 122609976533143) (lf 1135017070146060360) (lf 122609976533143) (lf 122609976533143)) (node (lf 16577781943) (lf 138004682096728) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572181645) (lf 1135017065582231619) (lf 121506572181645) (lf 121506572181645)) (node (lf 117111747322053) (lf 1144024267790205000) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338127) (lf 138005084799003) (lf 6510338127) (lf 6510338127)) (node (lf 3408153) (lf 8707754990291166740488) (lf 3408153) (lf 3408153)))) (node (node (node (lf 7158066364012550996100) (lf 3539297) (lf 9076734911060837531662) (lf 7158066364012550996100)) (node (lf 1400875) (lf 900815593455288348) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 954862088726675508) (lf 59928551661581) (lf 59928551661581)) (node (lf 15638257863) (lf 882790749048438804) (lf 15638257863) (lf 15638257863))) (node (node (lf 95118293049483) (lf 94568603738142) (lf 7674593222366639472676) (lf 95118293049483)) (node (lf 9002857885867424645268) (lf 95669055635486) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16309199059) (lf 7822338320538517733428) (lf 16309199059) (lf 16309199059)) (node (lf 860241) (lf 1130534360702631992) (lf 860241) (lf 860241))) (node (node (lf 1237015) (lf 954870335466537012) (lf 1062957271447437380) (lf 1237015)) (node (lf 2056347) (lf 9371954882630858309662) (lf 2056347) (lf 2056347)) (node (lf 5973385289) (lf 1144030866470584404) (lf 5973385289) (lf 5973385289)) (node (lf 1024123) (lf 5534653800828964536328) (lf 1024123) (lf 1024123))) (node (node (lf 12886196380) (lf 117660831105102) (lf 12886196380) (lf 12886196380)) (node (lf 98530627489893313900199942) (lf 1144052855092527228) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1843297) (lf 891797947497889800) (lf 1843297) (lf 1843297)) (node (lf 3260709) (lf 9003074032256896827400) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3309941) (lf 7674593213570546450452) (lf 10000375941)) (node (lf 1062952877763674252) (lf 9371756723147742019612) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 130306155323533) (lf 12886327374) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638012073) (lf 1130511268676403222) (lf 15638012073) (lf 15638012073))) (node (node (lf 5301854223) (lf 1008913529518686238) (lf 9076734923155465437220) (lf 5301854223)) (node (lf 135802102669463) (lf 95668115456030) (lf 135802102669463) (lf 135802102669463)) (node (lf 102762974726248130400632852) (lf 9372080995515052818484) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 13724936101522781798452) (lf 1130537660042870852) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 963870386419851410) (lf 1144014369366499382) (lf 1107994367903858758) (lf 963870386419851410)) (node (lf 4228309023) (lf 109962841096264) (lf 4228309023) (lf 4228309023)) (node (lf 2056415) (lf 9372081006510169096264) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529086) (lf 7231790284410349322248) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10773348927598900822020) (lf 1008923977362178134) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 40136939708425) (lf 963869287847215156) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892581) (lf 1107970729612066824) (lf 1892581) (lf 1892581)) (node (lf 3391803) (lf 675616915825278988) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3359103) (lf 9076734914359372414996) (lf 4765048839)) (node (lf 12282405043) (lf 1135012669683630108) (lf 12282405043) (lf 12282405043)) (node (lf 100948774286038799349235726) (lf 116559910174798) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 1130512369127571492) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 106505) (lf 11678351395) (lf 7305793459875714990136) (lf 106505)) (node (lf 171527639580724) (lf 7527091324072197799966) (lf 171527639580724) (lf 171527639580724)) (node (lf 48934106587207) (lf 9371864823832450269238) (lf 48934106587207) (lf 48934106587207)) (node (lf 134705544077493) (lf 114359611883600) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1261056277933637640) (lf 123158390112352) (lf 9003083079038570184784) (lf 1261056277933637640)) (node (lf 1581241) (lf 1008906383364194358) (lf 1581241) (lf 1581241)) (node (lf 8389369933) (lf 1135024762163740750) (lf 8389369933) (lf 8389369933)) (node (lf 1843393) (lf 8707601867903835865096) (lf 1843393) (lf 1843393))) (node (node (lf 1324114369164140578) (lf 6715326497336932417564) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 57730333745161) (lf 116561118855252) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315726437) (lf 137998105247756) (lf 7315726437) (lf 7315726437)) (node (lf 3293515) (lf 5534689832924518449166) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1204357) (lf 3391835) (lf 7674674275065304383502) (lf 1204357)) (node (lf 128105521160359) (lf 105564660269084) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663051) (lf 1144030865128407124) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1130517865209397262) (lf 1892455) (lf 1892455))) (node (node (lf 109962438189188) (lf 900827138327379996) (lf 891795195497594902) (lf 109962438189188)) (node (lf 134702322573461) (lf 9298167905236374257692) (lf 134702322573461) (lf 134702322573461)) (node (lf 794705) (lf 9371765743541136310324) (lf 794705) (lf 794705)) (node (lf 139654017663150) (lf 1130533259983028262) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 99516339626131) (lf 117660831826006) (lf 8560181070686570725444) (lf 99516339626131)) (node (lf 1548459) (lf 9371864810638310735902) (lf 1548459) (lf 1548459)) (node (lf 1108007568553951382) (lf 963882483328925772) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023669) (lf 1130533264412213352) (lf 2023669) (lf 2023669))) (node (node (lf 10551960982613777399830) (lf 112155421147203) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 117111478853765) (lf 1144026466813460556) (lf 117111478853765) (lf 117111478853765)) (node (lf 8523604055) (lf 698139315229851656) (lf 8523604055) (lf 8523604055)) (node (lf 3440925) (lf 8707800026287440527368) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3260771) (lf 1107963581578280974) (lf 2483101701)) (node (lf 15772000427) (lf 963865988238589980) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 1144013273076580404) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040911015) (lf 1130517865612050452) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093893) (lf 878301993499017246) (lf 828752497295687716) (lf 112710479093893)) (node (lf 65424767508503) (lf 900814494077878302) (lf 65424767508503) (lf 65424767508503)) (node (lf 16309182611) (lf 9371864822732938641460) (lf 16309182611) (lf 16309182611)) (node (lf 16577896691) (lf 1130512371275055172) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691175943) (lf 1135014320561684532) (lf 9003056050843736145988) (lf 3691175943)) (node (lf 8389107741) (lf 100067102228534) (lf 8389107741) (lf 8389107741)) (node (lf 761939) (lf 1135030264285593696) (lf 761939) (lf 761939)) (node (lf 2056435) (lf 630578720528236552) (lf 2056435) (lf 2056435))) (node (node (lf 15033958556) (lf 138551552344142) (lf 15033958556) (lf 15033958556)) (node (lf 127008023060679) (lf 112161864384588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1585320401457348696) (lf 74772696489992) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3211559) (lf 6051171644292049518604) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221666949) (lf 3277175) (lf 8707691946493453205524) (lf 13221666949)) (node (lf 131403384971431) (lf 819740899323330588) (lf 131403384971431) (lf 131403384971431)) (node (lf 8707854109071898132676) (lf 138551351427196) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15906726091) (lf 1130531059885998102) (lf 15906726091) (lf 15906726091))) (node (node (lf 783713206178758790) (lf 13087637672) (lf 8707691956389057855526) (lf 783713206178758790)) (node (lf 105015642742935) (lf 1135002774213197854) (lf 105015642742935) (lf 105015642742935)) (node (lf 134704470319253) (lf 954868686333313078) (lf 134704470319253) (lf 134704470319253)) (node (lf 16980549875) (lf 108857557303323) (lf 16980549875) (lf 16980549875))) (node (node (lf 3825393685) (lf 112163273834572) (lf 1044949469739286608) (lf 3825393685)) (node (lf 12953575599) (lf 138550143418492) (lf 12953575599) (lf 12953575599)) (node (lf 1728667) (lf 7896161338824648720460) (lf 1728667) (lf 1728667)) (node (lf 17114783983) (lf 8559955857719852957704) (lf 17114783983) (lf 17114783983))) (node (node (lf 99517145063557) (lf 1144031966183538774) (lf 99517145063557) (lf 99517145063557)) (node (lf 57730333745223) (lf 105565331488822) (lf 57730333745223) (lf 57730333745223)) (node (lf 1876131) (lf 698139315498287116) (lf 1876131) (lf 1876131)) (node (lf 3195205) (lf 828739303156154380) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355786375) (lf 3473791) (lf 8707908119275567382548) (lf 13355786375)) (node (lf 16308953267) (lf 9371846795140289593372) (lf 16308953267) (lf 16308953267)) (node (lf 1712209) (lf 139649654702158) (lf 1712209) (lf 1712209)) (node (lf 1067481769849749676) (lf 1130531060825522212) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1225023080049508360) (lf 13087801516) (lf 7674737348549831868472) (lf 1225023080049508360)) (node (lf 106115288719529) (lf 918839887703670814) (lf 106115288719529) (lf 106115288719529)) (node (lf 65426915254295) (lf 8265096208204882935862) (lf 65426915254295) (lf 65426915254295)) (node (lf 69826975260727) (lf 1130531063778312272) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 1286299) (lf 139650862964862) (lf 1099005860212703320) (lf 1286299)) (node (lf 614467) (lf 12886278222) (lf 614467) (lf 614467)) (node (lf 15101305037) (lf 1144052852273938510) (lf 15101305037) (lf 15101305037)) (node (lf 3318163) (lf 828737104132898824) (lf 3318163) (lf 3318163))) (node (node (lf 96218610196615) (lf 9297870667660967264284) (lf 96218610196615) (lf 96218610196615)) (node (lf 114912455614661) (lf 139650863038590) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 1130537656284774412) (lf 7852630117) (lf 7852630117)) (node (lf 3490125) (lf 666610816082149390) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204359) (lf 3539291) (lf 8707745986390446866446) (lf 1204359)) (node (lf 128104447385737) (lf 954857689472204828) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 1135030262943416416) (lf 13758980235) (lf 13758980235)) (node (lf 7986864231) (lf 1062934733740933134) (lf 7986864231) (lf 7986864231))) (node (node (lf 11476770955) (lf 963856087936163868) (lf 8781587010278994346006) (lf 11476770955)) (node (lf 134702591025301) (lf 95668787200030) (lf 134702591025301) (lf 134702591025301)) (node (lf 14027423944) (lf 954868686199095348) (lf 14027423944) (lf 14027423944)) (node (lf 7449976913) (lf 1130538757541249062) (lf 7449976913) (lf 7449976913))) (node (node (lf 117108525670533) (lf 138551552753788) (lf 9076689904751377694788) (lf 117108525670533)) (node (lf 1564843) (lf 1144001175227056158) (lf 1564843) (lf 1564843)) (node (lf 53332287348821) (lf 116561118134350) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023609) (lf 1130538761970434152) (lf 2023609) (lf 2023609))) (node (node (lf 12819095703) (lf 1008918477656555596) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172896167502018) (lf 963886879764824148) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8523603999) (lf 738675560167014408) (lf 8523603999) (lf 8523603999)) (node (lf 3359007) (lf 1044909887320686600) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630618117) (lf 3211625) (lf 675621313871790100) (lf 4630618117)) (node (lf 95119232770189) (lf 6715425576528734748700) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724082829) (lf 100067235708982) (lf 114912724082829) (lf 114912724082829)) (node (lf 9076870068535266164902) (lf 1062934734143586324) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918820095354028164) (lf 900827138461597726) (lf 882795692824231972) (lf 918820095354028164)) (node (lf 93696104703966975552176150) (lf 963864888861179934) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 64327135158341) (lf 8265096207105371308084) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577880243) (lf 107762542116932) (lf 16577880243) (lf 16577880243))) (node (node (lf 118208171532435) (lf 105565330628662) (lf 8560226107782356140102) (lf 118208171532435)) (node (lf 16980123837) (lf 11544100942) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 963880277192065096) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 14020088513050675347516) (lf 5534662808028219293704) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 417827) (lf 963886881576763476) (lf 417827) (lf 417827)) (node (lf 963880284776317062) (lf 123156980662368) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 15101321425) (lf 1044920334828765192) (lf 15101321425) (lf 15101321425)) (node (lf 3244331) (lf 9076437672385918910476) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3219847) (lf 882786896731209748) (lf 1543577607)) (node (lf 855780147877691534) (lf 9297978754052024352796) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854107422429315212) (lf 1008916279371497544) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 1130537656955863062) (lf 1941613) (lf 1941613))) (node (node (lf 95668115988614) (lf 13087801512) (lf 8707745999584586399782) (lf 95668115988614)) (node (lf 7010591510958326464662) (lf 7379508364282998194206) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 1144019870683217974) (lf 134704470204565) (lf 134704470204565)) (node (lf 16980549861) (lf 1130531063107223622) (lf 16980549861) (lf 16980549861))) (node (node (lf 5973155863) (lf 116561118781524) (lf 1107999865461997648) (lf 5973155863)) (node (lf 12819292319) (lf 900818892795478068) (lf 12819292319) (lf 12819292319)) (node (lf 1810525) (lf 9371909871923351961676) (lf 1810525) (lf 1810525)) (node (lf 17114833121) (lf 6789077433839769534472) (lf 17114833121) (lf 17114833121))) (node (node (lf 125906229502117) (lf 1144037459110920259) (lf 125906229502117) (lf 125906229502117)) (node (lf 57729796874309) (lf 954863188104085558) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892515) (lf 1130494775330652172) (lf 1892515) (lf 1892515)) (node (lf 3211591) (lf 936825694213242892) (lf 3211591) (lf 3211591)))) (node (node (node (lf 11208417415) (lf 139651063988259) (lf 7674584207470803320854) (lf 11208417415)) (node (lf 33538930286629) (lf 9298077833243826683932) (lf 33538930286629) (lf 33538930286629)) (node (lf 5436465225) (lf 1008923975952891990) (lf 5436465225) (lf 5436465225)) (node (lf 1957999) (lf 1130537657895387172) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 123156845821987) (lf 936849883469054008) (lf 12013723795)) (node (lf 12953526453) (lf 1008911880251244574) (lf 12953526453) (lf 12953526453)) (node (lf 65426780905495) (lf 9298167919530025418806) (lf 65426780905495) (lf 65426780905495)) (node (lf 13798700558169410289718) (lf 1130534362313244752) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 1286173) (lf 109956397858883) (lf 9003074085033454960744) (lf 1286173)) (node (lf 1663171) (lf 138551351378044) (lf 1663171) (lf 1663171)) (node (lf 16980353237) (lf 9298167937122211463254) (lf 16980353237) (lf 16980353237)) (node (lf 3449251) (lf 7305793433487435923464) (lf 3449251) (lf 3449251))) (node (node (lf 127004935774343) (lf 819747501627588636) (lf 127004935774343) (lf 127004935774343)) (node (lf 114912455614601) (lf 112161729396812) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 1130485979371716622) (lf 7852564517) (lf 7852564517)) (node (lf 3277139) (lf 7674521152677973508110) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1335435) (lf 3440993) (lf 936826793724870670) (lf 1335435)) (node (lf 1044928033423917192) (lf 1144008873822109724) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 42336231399437) (lf 105565197287476) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798631) (lf 1130485979774369812) (lf 7986798631) (lf 7986798631))) (node (node (lf 1155085) (lf 1135014318951071772) (lf 8707908120375079010326) (lf 1155085)) (node (lf 9002857885867424759972) (lf 918826693564137502) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1728595) (lf 1144019870549000244) (lf 1728595) (lf 1728595)) (node (lf 909393) (lf 138001058037816) (lf 909393) (lf 909393))) (node (node (lf 954848892909928580) (lf 107215270084660) (lf 8781587035567761784900) (lf 954848892909928580)) (node (lf 1466523) (lf 8265105202209998159902) (lf 1466523) (lf 1466523)) (node (lf 6510288983) (lf 139650862661710) (lf 6510288983) (lf 6510288983)) (node (lf 16443580601) (lf 1130537662861443182) (lf 16443580601) (lf 16443580601))) (node (node (lf 12953313437) (lf 1144026468625399884) (lf 12953313437) (lf 12953313437)) (node (lf 8412670172895966150788) (lf 1008923975550238806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17114587351) (lf 828747552714588168) (lf 17114587351) (lf 17114587351)) (node (lf 3490079) (lf 1107960283043397640) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9463472261) (lf 3457393) (lf 7231862348601457147924) (lf 9463472261)) (node (lf 130303739076749) (lf 7822230220953321111580) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510062301381) (lf 1135007173333450806) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638257833) (lf 1130538756333289492) (lf 15638257833) (lf 15638257833))) (node (node (lf 918828892453707908) (lf 107212987547678) (lf 8560226089090658467876) (lf 918828892453707908)) (node (lf 105015777091751) (lf 810743601041932318) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327672045637) (lf 9298122882434240004148) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727329415221) (lf 1062957274601717828) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 118209782210711) (lf 954863182198366262) (lf 9076734941847163109446) (lf 118209782210711)) (node (lf 12684992669) (lf 138550009200764) (lf 12684992669) (lf 12684992669)) (node (lf 2056413) (lf 9371900862525073948744) (lf 2056413) (lf 2056413)) (node (lf 16980549869) (lf 9002650693891923230728) (lf 16980549869) (lf 16980549869))) (node (node (lf 1466531) (lf 1135023667417153620) (lf 1466531) (lf 1466531)) (node (lf 1646665) (lf 900818893063913524) (lf 1646665) (lf 1646665)) (node (lf 1843421) (lf 1071941932593037320) (lf 1843421) (lf 1843421)) (node (lf 3359031) (lf 666609716570521612) (lf 3359031) (lf 3359031)))) (node (node (node (lf 2617368583) (lf 3441021) (lf 8560226080294565445652) (lf 2617368583)) (node (lf 1071961176664227982) (lf 105563585888284) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 61028331806735) (lf 963882482120966220) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 1130504672546062372) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5435940877) (lf 116561320149076) (lf 8781587019075087368230) (lf 5435940877)) (node (lf 9076653869361651826838) (lf 9297969747952281223198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1098995421161226388) (lf 9371846809433940754486) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443547829) (lf 1130534361642156102) (lf 16443547829) (lf 16443547829))) (node (node (lf 5973155849) (lf 117660629778499) (lf 9076843033735778336848) (lf 5973155849)) (node (lf 17114325151) (lf 1144013272673927220) (lf 17114325151) (lf 17114325151)) (node (lf 6510321693) (lf 1008922871206674510) (lf 6510321693) (lf 6510321693)) (node (lf 17114603713) (lf 675614716802023432) (lf 17114603713) (lf 17114603713))) (node (node (lf 8412526037914533249156) (lf 756691609286066204) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57729259970569) (lf 1144014372453990454) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990851) (lf 1130512367516958732) (lf 1990851) (lf 1990851)) (node (lf 3342663) (lf 9002947933666353479692) (lf 3342663) (lf 3342663)))) (node (node (node (lf 598025) (lf 107214061928476) (lf 7674674279463350894614) (lf 598025)) (node (lf 64324987297813) (lf 1134992876326469660) (lf 64324987297813) (lf 64324987297813)) (node (lf 663631) (lf 1144037462332391520) (lf 663631) (lf 663631)) (node (lf 7449927759) (lf 1130511269750145062) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 138551552737404) (lf 1062950674377670712) (lf 1220629)) (node (lf 516157) (lf 7822320294045380313118) (lf 516157) (lf 516157)) (node (lf 135804116164807) (lf 109964048318536) (lf 135804116164807) (lf 135804116164807)) (node (lf 17114783975) (lf 138004279394392) (lf 17114783975) (lf 17114783975))) (node (node (lf 10537312397) (lf 963880277192015939) (lf 10537312397) (lf 10537312397)) (node (lf 46734412128261) (lf 954873083440300104) (lf 46734412128261) (lf 46734412128261)) (node (lf 16980353181) (lf 137998104748044) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 8707745983091911983112) (lf 3244303) (lf 3244303))) (node (node (lf 8486322024707362447522) (lf 954855490448949276) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 128106595131529) (lf 1135019267827138636) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638241445) (lf 1130494775464869902) (lf 15638241445) (lf 15638241445)) (node (lf 3359063) (lf 6789140487533087719438) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539287) (lf 8560027918612425900046) (lf 77978150488493595035746308)) (node (lf 92919941079177) (lf 95669055619100) (lf 92919941079177) (lf 92919941079177)) (node (lf 1044945627757707400) (lf 963886880033259604) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16443547813) (lf 891797947900542990) (lf 16443547813) (lf 16443547813))) (node (node (lf 900812293645844612) (lf 105563585798172) (lf 882787996242837526) (lf 900812293645844612)) (node (lf 101716973740181) (lf 8265105201110486532124) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510223433) (lf 7896026217641687826484) (lf 6510223433) (lf 6510223433)) (node (lf 139654017663206) (lf 137999850078246) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 5704687637) (lf 109964250431560) (lf 9076861034940148318264) (lf 5704687637)) (node (lf 94905178124558540946620442) (lf 7896125284738862252062) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 135804116066455) (lf 1144024269400817736) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577650871) (lf 138005084799064) (lf 16577650871) (lf 16577650871))) (node (node (lf 8117414155484147122316) (lf 1135017070347386952) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840344261) (lf 954875282463555660) (lf 125907840344261) (lf 125907840344261)) (node (lf 8523620447) (lf 698134917183275016) (lf 8523620447) (lf 8523620447)) (node (lf 3424537) (lf 9002902895471056437256) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1089541) (lf 3162467) (lf 1044913185855569934) (lf 1089541)) (node (lf 1342130965958639626) (lf 918829991964803100) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 100344827939109294114947140) (lf 963869287981432884) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15638257831) (lf 1130511268542185492) (lf 15638257831) (lf 15638257831))) (node (node (lf 112710479093899) (lf 107214061944862) (lf 747687704002871332) (lf 112710479093899)) (node (lf 1499191) (lf 810742501530304542) (lf 1499191) (lf 1499191)) (node (lf 14295916691) (lf 7896125296833490157620) (lf 14295916691) (lf 14295916691)) (node (lf 1657385143260479568) (lf 1130537659237564472) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 2080563219) (lf 1008905279020490804) (lf 1098986069003272260) (lf 2080563219)) (node (lf 9224227824150015983770) (lf 9372080983420424912926) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510288969) (lf 1008923977160851542) (lf 6510288969) (lf 6510288969)) (node (lf 1040507) (lf 6124949611188743929864) (lf 1040507) (lf 1040507))) (node (node (lf 15033680028) (lf 123151745400899) (lf 15033680028) (lf 15033680028)) (node (lf 98531217785703672605851654) (lf 98967724851252) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 53332555800657) (lf 1130512367248523272) (lf 53332555800657) (lf 53332555800657)) (node (lf 3309861) (lf 9076861008551869251592) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3162487) (lf 7674674278363839266836) (lf 11074117765)) (node (lf 8707709974640019669132) (lf 864791194482688028) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306960629957) (lf 116561118871636) (lf 130306960629957) (lf 130306960629957)) (node (lf 1049465172316979368) (lf 1130512368188047382) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961593097067773902854) (lf 1134993975838007326) (lf 1098968476817227812) (lf 9961593097067773902854)) (node (lf 100617327796375) (lf 954858789118050334) (lf 100617327796375) (lf 100617327796375)) (node (lf 102762974726246480931749908) (lf 900825490804768822) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13724936101522781667380) (lf 1130538759554515012) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 963870385950048390) (lf 109964049014856) (lf 8707908146763358076998) (lf 963870385950048390)) (node (lf 8523341879) (lf 112161864351820) (lf 8523341879) (lf 8523341879)) (node (lf 1826971) (lf 1008918473160114252) (lf 1826971) (lf 1826971)) (node (lf 14093884496544902398014) (lf 7305577260705321746440) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 99517413531813) (lf 1135024762163740739) (lf 99517413531813) (lf 99517413531813)) (node (lf 48933703852103) (lf 1008905284121002036) (lf 48933703852103) (lf 48933703852103)) (node (lf 1925349) (lf 1130538755527983112) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 7305649320498383061004) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3383707) (lf 1044916484390453268) (lf 9597689991)) (node (lf 12148170899) (lf 1144019868938387484) (lf 12148170899) (lf 12148170899)) (node (lf 100949364644900102929465358) (lf 117659421818958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 936838892849070116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 5435924489) (lf 13087654060) (lf 7674728341350577111096) (lf 5435924489)) (node (lf 106115288719541) (lf 8264961087021922041886) (lf 106115288719541) (lf 106115288719541)) (node (lf 52232775721031) (lf 1008906378532208694) (lf 52232775721031) (lf 52232775721031)) (node (lf 9298262528114529304756) (lf 114357464399952) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1261056277933621256) (lf 138551351337084) (lf 9076870055333542608976) (lf 1261056277933621256)) (node (lf 1597507) (lf 1144014372185554998) (lf 1597507) (lf 1597507)) (node (lf 6241755165) (lf 1144031961552699470) (lf 6241755165) (lf 6241755165)) (node (lf 139654889996480) (lf 8707610875103090622472) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 1324114368157466630) (lf 7379409283991684235292) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 99135164195684672269221896) (lf 117660630483030) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7852597349) (lf 1130531059214909452) (lf 7852597349) (lf 7852597349)) (node (lf 3375437) (lf 6051198666989325418510) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1335429) (lf 3440987) (lf 828740402667782158) (lf 1335429)) (node (lf 128104447402121) (lf 900814493943660572) (lf 128104447402121) (lf 128104447402121)) (node (lf 5302231115) (lf 1008923975818674262) (lf 5302231115) (lf 5302231115)) (node (lf 7986815079) (lf 85221681332238) (lf 7986815079) (lf 7986815079))) (node (node (lf 1138699) (lf 85767142006812) (lf 8560181045397803286550) (lf 1138699)) (node (lf 103916265447573) (lf 9371954881531346681884) (lf 103916265447573) (lf 103916265447573)) (node (lf 123709085556937) (lf 900825490670551092) (lf 123709085556937) (lf 123709085556937)) (node (lf 139654017630382) (lf 1071947981182058534) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 117108525670547) (lf 123156980039747) (lf 8707755023276515573828) (lf 117108525670547)) (node (lf 1548443) (lf 963857187447881758) (lf 1548443) (lf 1548443)) (node (lf 1108003719927611542) (lf 1008918479602712652) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577896681) (lf 1130534363923857512) (lf 16577896681) (lf 16577896681))) (node (node (lf 10551960982613777399822) (lf 112163272900684) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 125907571875973) (lf 117659019165774) (lf 125907571875973) (lf 125907571875973)) (node (lf 6376054815) (lf 1130484879457419272) (lf 6376054815) (lf 6376054815)) (node (lf 3473693) (lf 8781587002582412951560) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3309923) (lf 9076861011850404134926) (lf 4630585349)) (node (lf 11745452171) (lf 1008901984512376860) (lf 11745452171) (lf 11745452171)) (node (lf 100344827939109294114897932) (lf 105565331505206) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577781959) (lf 81372115566612) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835717) (lf 105564056305694) (lf 8707691955289546227748) (lf 112711552835717)) (node (lf 65424633159703) (lf 918828892587393054) (lf 65424633159703) (lf 65424633159703)) (node (lf 8929188018558074372242) (lf 1008905279020580916) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662547) (lf 936856485035114564) (lf 16443662547) (lf 16443662547))) (node (node (lf 5838921751) (lf 1144013269854871604) (lf 9003074065242245660740) (lf 5838921751)) (node (lf 12953559221) (lf 12886311080) (lf 12953559221) (lf 12953559221)) (node (lf 761931) (lf 1144037463540351072) (lf 761931) (lf 761931)) (node (lf 2056427) (lf 8559919828922833928200) (lf 2056427) (lf 2056427))) (node (node (lf 303139) (lf 139646433083459) (lf 303139) (lf 303139)) (node (lf 118210990497927) (lf 11678351438) (lf 118210990497927) (lf 118210990497927)) (node (lf 1585320401457348688) (lf 85221278679048) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 6789041407241773760524) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221798021) (lf 3342711) (lf 8781478922788425629716) (lf 13221798021)) (node (lf 131403384971407) (lf 7822239228152575868956) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 139650863054974) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 15906726059) (lf 1062934734277804054) (lf 15906726059) (lf 15906726059))) (node (node (lf 86871016292486) (lf 11678318755) (lf 7305793449980110340134) (lf 86871016292486)) (node (lf 135802505322663) (lf 1144009973467955230) (lf 135802505322663) (lf 135802505322663)) (node (lf 134705007206597) (lf 963875885588070454) (lf 134705007206597) (lf 134705007206597)) (node (lf 16443662549) (lf 108862053744710) (lf 16443662549) (lf 16443662549))) (node (node (lf 5972877333) (lf 12886237262) (lf 1062963868517204048) (lf 5972877333)) (node (lf 12953575583) (lf 139649655046270) (lf 12953575583) (lf 12953575583)) (node (lf 2056395) (lf 8265096220299510841420) (lf 2056395) (lf 2056395)) (node (lf 140204310388959) (lf 8707529810309797806088) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 125906229469349) (lf 1135030262339436640) (lf 125906229469349) (lf 125906229469349)) (node (lf 48933166964745) (lf 900819992575541302) (lf 48933166964745) (lf 48933166964745)) (node (lf 1925351) (lf 1130484879725854732) (lf 1925351) (lf 1925351)) (node (lf 3293509) (lf 8707691942095406694412) (lf 3293509) (lf 3293509)))) (node (node (node (lf 10134610055) (lf 3506559) (lf 9076861015148939018260) (lf 10134610055)) (node (lf 16308920467) (lf 7822338307344378200092) (lf 16308920467) (lf 16308920467)) (node (lf 53331750412365) (lf 1008922876441264212) (lf 53331750412365) (lf 53331750412365)) (node (lf 1135037413930401964) (lf 1062939682415673380) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 10134659219) (lf 109964250415176) (lf 891813887195267128) (lf 10134659219)) (node (lf 12953526455) (lf 105563720106014) (lf 12953526455) (lf 12953526455)) (node (lf 65426781003847) (lf 8265105215404137693238) (lf 65426781003847) (lf 65426781003847)) (node (lf 69826975031351) (lf 1062963871671484496) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1302683) (lf 139650862661699) (lf 1108013059601662040) (lf 1302683)) (node (lf 680003) (lf 116561118822484) (lf 680003) (lf 680003)) (node (lf 16980386013) (lf 9298167936022699835476) (lf 16980386013) (lf 16980386013)) (node (lf 3326211) (lf 8560117987306438590472) (lf 3326211) (lf 3326211))) (node (node (lf 127005338443943) (lf 94569275555868) (lf 127005338443943) (lf 127005338443943)) (node (lf 128106595147973) (lf 954873083708735560) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 698139315632504846) (lf 7315693637) (lf 7315693637)) (node (lf 3359055) (lf 6051207674188580175886) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335431) (lf 3318163) (lf 9076680867865308987406) (lf 1335431)) (node (lf 128105521160329) (lf 963864888726962204) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772246155) (lf 1144037462198173792) (lf 15772246155) (lf 15772246155)) (node (lf 7449927751) (lf 1071941932995690510) (lf 7449927751) (lf 7449927751))) (node (node (lf 13624254603) (lf 1008892084880957468) (lf 9002947939163911618582) (lf 13624254603)) (node (lf 103915996881045) (lf 810740302507048990) (lf 103915996881045) (lf 103915996881045)) (node (lf 15034097868) (lf 963875885453852724) (lf 15034097868) (lf 15034097868)) (node (lf 909421) (lf 1130511270958104632) (lf 909421) (lf 909421))) (node (node (lf 117110136348821) (lf 139651064381566) (lf 936856480538820676) (lf 117110136348821)) (node (lf 1564827) (lf 8265096195010743402526) (lf 1564827) (lf 1564827)) (node (lf 48934106603593) (lf 117660629778510) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577798329) (lf 1130534364192292972) (lf 16577798329) (lf 16577798329))) (node (node (lf 12819095695) (lf 1008918473160097859) (lf 12819095695) (lf 12819095695)) (node (lf 7822338331541218279556) (lf 1008922876038611028) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101321431) (lf 1130493675550572552) (lf 15101321431) (lf 15101321431)) (node (lf 3408159) (lf 1062924286098604040) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483200005) (lf 3309929) (lf 8559964871516177481748) (lf 2483200005)) (node (lf 130303739125925) (lf 864790094971043868) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 954863188238303286) (lf 130305886871749) (lf 130305886871749)) (node (lf 1908841) (lf 1130533258775068692) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 918821190502998046) (lf 7674737337554715590692) (lf 918828891447050372)) (node (lf 93696104730989123407757334) (lf 1008900885134966814) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327403610181) (lf 9298113875234985246772) (lf 64327403610181) (lf 64327403610181)) (node (lf 16309182643) (lf 138001863344196) (lf 16309182643) (lf 16309182643))) (node (node (lf 118209782145171) (lf 107215270101046) (lf 8707800060372300988486) (lf 118209782145171)) (node (lf 12685058221) (lf 116559776645204) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 1008916274136858696) (lf 1827037) (lf 1827037)) (node (lf 14020088513050675216444) (lf 6789041405042750504968) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1351843) (lf 1008922871206674499) (lf 1351843) (lf 1351843)) (node (lf 1035937878814244998) (lf 138550143451260) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15101321425) (lf 1130531058946473992) (lf 15101321425) (lf 15101321425)) (node (lf 3375413) (lf 6789068428839538032652) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2617319431) (lf 3375485) (lf 7674737328758622568468) (lf 2617319431)) (node (lf 1071961176664260774) (lf 9371765730346996776988) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8707854109071898083468) (lf 1135017068938100808) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8389501035) (lf 1107970730551590934) (lf 8389501035) (lf 8389501035))) (node (node (lf 783713206178758790) (lf 109964250382408) (lf 891803991590617126) (lf 783713206178758790)) (node (lf 9076653869361651925158) (lf 7527082316872943042590) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1098999269653364932) (lf 7822320307239519846454) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16980549845) (lf 1062958374113345606) (lf 16980549845) (lf 16980549845))) (node (node (lf 3825377289) (lf 116561118134339) (lf 8707908152260916215888) (lf 3825377289)) (node (lf 17114325175) (lf 954862088324022324) (lf 17114325175) (lf 17114325175)) (node (lf 6510321749) (lf 9298167931624653324364) (lf 6510321749) (lf 6510321749)) (node (lf 17114833089) (lf 7231799291609604079624) (lf 17114833089) (lf 17114833089))) (node (node (lf 125905692565637) (lf 1144037463741677664) (lf 125905692565637) (lf 125905692565637)) (node (lf 44535120437257) (lf 963870387358842934) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990891) (lf 828747552983023628) (lf 1990891) (lf 1990891)) (node (lf 3227975) (lf 8560226075896518934540) (lf 3227975) (lf 3227975)))) (node (node (node (lf 13355901063) (lf 711654507528044572) (lf 9076536757075279380502) (lf 13355901063)) (node (lf 31339638464533) (lf 9371864809538799108124) (lf 31339638464533) (lf 31339638464533)) (node (lf 5436465225) (lf 1135024765519495254) (lf 5436465225) (lf 5436465225)) (node (lf 8523735147) (lf 1130538757407031332) (lf 8523735147) (lf 8523735147))) (node (node (lf 14161207443) (lf 123156846370912) (lf 8560226100085774745656) (lf 14161207443)) (node (lf 12416622761) (lf 1135012669817847838) (lf 12416622761) (lf 12416622761)) (node (lf 103367511432038939215151174) (lf 9371954895824997842998) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114783987) (lf 1130537660848177232) (lf 17114783987) (lf 17114783987))) (node (node (lf 10478164980977407000588) (lf 109964249645128) (lf 9076861061328427384936) (lf 10478164980977407000588)) (node (lf 1728707) (lf 139650863005822) (lf 1728707) (lf 1728707)) (node (lf 14832803997) (lf 9371954913417183887446) (lf 14832803997) (lf 14832803997)) (node (lf 3482023) (lf 7674728314962298044424) (lf 3482023) (lf 3482023))) (node (node (lf 100617059360903) (lf 105564391833628) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 954875282731991116) (lf 128106595147913) (lf 128106595147913)) (node (lf 6778560549) (lf 738675560569667598) (lf 6778560549) (lf 6778560549)) (node (lf 3391829) (lf 675618015336906766) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597579) (lf 3473761) (lf 8707800029585975410702) (lf 1597579)) (node (lf 8560118005452542083208) (lf 810743600907714588) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 59928820162629) (lf 900818893198131252) (lf 59928820162629) (lf 59928820162629)) (node (lf 6912794663) (lf 1130493676355878932) (lf 6912794663) (lf 6912794663))) (node (node (lf 1946263563) (lf 1144000075715338268) (lf 9076843001849941131286) (lf 1946263563)) (node (lf 9002857885867424759956) (lf 963862689837924382) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5839167571) (lf 7896107282434980642868) (lf 5839167571) (lf 5839167571)) (node (lf 7315726417) (lf 1130531062167699512) (lf 7315726417) (lf 7315726417))) (node (node (lf 954862087519248530) (lf 918833285130903604) (lf 9002947964452679057476) (lf 954862087519248530)) (node (lf 2056371) (lf 9298122870339612098590) (lf 2056371) (lf 2056371)) (node (lf 5973401673) (lf 963886881375436884) (lf 5973401673) (lf 5973401673)) (node (lf 1908921) (lf 1130538762775740532) (lf 1908921) (lf 1908921))) (node (node (lf 15100797085) (lf 116553870327875) (lf 15100797085) (lf 15100797085)) (node (lf 1630279) (lf 1144031964371599446) (lf 1630279) (lf 1630279)) (node (lf 14967038111) (lf 1130504670667014152) (lf 14967038111) (lf 14967038111)) (node (lf 3522847) (lf 8707908112678497615880) (lf 3522847) (lf 3522847)))) (node (node (node (lf 10000343173) (lf 3482023) (lf 7674584206371291693076) (lf 10000343173)) (node (lf 846771849111306380) (lf 7896017197248293535772) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 130306155323589) (lf 1144014372588208182) (lf 130306155323589) (lf 130306155323589)) (node (lf 128108608430249) (lf 1130493676490096662) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1171471) (lf 954849988058832926) (lf 8707800041680603316260) (lf 1171471)) (node (lf 105015777091735) (lf 819750800296689694) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 9371909858729212428340) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329300565) (lf 1130533261996294212) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 118209782145159) (lf 1008906378532118582) (lf 1044943972181147718) (lf 118209782145159)) (node (lf 16980091053) (lf 139649520828542) (lf 16980091053) (lf 16980091053)) (node (lf 1810587) (lf 8265105225299742343240) (lf 1810587) (lf 1810587)) (node (lf 9335178535360133824700) (lf 9076437670186895654920) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1351717) (lf 1144030862041055299) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 918833291573428276) (lf 44535120453701) (lf 44535120453701)) (node (lf 1843409) (lf 1130534357481406472) (lf 1843409) (lf 1843409)) (node (lf 3424567) (lf 8707529812508821061644) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4764852231) (lf 3473789) (lf 8707800032884510294036) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 954868684588482588) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 43435743043599) (lf 1008918478394753100) (lf 43435743043599) (lf 43435743043599)) (node (lf 130307900154029) (lf 882795697320525860) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 122889) (lf 117660831776854) (lf 9076734924254977064998) (lf 122889)) (node (lf 9076653868811560468630) (lf 9371756724247253647390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9003002017000365523092) (lf 918834384776822838) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443416757) (lf 1130537660177088582) (lf 16443416757) (lf 16443416757))) (node (node (lf 1261038683465875464) (lf 117660831973462) (lf 8781713142954398154832) (lf 1261038683465875464)) (node (lf 1581247) (lf 105565331456054) (lf 1581247) (lf 1581247)) (node (lf 6241820749) (lf 1135023662652096590) (lf 6241820749) (lf 6241820749)) (node (lf 2072801) (lf 8559964864919107715080) (lf 2072801) (lf 2072801))) (node (node (lf 8412526040113556504708) (lf 774706007795548188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57730333810761) (lf 109964049088584) (lf 57730333810761) (lf 57730333810761)) (node (lf 1990819) (lf 936833944040112140) (lf 1990819) (lf 1990819)) (node (lf 3408201) (lf 9076734909961325903884) (lf 3408201) (lf 3408201)))) (node (node (node (lf 110512261111943) (lf 810733699330375708) (lf 828744800714293270) (lf 110512261111943)) (node (lf 93089501971846011145191444) (lf 1144000075715428380) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5436448841) (lf 1144052855495180412) (lf 5436448841) (lf 5436448841)) (node (lf 8523735119) (lf 891803996086911014) (lf 8523735119) (lf 8523735119))) (node (node (lf 1946329107) (lf 107214598946870) (lf 1107986671322464312) (lf 1946329107)) (node (lf 499739) (lf 8265042151815214858270) (lf 499739) (lf 499739)) (node (lf 118211661586583) (lf 954873085050912840) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 129749620555803) (lf 17114783959) (lf 17114783959))) (node (node (lf 14832345237) (lf 963880284506996808) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115943860034904130) (lf 963880282695057480) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 9298167940976408625308) (lf 137998641618964) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3457297) (lf 7674737322161552801800) (lf 3457297) (lf 3457297))) (node (node (lf 8486285992611741450374) (lf 963862689703706652) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 128107132035209) (lf 1144026467081896012) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 828747553117241358) (lf 16443613413) (lf 16443613413)) (node (lf 3408215) (lf 7231862345302922264590) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 1106053) (lf 3211609) (lf 9002749776382260445198) (lf 1106053)) (node (lf 128104447402149) (lf 810742501396086812) (lf 128104447402149) (lf 128104447402149)) (node (lf 1044949476249747592) (lf 1008922876307046484) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15369543845) (lf 1130512367651176462) (lf 15369543845) (lf 15369543845))) (node (node (lf 900812293645844612) (lf 107215269888028) (lf 8707745990788493377558) (lf 900812293645844612)) (node (lf 99517816152213) (lf 9298122869240100470812) (lf 99517816152213) (lf 99517816152213)) (node (lf 6510223433) (lf 8264961099116549947444) (lf 6510223433) (lf 6510223433)) (node (lf 1144045712696983726) (lf 1130531060959739942) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 29139004465157) (lf 13087653966) (lf 7674737355146901635140) (lf 29139004465157)) (node (lf 1564861) (lf 8265060166213724373022) (lf 1564861) (lf 1564861)) (node (lf 1108007568553951430) (lf 112163071574092) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 140204310192311) (lf 138005219033176) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 1302559) (lf 1144024264971190339) (lf 1302559) (lf 1302559)) (node (lf 112713432342661) (lf 1008918477992099916) (lf 112713432342661) (lf 112713432342661)) (node (lf 6510338079) (lf 1130480481410842632) (lf 6510338079) (lf 6510338079)) (node (lf 3375389) (lf 936823495189987336) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3195235) (lf 1062927584633487374) (lf 872488965)) (node (lf 11745468587) (lf 95667981238300) (lf 11745468587) (lf 11745468587)) (node (lf 100344237589254090412032012) (lf 1008905284255219764) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16577847527) (lf 1130512368053829652) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552835723) (lf 810734798842003486) (lf 7305739405685070168100) (lf 112711552835723)) (node (lf 31339772698647) (lf 819749700785061918) (lf 31339772698647) (lf 31339772698647)) (node (lf 16309215443) (lf 8265060178308352278580) (lf 16309215443) (lf 16309215443)) (node (lf 1990771) (lf 1130538758749208632) (lf 1990771) (lf 1990771))) (node (node (lf 3691241495) (lf 1008913530995081268) (lf 1107993268392230980) (lf 3691241495)) (node (lf 4094074909) (lf 11678351528) (lf 4094074909) (lf 4094074909)) (node (lf 12691792317210438565960) (lf 1135024766727454806) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2072827) (lf 6789032397843495747592) (lf 2072827) (lf 2072827))) (node (node (lf 123158188507292) (lf 123158389325902) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217821732469624815622) (lf 100067236479030) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 12986944728738600517712) (lf 936833943771676680) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326245) (lf 5460875833932270125068) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3211639) (lf 828743701202665492) (lf 13221601413)) (node (lf 1062952877763625100) (lf 7379517370382741323804) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 121509793800333) (lf 117660630499414) (lf 121509793800333) (lf 121509793800333)) (node (lf 7449976939) (lf 1130517865746268182) (lf 7449976939) (lf 7449976939))) (node (node (lf 96217938911371) (lf 1144001175226966046) (lf 1107975676206186532) (lf 96217938911371)) (node (lf 135801968418983) (lf 963865988372807710) (lf 135801968418983) (lf 135801968418983)) (node (lf 134704470319301) (lf 918839889314283574) (lf 134704470319301) (lf 134704470319301)) (node (lf 13724904574675183108148) (lf 936857584546742342) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 963870386419851398) (lf 109964048269379) (lf 9076843028238220197958) (lf 963870386419851398)) (node (lf 8523341855) (lf 116559910862932) (lf 8523341855) (lf 8523341855)) (node (lf 1728715) (lf 1135019264605536332) (lf 1728715) (lf 1728715)) (node (lf 14093884496544365527102) (lf 7674512142180183867400) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 95119098552453) (lf 1135024766928781398) (lf 95119098552453) (lf 95119098552453)) (node (lf 57729796874311) (lf 1135006073687605300) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990885) (lf 698136016963354636) (lf 1990885) (lf 1990885)) (node (lf 3547567) (lf 7674584201973245181964) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134560903) (lf 3408255) (lf 1062930883168370708) (lf 10134560903)) (node (lf 16308936883) (lf 900805692616146972) (lf 16308936883) (lf 16308936883)) (node (lf 100949364644900102929432590) (lf 123156980039758) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135037413930598604) (lf 1130517866685792292) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 663565) (lf 12886311075) (lf 882806687940509752) (lf 663565)) (node (lf 101717107974313) (lf 9297978755151535980574) (lf 101717107974313) (lf 101717107974313)) (node (lf 65426915254343) (lf 1135007169977630774) (lf 65426915254343) (lf 65426915254343)) (node (lf 2023543) (lf 138002668650576) (lf 2023543) (lf 2023543))) (node (node (lf 237595) (lf 138551351017539) (lf 1062977062656868440) (lf 237595)) (node (lf 565315) (lf 109964049055816) (lf 565315) (lf 565315)) (node (lf 8389369885) (lf 1135030259721961550) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 7305739390291907379208) (lf 3187075) (lf 3187075))) (node (node (lf 10847144912192639614982) (lf 7526983236581629083676) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135754527527676485877768) (lf 123158188621920) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 1062934733606715404) (lf 7047258181) (lf 7047258181)) (node (lf 3391821) (lf 6789068429939049660430) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597573) (lf 3473755) (lf 7674728318260832927758) (lf 1597573)) (node (lf 101716168319113) (lf 918828892453175324) (lf 101716168319113) (lf 101716168319113)) (node (lf 99740291179273090748661770) (lf 1135024765385277526) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7047274567) (lf 1044920335231418382) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033287691) (lf 107212853329948) (lf 936831191771381782) (lf 5033287691)) (node (lf 101716973625493) (lf 9372080982320913285148) (lf 101716973625493) (lf 101716973625493)) (node (lf 123159329734856) (lf 918839889180065844) (lf 123159329734856) (lf 123159329734856)) (node (lf 1144045712696983726) (lf 1130534359494672422) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 117110136283283) (lf 123158389964896) (lf 8781541999571487998020) (lf 117110136283283)) (node (lf 2056381) (lf 1008893184392675358) (lf 2056381) (lf 2056381)) (node (lf 1108007568553853078) (lf 1135019269169315916) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577896633) (lf 1130537662458789992) (lf 16577896633) (lf 16577896633))) (node (node (lf 86441664369572064459407374) (lf 954875284275494988) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 125908377247941) (lf 123156577386574) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523604047) (lf 698140414741495816) (lf 8523604047) (lf 8523604047)) (node (lf 3490077) (lf 9002947931467330224136) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3342691) (lf 6789077440436839301140) (lf 1409392645)) (node (lf 15772016811) (lf 1135002774078980124) (lf 15772016811) (lf 15772016811)) (node (lf 114912724082885) (lf 900819992709759030) (lf 114912724082885) (lf 114912724082885)) (node (lf 16577781927) (lf 137998642118676) (lf 16577781927) (lf 16577781927))) (node (node (lf 112711552966797) (lf 105563720015902) (lf 7305793448880598712356) (lf 112711552966797)) (node (lf 93694038668630720082395158) (lf 94568603828254) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1135006070466002996) (lf 1744981) (lf 1744981)) (node (lf 16443662515) (lf 1130517868833275972) (lf 16443662515) (lf 16443662515))) (node (node (lf 47832447049751) (lf 1144021519816441908) (lf 9076861041537218084932) (lf 47832447049751)) (node (lf 12953559213) (lf 109962706878536) (lf 12953559213) (lf 12953559213)) (node (lf 778323) (lf 1144052856703139964) (lf 778323) (lf 778323)) (node (lf 2072701) (lf 9076428662987640897544) (lf 2072701) (lf 2072701))) (node (node (lf 319523) (lf 139651063988302) (lf 319523) (lf 319523)) (node (lf 127008023044231) (lf 116559910895700) (lf 127008023044231) (lf 127008023044231)) (node (lf 1585320401457315920) (lf 74775045799944) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 7674485122781442850828) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1105927) (lf 3449251) (lf 7305793440084505690132) (lf 1105927)) (node (lf 105015105872015) (lf 7896026204447548293148) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 109962840358984) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943819) (lf 1130533258909286422) (lf 16040943819) (lf 16040943819))) (node (node (lf 95667109314694) (lf 13087654056) (lf 7674728331454972461094) (lf 95667109314694)) (node (lf 135802505322647) (lf 6715425577628246376478) (lf 135802505322647) (lf 135802505322647)) (node (lf 121510330671253) (lf 1008911881861857334) (lf 121510330671253) (lf 121510330671253)) (node (lf 16443662517) (lf 138001997561926) (lf 16443662517) (lf 16443662517))) (node (node (lf 3825393673) (lf 12885540931) (lf 1071971067906162768) (lf 3825393673)) (node (lf 17114341567) (lf 819754099502661684) (lf 17114341567) (lf 17114341567)) (node (lf 1663131) (lf 9298113888429124780108) (lf 1663131) (lf 1663131)) (node (lf 9408965512754617893054) (lf 9002677715489687502856) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125905424130181) (lf 1135030259721961539) (lf 125905424130181) (lf 125905424130181)) (node (lf 57729259986953) (lf 918834391085056054) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990887) (lf 698140415009931276) (lf 1990887) (lf 1990887)) (node (lf 3342661) (lf 7674728317161321299980) (lf 3342661) (lf 3342661)))) (node (node (node (lf 11208351879) (lf 13086867491) (lf 6125057705276382412822) (lf 11208351879)) (node (lf 8929043885775664726162) (lf 7896125283639350624284) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436465229) (lf 1135023666007867476) (lf 5436465229) (lf 5436465229)) (node (lf 9298226494919463764140) (lf 1130533259848810532) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 12013707411) (lf 112163273670732) (lf 8707755016679445807160) (lf 12013707411)) (node (lf 12416639145) (lf 954868684722700318) (lf 12416639145) (lf 12416639145)) (node (lf 47834326425623) (lf 9298122883533751631926) (lf 47834326425623) (lf 47834326425623)) (node (lf 13798732086116386390102) (lf 1130533262801600592) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 1269907) (lf 139651064529022) (lf 1071986461069115480) (lf 1269907)) (node (lf 1614019) (lf 117660630450262) (lf 1614019) (lf 1614019)) (node (lf 15101304989) (lf 9371954912317672259668) (lf 15101304989) (lf 15101304989)) (node (lf 3350935) (lf 8707691939896383438856) (lf 3350935) (lf 3350935))) (node (node (lf 100616656707719) (lf 95668787183644) (lf 100616656707719) (lf 100616656707719)) (node (lf 110514274869385) (lf 1008916279237279816) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 1130484879860072462) (lf 7315693605) (lf 7315693605)) (node (lf 3408207) (lf 6789077437138304417806) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597575) (lf 3375457) (lf 891790797451083790) (lf 1597575)) (node (lf 828755251310133384) (lf 1008900885000749084) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1053954476615417994) (lf 1144052855360962684) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449927719) (lf 1130534357884059662) (lf 7449927719) (lf 7449927719))) (node (node (lf 13624270987) (lf 1008913529384468508) (lf 9076734915458884042774) (lf 13624270987)) (node (lf 134702322458773) (lf 819747501761806366) (lf 134702322458773) (lf 134702322458773)) (node (lf 15034097864) (lf 1008911881727639604) (lf 15034097864) (lf 15034097864)) (node (lf 7449944145) (lf 1130512370469748792) (lf 7449944145) (lf 7449944145))) (node (node (lf 117110136283269) (lf 105565197197364) (lf 8560226106682844512324) (lf 117110136283269)) (node (lf 2056383) (lf 9298113863140357341214) (lf 2056383) (lf 2056383)) (node (lf 5973401685) (lf 123158187999310) (lf 5973401685) (lf 5973401685)) (node (lf 2007273) (lf 1099008061853302892) (lf 2007273) (lf 2007273))) (node (node (lf 14966579343) (lf 1008918479804039244) (lf 14966579343) (lf 14966579343)) (node (lf 8412634141899923931268) (lf 1135023665605214292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114603743) (lf 747682759421771784) (lf 17114603743) (lf 17114603743)) (node (lf 3440927) (lf 1071931485487562760) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630683653) (lf 3342697) (lf 9002686729286012026900) (lf 4630683653)) (node (lf 103915460010125) (lf 7527082315773431414812) (lf 103915460010125) (lf 103915460010125)) (node (lf 112713566560397) (lf 963870387493060662) (lf 112713566560397) (lf 112713566560397)) (node (lf 1621353597059760200) (lf 1130534358286712852) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 918828892453707914) (lf 918841536971112478) (lf 891802892078989348) (lf 918828892453707914)) (node (lf 93696104730988573316399126) (lf 1135001674701570078) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48933972254741) (lf 9371900851529957670964) (lf 48933972254741) (lf 48933972254741)) (node (lf 9224480056519836713138) (lf 1044942876092203076) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 100615985488007) (lf 900819985864613942) (lf 8781587036667273412678) (lf 100615985488007)) (node (lf 12685058205) (lf 117659288272982) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 1144024264971239496) (lf 1810643) (lf 1810643)) (node (lf 14020088513050138345532) (lf 7674485120582419595272) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 1368227) (lf 1008922877850550356) (lf 1368227) (lf 1368227)) (node (lf 8486466154191170060422) (lf 139649655079038) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1843423) (lf 1062934733338279944) (lf 1843423) (lf 1843423)) (node (lf 3391797) (lf 7231790286609372577804) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4764803079) (lf 3391869) (lf 891794095985967124) (lf 4764803079)) (node (lf 1071952929991475342) (lf 900825489059938332) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 61028331806791) (lf 1144024268192858184) (lf 61028331806791) (lf 61028331806791)) (node (lf 8389501005) (lf 1130538756467507222) (lf 8389501005) (lf 8389501005))) (node (node (lf 1006739465) (lf 112161460944931) (lf 936839987864404006) (lf 1006739465)) (node (lf 9076653869361651925142) (lf 7896017198347805163550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 990909030104334484) (lf 8265042165009354391606) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980549813) (lf 1130533262130511942) (lf 16980549813) (lf 16980549813))) (node (node (lf 5972860937) (lf 116561320345684) (lf 8781695128555888640080) (lf 5972860937)) (node (lf 12819226783) (lf 1008905283852566580) (lf 12819226783) (lf 12819226783)) (node (lf 6510321741) (lf 9371954907919625748556) (lf 6510321741) (lf 6510321741)) (node (lf 2089185) (lf 7305586267904576503816) (lf 2089185) (lf 2089185))) (node (node (lf 125906229436549) (lf 1144052852273938499) (lf 125906229436549) (lf 125906229436549)) (node (lf 57730333745221) (lf 1008906383632629814) (lf 57730333745221) (lf 57730333745221)) (node (lf 1925315) (lf 1130504670935449612) (lf 1925315) (lf 1925315)) (node (lf 3260743) (lf 8707800028486463782924) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13356032135) (lf 107213927710748) (lf 7674593214670058078230) (lf 13356032135)) (node (lf 64325255864357) (lf 963856087936253980) (lf 64325255864357) (lf 64325255864357)) (node (lf 6510223439) (lf 1144031964774252630) (lf 6510223439) (lf 6510223439)) (node (lf 7449960527) (lf 1130504672680280102) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161436819) (lf 123156845822019) (lf 8707800052675719594040) (lf 14161436819)) (node (lf 12953526441) (lf 1144019869072605214) (lf 12953526441) (lf 12953526441)) (node (lf 103366625961301253300994070) (lf 9372080996614564446262) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16577880279) (lf 1130538760359821392) (lf 16577880279) (lf 16577880279))) (node (node (lf 10478164998020038606868) (lf 954873077803057219) (lf 9076897092324469669996) (lf 10478164998020038606868)) (node (lf 1613893) (lf 918844286421270600) (lf 1613893) (lf 1613893)) (node (lf 16980353229) (lf 9372081014206750490710) (lf 16980353229) (lf 16980353229)) (node (lf 3514795) (lf 882780299661443080) (lf 3514795) (lf 3514795))) (node (node (lf 127005875364007) (lf 900812294920405020) (lf 127005875364007) (lf 127005875364007)) (node (lf 128107132035269) (lf 963882481986748492) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 1130493675953225742) (lf 15906709733) (lf 15906709733)) (node (lf 3424597) (lf 9076473702282449567758) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1335443) (lf 3490145) (lf 8781587005880947834894) (lf 1335443)) (node (lf 1044936279962468488) (lf 819750800162471964) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535388872717) (lf 918833291707646004) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040927463) (lf 1130494775867523092) (lf 16040927463) (lf 16040927463))) (node (node (lf 1946263557) (lf 1144021518205829148) (lf 9076861016248450646038) (lf 1946263557)) (node (lf 9002839869819446395028) (lf 1008898686111711262) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 102158438002440724053245970) (lf 8265042163909842763828) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 893033) (lf 1062950677531951160) (lf 893033) (lf 893033))) (node (node (lf 954862087049461892) (lf 98961281540148) (lf 9076734940747651481668) (lf 954862087049461892)) (node (lf 1400987) (lf 9371909846634584522782) (lf 1400987) (lf 1400987)) (node (lf 53332287332425) (lf 1008922877649223764) (lf 53332287332425) (lf 53332287332425)) (node (lf 135256306679992) (lf 5239505895649074839560) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 15101075615) (lf 116561319460942) (lf 15101075615) (lf 15101075615)) (node (lf 47834058006599) (lf 1135030262674980960) (lf 47834058006599) (lf 47834058006599)) (node (lf 17114587295) (lf 882790748243132424) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 8781695088973470040072) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074084997) (lf 3195253) (lf 738671708655091732) (lf 11074084997)) (node (lf 1062952877763674276) (lf 8264952078723155656732) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 114912724033677) (lf 109964049104968) (lf 114912724033677) (lf 114912724033677)) (node (lf 15638241481) (lf 1130494776001740822) (lf 15638241481) (lf 15638241481))) (node (node (lf 2080497675) (lf 963857187447791646) (lf 8781587017975575740452) (lf 2080497675)) (node (lf 101717107859607) (lf 105564794503198) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 9298167918430513791028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727329300533) (lf 1071964473856475204) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 819742003734659206) (lf 1135007169977540662) (lf 1062958370959065158) (lf 819742003734659206)) (node (lf 16980091037) (lf 98967724818484) (lf 16980091037) (lf 16980091037)) (node (lf 1827027) (lf 9298167929425630068808) (lf 1827027) (lf 1827027)) (node (lf 2089087) (lf 5534689829625983565832) (lf 2089087) (lf 2089087))) (node (node (lf 1315106070263537698) (lf 1144030866671910996) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 48933166964805) (lf 98967589863476) (lf 48933166964805) (lf 48933166964805)) (node (lf 942181) (lf 1098963530357309448) (lf 942181) (lf 942181)) (node (lf 3277113) (lf 6789077436038792790028) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617434119) (lf 3506557) (lf 8781587009179482718228) (lf 2617434119)) (node (lf 1466419) (lf 963875883843239964) (lf 1466419) (lf 1466419)) (node (lf 61028197523471) (lf 1135019267961356364) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 1130511269615927332) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5435940873) (lf 123156577386563) (lf 8707908129171172032550) (lf 5435940873)) (node (lf 1515577) (lf 864791194616905758) (lf 1515577) (lf 1515577)) (node (lf 1098999269653250196) (lf 8265060179407863906358) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 139104664461525) (lf 1130538759688732742) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1261056275651919880) (lf 123158188548192) (lf 9003074071839315427408) (lf 1261056275651919880)) (node (lf 12953559225) (lf 900819992307105846) (lf 12953559225) (lf 12953559225)) (node (lf 8389369941) (lf 1144030862041055310) (lf 8389369941) (lf 8389369941)) (node (lf 2072769) (lf 8707538817509052563464) (lf 2072769) (lf 2072769))) (node (node (lf 1368103) (lf 783713207050289180) (lf 1368103) (lf 1368103)) (node (lf 48933703852041) (lf 112163072344140) (lf 48933703852041) (lf 48933703852041)) (node (lf 8929278100447367282850) (lf 85221547114508) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457353) (lf 1062926485121859596) (lf 3457353) (lf 3457353)))) (node (node (node (lf 110512261111941) (lf 819740898585133084) (lf 8707691947592964833302) (lf 110512261111941)) (node (lf 93091568025198314593337364) (lf 8265096193911231774748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 6510223437) (lf 864791196093300788) (lf 6510223437) (lf 6510223437)) (node (lf 69826438324303) (lf 1130512369261789222) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 29139004465171) (lf 12886327459) (lf 8707908139066776682552) (lf 29139004465171)) (node (lf 516147) (lf 9298059819944828796958) (lf 516147) (lf 516147)) (node (lf 135804116164759) (lf 963880284305670216) (lf 135804116164759) (lf 135804116164759)) (node (lf 17114783927) (lf 129752774836312) (lf 17114783927) (lf 17114783927))) (node (node (lf 12684861581) (lf 1008916274136809539) (lf 12684861581) (lf 12684861581)) (node (lf 97926681079912863791333380) (lf 1008916278968844360) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826911) (lf 137998775836694) (lf 1826911) (lf 1826911)) (node (lf 3522833) (lf 891787498916200456) (lf 3522833) (lf 3522833))) (node (node (lf 8486322021408760414342) (lf 1008898685977493532) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1044949476249747652) (lf 123156845822030) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15906676933) (lf 1130504671069667342) (lf 15906676933) (lf 15906676933)) (node (lf 3424599) (lf 7305649321597894688782) (lf 3424599) (lf 3424599)))))))
set_option maxRecDepth 524288 in
private def p37164 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1894929530f90b220642d4530d8fb24bdc0f2530b82a241ca984c17b008649b2983c3690c32139c1d353058e26430a981d2e521454c060ab903ca5ff04b41d352fda3ba1f4a97dc075029e41ca97cc293023d4bde40a87aea5eb178c31b52f38c6e4a0441852f186ce17c425a8380a513056c85c450f86e20fbc944450d8a1a14fc287520180ee4802977c4a10a151aae35586030bbd4bb625b8380a2fb0dbc8be52eb808605ec95552e98c3213cc1d342db80ce021a16cc2d906220b6a973c03b257549c60d69270a5cb06bc0f2477b90921dea971c00b000e04fa970c00702814b7e308805f03cd0ec61b883b0a5bb01c41da42a38396045c14fc2a306120a7a8edc07723b54b6e2ce850a828f1704377882710a6211a0a1c1470026050a338c0ed023119b633885c50cd94b66246856b08a94b5e3078636a5ab181c0ee42c385a20b0c10c52d389921542968c091016108061a9835704014b3e1a882d2a59b03b40a052cba1ea43e434890f6a59311ec24584831a894b1e8a7914b0d224532962c28b02314b0e2ff91c0838306b401881c0a58303b408f52bf822a0a7295ec09101954aee04880b4a57306dc95bc62f04014ad61a591f6a567033c114809104894ac615892af90d21ef642787bca55b08fc123822901654aae04880b2a55305c40b580b2a54f128c35b52a58fa6214c41f52a381220332950c1b90452008a94fc2a903cd4a7600a85dea53718741d2c36907494a661b48063074d4a5e3d188419072210294ac26306494a4e025811aa52306dc31585dea51f1a34418524580264912946c22704a54a2e75282751c7112fe25f885b0fef213c3fb528980820e6242bc5df0e561ac42a8477190ae1dc4943c8190b554a162ac8730a5070d9c1bf4fb7806200e47db528190a21f4293fc2a916bd49f60d681c08e671c8c399527b80ce020a93cc2530d1149de39183290e651ab639586aca4eb0d9c2f383d306fd49ce11383248d5b1ab42a8527184ea17a401a81c2a4df179c1eb8636a4db03b408d40bb86ae1a2a05bc0b7001202ea935c57107061132368c1690686049c0c5442d8dbe1b442ef4429885214b421652698aaa147c2d352678e4e15cc36a873c82431dcc3cb411d823a002c090408b836a00fc3028291041e076a044c08b000e0222932c04b0729498e3278416a4b701d492d52618b5a1d1c92fc863102d497640d8785909e1e1292dc3710a0a18b41dc525986b21d3a92bc5f9072549562fd82070c89494e0db82bf041607fa928c5e90381493e34486490489493626384cd0aa1492e37985bf0c6d49260c892478282491600c80cca43706a42b781a28007000c000921aa48709ac19252418ae2114291fc6dd0e3d48f61b883f10c460eda91dc26305a948d60c89235019548e6025811ea46f012c269811ea46b00640a0523390a220c290bc16b242d48c607681448e9f1ca43a747bf90721efa917c36f036a01340114e1789421542421d22d0c6d1dae3b588429c2b385c70a8550a45b1e84419522b8c0e01341cb5229902a1f32913c191027e006406547a190a61e82912c19101a1488e1f892218c46484a90fc0ef0649461e0768049052e047a3d3c191230d1dbe3b787a6a43b05c404c521b8bce18dc8e28380a433025c06652178aa20c3c0c243b386e20eca90ad1d50809484e1b883b4a42318a43188254a4030dc4900520f8512181435786e4a41b071c01151f38ace156c6094793a3e61e4a905c67304b1482623192078eea1e623bcc7790f251cc63918730a30f033400c813e8fe3461c3f852058c921a128e3c60d238d480e39482010c5618bc3a752018c620ed28ffc62f03fd47f60db8200a3f703cc09f51f981da04fa8fbc22704b147d60b981aa8fdb1fb48f9c865102d47c6089810d004547be2b884d6a3ab0dc41dc45318a6214b418182fb23a947b68e985aca3d70dc48f4c6310771479e0db8631040147962b5848d0899478e3ab87590ea234aa8f0c8650fd9477e2b5844ca3bb214c3e551db8c6207fa8ecc8170ff721943fd51d78f1220623bac7750fe11de63bc88170b5947562d6873723a7460440c48039042200a3b9c7730ffd47463e688150f49473e2bb8452a39b0cbc8d251cb8c861022403c7cb10a6201a8e4c2272339471e00180010bce0dfc31b91c58f96214c41951c382da05c406651c18c9219a28dfc7b9109e216a8dec6270d0946ee1138254a373089c33181c9047d46de2e785d50d0946d62e185c50d0946ce37391a8a3631ddc42f51af8136194c8d251ad868e2b828d5c1170722137a41dc775107546a6392858f0cfa1d028d3c1b903760c928d2c2270485468e3d488510f9146862098550a33f1c9c19e86650e79462639191888f1321643c4519d838a466e19a823c8f6f21643db519986e60dd42a84433886615428cbc49d09f1465607d86b909b1464e03a83b4a323098c8c7c227066a0c928c6c1670ace05da8c5c0fb02c146262b38734a2fb180c1cc468d90a21ea2345c68b0b9a1a32412cae901a7030c8be40d181a2004406947678ece20942e05187907a21aa8c2c0ed0045460e25084d8a303216442b517d8e4a45f28bfc8650f2545f62c881690cfa0d1c3a3818d22f721b43cdc8210f35218e43288628f1f0cd411f47778eee1e3a8bcc4770b0616b22d8c411089516be2d885290b5d) (ReplayFast.packedGroup 6 0xbc26f87d120e6019c85a860f21720f2c34c90bf007a03b49c78851106218dc97a926f26ea178485e90b121821cec324836f09a619a408f884d27151f4626f90b521720f2c01781530fa24cec85485e521861c3c86052ff8bfe4cd23e8c1af0c1e0da496b883110a21ea43e892ff03cd4e360338080a3230d448c8402f89be42d402990a300d200bc1dd83c126c34d84858402f80a6428c034802f207a00f49c6820901014e3681e90a92172054c9c69072a7170cd4950823ca68b03b49c552e984e2047a017c053214601a426f939704124ba43e988530f9642e49a58fc7005e4bb4858804101014ba602993952186082403484df216a183c1b483a725d2138483982bf26894e5e854815921714e56034820926094e4e3e287b0a7230d5c0d4538f835e0da43d487d103ce4c7c1d3538da17242d4076938d0fb2205441a84df0796183c93792d726ea4bd434c90b10bc2430485e90bf06de134c32492390d9e4a429c6c05300d2137c1e5860f06d20e9c98384e121864e2e1688144a71300f493d53878826114215cc2b906494e16029804127070194041538181024df600480cea68f1ea40f2534580a64c9e0a2800b010149662cd9258a61b00dc93791c525d91ffe29987ff09f14c2e94f928fa51e18da8ffc1b705a247fa924c06724910b060db82c10c5e07ea982c1b7264d4c0e40c87f590b21fd2976c3670bce4bb2969c3692701133e26792d2a6030d9c1c052b7835e079a944c1af0c224d1a426c0471099492e0d7930d26bd47a631393229ec301cc0db82d1256d21361b784df0c1e4b5c97a85e1268a42f2029cf6109be42e41f191e909c24c0485a9289260a014c98590a302a241cc03a85052186055c81e884d054a4c0a426c611035e079c3d887c5106e2134925530ba3b64c2a982d2891ec242e48f484e1260242d426f8635043601dc0a89073057e055c81e9303a3f2064406e9000a603137c1f183690c1e015c1d387d9102a056c0a88157106a42a4839903d01da4dd4860829301c63f1c021923782f604628f4c4df1ec242e41f19301251247a4029815120e6476c851861126061ec43e2883702ae40f4076926f0c6e42c42f290c1052648da8edc1b723b54c0e26f861106e24df498183b8a3d34c041b884df0c6a086c03b91e8a603137c7b090b90c6a42d420392892602086c26f83e316fa139c9825301a60205448398073057e48c29c0c4e9074d4c0e3189302a6ff137c3148699217d4df626f807726f6428a029c05500a606dc85147ff8ffe213c406405380aa014c851907323b70afc8ed537b8c224b929bcc0950aa14dde03891d4a61f4c3c3fa53758bca4b5a993c62f264d4cb626f869f0d3242f485f92fb8c921d2c34251938c96154285dc07723d51f5e8e292d689bf1f5c26f83bb2176188c1b8919325f642ec38d90c10e2a430c354932d0c3642e40d7805f09d60ab4379884b10721eb40f344fb8a0213ea417c7b10b821f144175193a32641ca9b8c37100ea14141db532da1761f5c311837109be0eec99690a2a6db15c426c52fb8fae42ec31184df07760dc497d806b07694bee8548f610fae4bec9b6535180aa186c9a8536d8fae137c1dd922121754cb603b83b4a4c3161493047d789be0eec85d90b506d24cb402793711ec2019c034806520e6428c800861d26da42a438a871b042a42e486190c1077e13a415686a921621bcc2fc884b10721f5c1d4845f217e4dce30f8644a6db4dc47b0936d21714dc685a84df079a42e29b6d32d00ce054c839532da16a137c1dd90bb26da42d426f90b9077e42c485d83bb079a3d8485493712146018c30e93732186139c154929f0f621f1442686f30d524cb29b9c71121754dc6020820d010d4dbe2f884bd0d8d4db685c83cd077e3d8485882150082021a9b5c3bb01054da601e8086a6cf06440a0536580124cfa9b1d31d20794d8602080828f8321943e08304a6ab19042ef44dfa176137c38e90a92512019c9aa9072a51342a49448f60a6bf185422f83a4a6bb1754344535b854e4c4298ec03d0105137e98e8f612176137c9acc3710c460fd41da5357836e476a9a8d29f0d52209e37988270f614c6638282d889bf4c747b090bb0e3a42a498c864326a1136e26d853709bd4c6685a90a926ae428c85490b926324d0e0319342a6af42e41068087007a056481e535582a642e29a9c7050a194d3e0a6934e87330dbc1cc5351a17205649a7d03d0fab00f4040477b8ef61f529a6c5470a82141a9a5c03b01014d2601d8082a68f0a9c0f3534588920e6a99ac36f008e4cd2146c28d050a0c929a1d30725ee4a7e0d7929e86ff0dfc21190bca68305ec0d1533f8322033299ec5d10ba6008a99dc369055a4ba498892f7a5ee1f6299cc19125454cde1b885f7008e0fb499ac449072d111e22384370aa113ee27d8550a66705ec02180b2832f065c06646f58dea177a166c057260d0b1e16382cd06494c7698e90baa6630fb432248278f8a21323e6c853104e17020ffc1b703fd1dae3b587cca65f2144422532d8e2e430298ed0b902b64c72995c091019d4ca60d78055253f186c94f5327858207fa992c367005a0e02991c6490d114c8630f8688a63f13841528144a63b1c74854531b8a06154298cc71121854c5e1178324a62b00b49785313835e186c15681e6a62306bc30e81e6a4a7)) (q (ReplayFast.packedGroup 6 0x4c021bfc21520e2116483790a72142054c1bf50a780ba467a838c215246a41c495390a6a00f02248f38fc51fda3fe48d59005005e492c7ff861100be08640738fab0076020c009900309d205341d38fe5250205ec08c88310526208480352f78296054c81f52df82963fea96ec20d01114b5602092c58bf20e5a8d5c02f23ce46ac8019235078a3ffa953c153216d4a6e020806b010541be02e919f20dd499613280f8a4c731940978c32a4af08340348084a14b00cc30790a524ab4bf41d3525389ae151c2264d3389d234ca928c4d322f9492e03583b2a46b01ac42752278b3e0662731c413243939867308e630aa141d615382a920e93f16044806724f6480c427803b005e3f1491384592457039c7d5522781c23ffa7e2d203041a49ec033800b028a0a94913884f007600bc7e28e6701c23fe27e2cfc51ffd489e0339203109e49ec0208865005d480e01791e723ff1a8c80251e781c200ba7e2c0db1f89471e02d937aa357400c1ee90049ccf399c97b903ca14b107c93a437f86fe42948cfc61d23131f6c73350c38bfe0e5a85ad0b5218318743edc7db27264b9285cc62b03f9219643290b7077a42ca432c3d1078a42ba42cc631076d213e31183b69097010c99a48498c224c2a30ac615249520f60369226907301b491a47a780da1e9a416c3d7238d20ae0db9202848f0dbc123482980e64d12410c3cb26e9207e15493508d570dbc355481580c64cea409c06326b5204607792c4835b06b4928480f8ae246aa0bbc16702ed06360b4818c8e731c8c39c41bf835a06fa0e1c1ad038505e60b3817882eb059c0ba437d86ce0df20c7c169031d062e0b4818a831305a40c441e1835e07821d3c369074d078e0d781e28e871c943a147498e4a1d223a2c7250e891d0639287408e6b1c8c39a43a386d20e8a1d4c36907511cde39187368e8f1c943a347c787ae4d1a3cec7c70f391e463e387908eff1f1c3bf47c390421f0a3f5c821103d1f1641087ea8edb1f143b64769902a1da23ecc8150fb11fa641e87e88fbf20f43ef477d907a1df23dcc84f0f711ece42c87b2860b216418247e790b21f9a3f0c8650fc11eee43287ba893f20e424f480d9072212a207c849081d089642482248b8320b42e0480b90561702404c8290b8114ce40985328fe7203429947e3901e14ca3f0c8090a651f0e40885328f67202c299449f8fe6127a207c7e1081d1da63f1840e860b1f0c18242258f660892002c76900091db63b68004a16b18740318459074942c631483b0a15301749af50a380ce4d2a81ec06326210b361e682cca0030dc496e4201836e08027e3c1b525a93ede39592a68bdf17bc0e04e6780c64a6a732c0351f6d214e1b9926290a30dbc932484586de495a41fc62524a903e60b780f88d6f1cac35b41fd836e07f20fdc1b703f5105e1b98416830b05ac0c241dd836a07720edc1b503b507660da81d883f306dc0fc439586de0e521cdc36f073519463968650876f0dc41db426f837609ba256c375095906660b681988e7b1c9c39e4837865646221cbc36f072d0e4e1b783928f9701cc8ff47b18c5a4dc23d4c07324a5137e03b91e689a30dbc91543b98aee467a1bfc05d00c63fe2123c43f072d026618c831305a900be04c90b5005e014c123806706fe0174800936501010dfe04c90b5005e018c851805d2002014c123806706fe1e9c1dac13b070307a4068437f80a6026485a802f00ba4004924824683cb1284283409980a6091c03381e520e642a49c790b902b240f401e84df24b6430c306863106e20ee428184fd09c203b40db802307de42c42f383bb0c6e20cc418885310a21f2c41f884506fe1bcc37782a505c21cfc8f391f906ae0e043d3822d1cca096404c84150d090e061238e651cce4c2404a84af0aa21b1c26890c086ff091c0f2863106e2014c03383b90a0613f492d90c320e642a49c790b902b240f407681b7007a008c26f83ef2162179c1b383bb1cca399c35386a921820e042a88415012a177c7e385fd00660dfa1c0c17d09a249b20f2c4df00a60ed41f790b121720eec8518611035e4c34937903d106620c442988510f961ea43d890a9070200040f247b189be18440d7824724b6430c15481e2876b428c1b88053048e019c1da85d3217220dc85484df0c220dc4029824700ce1ec4800938521620f5c937930d106640f4429803d01da1f2c97c8022906f014c123806702b24d8a3d8c053048e137c30881af00ce016c0f287b10f8a20dc9379360a51f0f5c98651db8daa1d92839c20923b50e0612380ed00a600f426f85e706ce0e020f3c611035e4a3c0f34247a0e64e5a120c2410616091a839d0b900a64b7c1048069269e41ca996c3ef24254b7e839805309be428c0d7805f005e01ac85c932d25be1ec43e2883726fe137c01786112736014a996c05f055a4cb4861539b87de49bc858532d805e18b499652f980a600f426f85e706ce00640488fc700660e061c092f1095e4be486052ed87ae4bb29ccc62d24254dfe9bf9212a72f42e4839815321514e3e3188053271701ac9095347806e4bb299ac17b02320064058523380d642fe3149212a17b192433342cf859e21360c9813e8fa3183c9c7923325ad00be26f90b521720f2c3e8903d02b242a4017885110624dd438c90c0805f00bc26f90b5035e183c9a347d180a6) (q (ReplayFast.packedGroup 6 0x94a998c075076548d63be8798a2e317d40e0509f8bf600fc0ec502d87ea48d27f0c5f926613e9601c936523a24bc2018c0311f4a3f8484f815122e13f86816806d00623e9407193391fc146160369184a78b03c401153c38c3a4b929e0c0ef04dd4eee9dd81dca4eb01bc93a536780da4d9a9dfc071217d41be25e906ea17301bc85c53bd8c2249ba9ddc0af02394d762e7935ca74f181c9d3538f80924e3a22ac5f508a94ee610381daa76f0c94357c6af04dd4d66303804d26b14ed60fe919103fd4ece0248605052e076a816c0311f4a037481653b18ffa13d29d7c04707294eb62f481c0a757181c026839a90a7025442953a9879e4b5a9d3c04d07314e9601388330f4206b29d1c42f0aa10166021817b261219c4257827100b24c029d0c3eb048d4e7e8ee883324dd4e762fa927ca73717e41fb8246a4a3012c9284247808e091a3f1c7e90fc54d6e103935aa62317e498853978c2e4b929cac17b25a14e4e27091d4a71f08442fd9385851e076a9b2c27726c94dfe03a9220a6d717d494153658be6070a9b1c4110ca14d3e13182d6a63f064403692a2a63701c4910531187da0e5a97cc63103f94bde9be8082a5db0ef47fe522d8fee1fca8bbc069263945d630281daa2c300e41e081c3245a4b5a8a4c26306a20b5a897c5350a1544162e19212a1c300fc04350c9866a4692836c0390bea4ba413a80598f9e1dbc0e14031a2e201648a492ed219200c40128041007a44bc83683bf0fa312dc9a240318062019c9b59171006201648a492ed0fa245d4864806721c217d488250e18fa245d4864806721c245848bb912f01da00e483692e90f9e1dbc0e18275269e0202870c7d122ea432413890e0a5d312dc98050e180ce0204041820d07f64384897803903864bcc3cf517780ce45dc3d587d30102083487080630c3a40f498f83a6a2ef019c8ee9177220b4414897517780724c0425784b7023e41b28b0c067220b0fec04147d1a192183c1e585e922c21f448828637106647743d0927120da03b422a912f037e09c413b811f09a645da8b0c025008200f4897906d096e45823e8c5e900ce4e34041820921c2018c1e5860f00ce4ba43e8912f01da4be2976c059229200c48b892ed22ea00fc9c692f7040a438297bc03f0796019c03192f720da03b404187d125d2179c89752f7807e183c033928f225e020c974c3f925d14bb601f803104264e3292ac03f27190166018806722e201640128041007e00f489790c920da12dc7d59161244245d28b0c3d726893eae1dd93448fb713f498d40598062495493d403180623f8401d8059229201ac3ed917507ea020a3edc059229201ac0188fe100764bdc0414059a13e4bb4816805900623f8401d917109d24c443ed90e100d2495c0429175040a183c1e590c9074e17a47d547db89d2016401d861d26c645d43ed84e9074e4d1c1df9161225e17e412353638c3a0f2c9b253118776427c274902d00b24c448ba860f074e1f6441a936322c20fe4937912ea6c703848165311a05a0ff40709160a5db00c47f0803b00ca020484f9171262243249b183bb25da438410691750bd24bdc8a4806109d2183c7d583a6a5db0eec976805f26e313a430e93658fb60e9a9b1c0311fc201949a4534789d20f141d35311841e4c42018d09f22e203648168031268d4d8601f8082a68f01949a3535f807e09029a2c5f524fa474498052eda29249561fa83f325d245d2018d171213e0364816806500620eec073916107e64d141fe87d5229244bc8ba906d00c213a4019860f24aa4bb2018d171213e4d7c8708153220a083c10a90c922ea00c40d6879f25e64bdc8a4535f84124c429adc6250bf64d660ff81fd03b646440ec53518c0e076a9a7c21522094d1e041803d029a41b29a2c04107f2021299dc60703b14cd60359358a623054c882530d807e0202985c04107f6021297ec019023d4be6947906ca5ef0fcc974c6a322c1115601c9301038612bc974444f889e14e422a51898c3a018c22b9188a5e7187403192d38d1a4b9293ac2510c5647f285cc251217148ae1a982d6a3cf1c2425586b301f140ee307883310624774940927508e20e921bfd1e706fe01a4017903b010200ec915477b80c24b4a1d1c77b07454b7e03487d4a54f16ac944c7b3103147fe1358fb6a01308bc2ef500589d61bca801c6dd0db60e6a7ffc2bf02853fee269839a9ff31734333437fa3ce400c8f38ff9005e0dfc8ff8fff07761a8c802871d0e223fec9a19008a3ff0fd48ff52038dba13528d5c5a30351431e26a811ea18b107493a50b586aa0c92855c5a30349429e8db8708a14b0e0c08d50a180ce4b32820c62923a940fe02f928885270a4c26a503b86fe190c90150398ad2135a7fec05b21693fb630783a50bce4bca7f2c5e70c6d3f162b5844a9f574a0441892d690b3179c0f3437f805e3f148d5837f00d221648f38fed1ffe40ec0438041007600f47fe8fab1fca40fc81c9004a07f018485284f320124c1496f503b841a47fa81cd03b20724e5438d84db208240fc86390c509e612f469c504189d2053469c84b5208140e697b9039029a42aa81dd03b029a42ca838c10f01f1401e2f2863686ff46ac7e2900706fe022491a8fff1ff218747f6805f042a3fec40987af0fb20e9c274900286ff401c8d58fc5005e0dfc044506f8be2) (ReplayFast.packedGroup 6 0x2fb403c86351c9a0e742024e4da99e3bb4a6c94cf1dda2fb41fc8db71dfe393473ec1571c6539367268e6d009a533c7768bed07f236dc77f816f02d6056c08c828f1d3d39367268e330096533c7768bed07f236dc1fb8f0907d63b5477f8e7d1e2e4e944104e7d9c9a38cc0b7816b09a6046a726d4cf1dda2fb41fc8e7d1b6d2fb67448bed26e2393403380751b6e3b541e68efea6e3536c7448bed26e201ac76a8eff0796054c78482151d3d4dc69b88db6a9b74dc4a6d54d9a9c2379a7f0c6231fc14dc60a88efe9d133a24a6c8bec9d132fb4027806900d6019c7448ed51c9a4dc477f54db811236daa6ccdb71dfe0544726806d29b14c2e0ad8e9e97db4c2c78494e31d762fb41eb8efe97db536c6f391c31c262fb406b8db697db5394a718ebb0a7a536c18f830d0a9600f401f8eff09ae38cc12284b717d953968e18e1329b6379c06b80831b6d538ea718db7010601046db94e3a9b6520e6f391c329055386023843f2551536ea6d93491b6d537e18f830d02d605c405980b7008a08faa6ec3c307494c2ea678eed261636dca6dd1c329b30374709530b8a9e14f4a6c94db2616114c24954db80760212a6cc31f061a05ac0b882131bba08fc01d80b0a9af05bc0b881b700ee008aa6ac03b0165533ea6a94cf1bce11ac18f830d047e153c0b5853d02e202dc058804708955356a678de708d6153c0b7853d02e20114a6a94d701c2384aa6bc06501d236daa6ad22f08964aa2a67d4cf01ca36daa67c0db299e384aa69c1511c9953462c9818ca99f01948e154cd9de24e5c74054cb8ace0cac39b4e55825e1bb472a52f980ee4be2a64c5670e6d531e0b681a2a98b0ab461b54c18c524c8aa5ec4d1291f10f41214dd98c564c8a6e7c5f70c89371e37e85069b0b37646e380d901ba36126e3cdd91bba523c6c28dc700da373c0a88ddea91f37640b5816d01ce038ca478da69bb33774033806b00ca5304a5e8dd901b23812a60cdcf01b237c2a5ecddd00ca52f403385450a9601ac284816d062a0c7c0348253063613a4a6082d3158e049c61b54c182d605b4a5f54bd9bbe03647065171838e020a768c0390bea52f48b84ddd9bba05ac0b6948e9d6f3adc76883c107ae3b3275bcea91d6e0f2c7594ed1a9823b42a61c45f120d521e2ff804107f2521aa60c3bf1df152fe1b181a2a97b474494154bb8b92175c33554b987de4efa990c649264137766ee91c3297203846e354b981ce3772a3bc31f062a51da6eecddd01b2470c70454b784ee2ca2a5ac73b1b7d5206a408644a967470c70a54af836e52baa38d4711d660f54771547187b20f7c75641a782d605b40d34dd5a8e23752a58c23d0cd952be2fb831b0a9619242ef871b0e2a1adaa3bc25528ed52b60b5816d034952ae22f92231b4552a613c8c22a94f0ba414e54a5a94a0f341e18eb2a94b3aa41ec8ecc9ba300ac0138dd0a9430eec85f94a129470f8c1ed8eb2a943368c1e08d9ea93f1a64778549da38637d2a4dc6991b75526631392faa92f012c338549580ae0e9aa49c16f02d6012408d54918c924a42a47c5bd03490a4e0b7816b0a7a152c08d8293023152362ff9486a917173433554898c1a18daa43c43d072d4cf60b78171267952161548b4ea907035c7094e7d82ae3bfa06ace0501aa39f2a40c71d042d51fe0b8816d01ab094406a547d8b7a123aa3dc27b178151e602a9396a8ef05c40b680d4a4f30c7c18a9278a8eb470c12954738c3a018c972547182b6377aa37c7170e7951b60948188a6b318c403b9358a8d717fc2fe84d4a8d31674382813b0a15519e396864f0aa151962ad93dea8c7045ca30c6dd09b5517e0998139004551762c2872502ce156c3d9545b8942135aa2cc22d04b1515e1b78373089551562ab9420a8a716042c28d28a8a31024200862323a9513e0618479031a208e3c985ae8eff1dfc411544d81560612a25c5470a82142aa24c7930b55511e24b844ea88b07bc16c54438c96105aa20c49d0a2e130a429c8530aa1096e30281dc84af096c1898256a87f087ca1ed433042d50ee24e87e0a87307a416c543783d250d604c8254a86717ec0ee543190d21d120fdc62f03f5507e25480f890b7507c42d542f868e164c3a353ed81f64fb2a16c5630e6d50ae35993c0a41702f4905542983d20952a13c6050c021cf2a12c86327f1508e36091bea8431034215541f8fee130aa0ec12309f1506e0fa92cea83319242fe8666a7f3163c9fc541786521b0439a4803900613e2a0ac1c504ca0a62a09c591068e4fe2a08c2630539503e3ba8464a81b1504228540b8bfe0e62a04c1ef05a5501e2a38450a80b1f1421252af85624abc3a251bf865246fc39a54038c060e5aa00c06f04b14ffe4318746a7fb129407c53fb8f221fe29fcc67d0e8d4fde11e93f58c02076a9f9c32b0ace194c39b53f1838a0a6a9f7c4a10a1149de93b885b0f720a029f6c6b905394fae0378022a7d3217c3f585a6a7cf01d48fc50a78c4e429a9f2d17b03194f8e31683b0a7c3194c12153df820205da8dfd1bf04fd4f763a387f108c94f6e18c823ea7b30c4c11f53d789361eca9eac7c310d94f4e3768744a79f4f3c21353d1a36a4dca3c1c78302b94f3e3f4878c9007200c43653cd8c5a4e2a3e2c7c510bd1e0e3c48782a79708f41158666a793012c86153c782461b9c16b533983d2)))) (q (q (ReplayFast.packedGroup 6 0x1c543128e81119a383c6f348cd8c4a07f41058d9b1b0a4e6c6cf8d93036e36246d6816f02e236eca5588cd1b460efc483906d0046010c6c548cd9b364e6c6cf8dad061a14f418d854b06e2535c02187171b16135c14c8dbf096e52a238ac027005236cca4d86151bb22fb230ac37f004e00a406a8d891b5a2fb46cb805b0e2a368c9e187af0fb223346d983cb0c2a4c1c6dd91e91b852336013802917da36b41bf80d51b12365c02d87151b4636149cd8d9f077e18549908dba8e2b4e946dd86991b660fc41b8816f02e217dc3118715004606d4a40437f9b0a2fb40038de681ab36145f691c3000e379c0138029238601c46d18dad00da363c0378d970c3a013c6d390c1268d02e605c8ecd1d8e0f4475440b981723acc1e28eac81730efc1de8ee2805300a46ee816d254600a46ee8e3317da03546e583bb2552112420c8de7119a37b405c40299b960eec7198bed0a8a152c035806900ca019c2848d8500524aa406a84491bea0dfa6e5cd851c662fb42a2854b1bce035497f8dfd267a013c035806900ca019c284837f1bea3adc30f8dca9beb4aa420c8ded1be937f65f68e3325fe37f40414ded8bea37b26fece3325522fb40b8816b016219746f3804f00d601a403292791b9537e66d386a31b6537d67548ead1cf23ff47004df180c6467a6f6c0391bf9375603186149ba3367c2f38bed1bce01146c9884300a5372e6e88bed02d605c4058823b1b9537462a785450a7a152c7468ebf1de23b649768e149b9702e446680530f3e1a349cb94cd01c237e2466cead01c2380205cc02f01c237d2029c039273901460b78171119a233c01140279b0a009c1dd8bed25fe51c45f68ded1bcd00a66f38d84804f37b401393711b09009e013802901d23b1a014cd85005237c4704402980e23822013c05100a6009c01480b91ba2372c9c78dd481732fb46f68053005600b471180b91cb9388e5f68ded01ab05ac0b880d480a737b45f68d851bce014c6c28e231c1205b475dc06f25453a061038e4c9c470c7c18a816d04aa034470440539b0a2fb402885f70c92388c3338669088608ec0298bed0886187c32486891d020944704c0e91c113a065f684430832015c0748e81260a4f0c8d1936a80a701e407480529c472fb46c28ded02d605c405986650161383600b929c9bfb4a0c8e8927c9bdb001c028831f062a38343128e231e2e09640fe820b1bfa05540038ddd008637b26fec0dd1bf9388e0288e0d0c4a001c6ee800f17da17dc3248e232521383670680071bba00340078bed00a217dc75d800728ee03746fc4e0d800e01445f681df1e1251dc0038ddd008603746f681571c193c260038ddd001a003c2fb8ebb8c92187c2ef8e238fa64bec7844e0f801a003c2fb86490bbe3aec3e9c667015a19a2160c54b000e188c0078bed0a8a082c3d494af0582142c8f547158c46001c6ee804502de15142a5816d07e248f46e782170e2a0bbc09f850a80a32fb46c2805107764bfca5187d29c0b06d4022802280a301443e9cd8502da1f4c00380dd2546383a3e9cbed01d2379c77440b988924aa2028cd8500f22fb40b5817100a20dc43518e05004a00b4015802929ae4c143e980b928ea08ec0294e058d4601446c28e05261651fca00837129ae011c0218e2302ae3acaa3fcd8500a21a8c702930b17da51fca3a949ea8ff470c06e8e00a8eb17fc9d0530b97da4c1400392a89c0b1a8c0288d8517da381400380711bce3822702d30b00a23814a00cbed274b0c7c18a947529814dc66f38bec9c0b0374702530b80a20dc46c294d7008a4c2c03b8079063e05ac18a816d2386096497c84df04420bac0d1530b86e2535c022804300ee51fc9858dec9c130374704530b81ba37d43e88e0c9bdb03746f64e058d32153c2a2853d0a9652ca6f8c16d25451f4e72e8e230c02393411d81dd051e087a028cd8526e20144012802d0d464c2c5f6405180f22fb40b5817100a21a8c0598de701621f4c11d87cf274a014a3e9c4191dfe4c1206ac23b016101460228043000e01443d081ad01ba5272028c05102de05b43e980dd01aa183c1d384e1238605046f681491be103568e18e0480a305c40b6805700aa014406a53a58ede06b29b8cd8517da153c2a2853d0a96037407486991c2a3bc478b8de6a6174aa4982c44308923ab278bc00723853aee75d8f098636152c39d86b69dff179c9414ebb8c923aea383c7070a213bb61f5948c9dab0fac7444ebb8e961a1a74fd1ed0e6d3a2621e84d09c9b011472642c1863e0c541609401260939f603981409cdb1dac9b74e4d8c0208ec0ec4e33800e00ec6ee4de788864aa26dbd26315852fb65f694cf1dda379c6db83f31daa0ff47848e4d1d763a2473685f507761f5c5f68de71b6e3bfc7268ebb1d1239b42fa8039077605bc0b5930125d212bc7198e13807a046a6f3ceff29a6379c709806d2385379e06b8de71c9a3aec7448e6d0bea00e45f683bb00b239f2744ce89007e36dc003804529053a265f694cf1dda3a2478483fd1b6e3bfc74f938f26153a7e5f68e891e12533c7768eff07fa39f46db4e899c9a14f42a58e9f09aa524ca678eed17da3a246db8eff1c9a3aec1f98ed50c1e4a3c7194e9f9d1236dc77f808b1d3e3c5c0ac8e329e2f05bc0b5829702313a260da816f02e23a2476a837100463bfc03a94d29d13) (ReplayFast.packedGroup 6 0x4e3a93ac3590b3e46642ef94c10d060972415c82b24ea4e3aa85c1e905a937d618883191be954268bd818aa78f38549e3818aaa0f14dc2a38452aa0b06eca4f520ba85e482ca6855038136540639b91b11b1553fe8c087890ace362c39b809b0ca64322a06c535281953f68c08789066a159c7078d8b0e6e53ee18c809b27c153e6396822b064953de19a81d30db60a6aa49c0af292553d604d9240a9e705bc132918ea9d7159c19594eb02ed53c631f86db0e3d530606494c0a9df0444a2654ed843201a411054eba36220daa74c0a90045539e1c1945aa9cb1aa47365231866a08cc9184853830202bc42941fd80e607f2a71c57d0aa1538608581110045537629a8184a9b702843f4936aa9b30c6412a52bf866e4afaa6bc6530e65534e19a8319050e08f2415cf61105601bc4665275a4ea20ac0398198a99f0c64185831f2011533618c830b053553060638022a96b101c21e8404a96733b40948ae4a9571ae436e94aaa95f099c35b54ab8e6a157c6034e6d9cda3c22a54c29b053a01240ec54a791ea23e42ef54a38d721b7439a88370abe29faa50c335022a15d40c2823b053d496637e9258a93f0994011549d866a463c8d382670bbd526e2b8838326161352a49c5790309523672682a0a9071ae415054818f0a058aa3fc1eb0192095aa3bc25528aa0962a3ac35b035151c60238408a013469c8048324a8db01c4202545580de07faa27c6b90e6550b61338324a843498c150541798ce030c5645401a56650040388406a803019495953f1808e0e6a9f6c01902894fae35885dea7bf110c24a53db80ca23329e9c2f516e14f0e20483ff00d647529ddc06903f14ee619a816b030a0a148c753a5815e06aa9cec0c30b220632982c57126094e6e0e88240a71f167c1ad874ea6f704540c253718d06177a141c28304894dae2389420a68f08ac9b1534581f61ae494e533d906e03ec35c84daa6770cec0578242a6730cec05791a4a66f0d4c1925315825e16340c5530b8a8e112a982c1ab25f70cd408a80af03094bb632b942ca5d3045494e52d5839a0882954c3850c114a761c184daa4fb177c91e81f705a949e60e685dea4c70c641225261850e091291ec6f90e06177a918c17b053148ae131922aa44f071411051eb80864eea81dc3bd207547a6392926085ff0f0417f51d187fa495a8e1c583289d45862fa916090b30f5c42c4fed87823fb2711c6dd1c4536ee2c08dbaa35b015ca6e51a388da51528cfc58d28d9430619393dea13f0cd49f8506f80724d127fec03725d13fee02d92e4893f0db424f422583620892207c36b081d1da61b587689c2b164c70a4dfd868a37f26c5c32b1b153f1e2af94169e2f0f6498a4f09806e41ba766c5fb27711f4630087d08c2b0a2c30a445b8c06116a763c37129ad3afe026933a9d6f084c84f4eb387f64b52754c04d1f8d3a36a09925f22f13a062ab8e7988fe16b272ec4d125fe08f2719c1130309388e1318115294d38561a387449c1f0cac2b38789230205dc9f688369c0b157c081832b02ed38060f492ce9bfb162c9e946fb8aca1bea6fcd09302a2453a6fac2651b2d379e2c0855b0b55377e6f18ddf0aa137662c68129031537462c387250b5a498440b867322fe4ad405e818c9b970d148d64dc38b5636fe92f87449b77144c8cb4db786a24ce26cdc3190612071411f4d9784aa096404893ea9b270cd49ed829a9b1f0cd417a81c527b64fc26c5c56702f136267fb8d3389ce3fd25bcc04b099e502a37dc0a102f11bd637d86f4961b0a6408592a0919b0d6c91347d1808a08ec0ee4445886a11142a842ff8c1e179c96b802d106620c48ee928126020ad628b949485670ad417f82b28e2b164490481888c2b03bc357453d80aa4dea22ad1dd0f42115222dc04b1ff50dfe0339230862b05bc0b88e0485831924149c6290d090356003921280b3168c3b2405187061022014c43d0ccd009e5f6831f062a009c0148d851b5a03546c4837f1b4e185402c8da30c464cdc6cf83d10582094c1498051189d0a4e22d93231b750146013802901aa0b0418a831f04a601646d183710c2a36145f6816f063605c40b687d100a206d47268211004601d41d68d8f05a636da028c027005201646d186151b0a2fb499b831501aa0c7c16082530fa214f40b6805100ea0eb46c78ac302523192028c315063e094c0288293042d14f66cf8dad0a7a152c38a47d1862a0c7c1298d85266e367c6d6853d0a96010c38acd8b09ae12dc63142c1804e00a46d6837f1b4e18546c28bed00b2368c99b8d9f07a20dc4a6b8e810086364c6c5906d0582366a02cc6150052009c1bf8da701aa36246d68d8517da05bc2a2854b02e205b41ce8459078a3ff46cb81b71d02364c02c8d9f06de011c01180731b1e14242748b0d171a07bc0f5926280b336b46d383c5073a15142a583770bea00e42008b790416366c8368d8b00b2363c2848d328c2b00a40138df906ff035401380291b5a36145f6831f062a0dfc30a825304b21c546d988cd1b460dc4a6b9475004a010c0228d9f2942362c3e88d92919b009c01487151b662fb46d68d850796183c6f380471ba11c565f680d5063e0c5430a82590c92094c1bf8027005236142218dad0bee3a049cd92230cce364c6cf8da300720efc9a284b5296918561bf80d5004e00a46c28bed0c2a)) (q (ReplayFast.packedGroup 6 0x502299bc263266d49e608a92bf053e099c93c5565822a460aab1c29b0c0252a2ab0c7970f0a0572aafc219044201a48fe555d839a0a6aaacc78710c65562aadc8672ab34fe45ff555780ca0202aaac59d0331554e37f82d6aa9f15c422555438f0a057aa9bc59d02760662a88c77710d91ce63c88738a9db152429d84d6a947028ca768022a8eb167c8cc53b9844e08fa918c56129450d3e9189475069e1c9c19a896312be550c11394ad035606a42bd835729e6463c9dc86d704ce02a439e94c10cc2196ca888258a7bb163c9ee54a3820605da9c8c06500d2094a918d475069e1c9c918954328ea4e42918d4ad035615eca51873b066a54dc918954d86320a2411f5537866a090414b8184a94715ec39383350e7a553418c953729460a7aa9bc335050e54daaa6c335064a08d414d5543a8ea3122a9bc23b030954ae0819440aa1b0e6c9d58047047954262e885d70d09537e19a81d129bd53a63ea803d0026046aa40c59d02720662a3ac75f069d4ed60508174961b0cac37d49cda9021e5a1a7c9cd161a0d3ca3a4d8f86564632586cb0d0ec9361625386f70d9e52ba586c35d139b2c346c789cd1b0a258c4af81a90e5205b49da918f03d653a40d549cd939a363c9e954ff8e264e3a6c2cd8f0ec927366c781a9161a089c12991bb1b1e257c4b1833502da032406389cd0e521a0ca7981d3298208fc11e80430bfa55324e6cd8f12c6257c58691bb044e094c68b847b019219cc4e68d2d236a53fc1a28ccf04c60b543138d84a9ff345c2c780bd12be258c19a93f927ba219c20694ff1a1a2984a49811102165302a81c3470b265424a17542587fa02226c7c3631b1e06dc5868227066a5094a8181c5233a07ac11f81a52a5602bc2e485d70ccd36166c2872b0e5a177aa81d4250eb22e8454f80d3171d528e0bd823ca84b2c346c7942503362734a818897036e1d64a9b53b582da089c394950d23224ed4a2a8073119950965868d8f033605b40db89cd0eb25094470950e9b1f0d8c6c794a3038a0864aa981a4a9472c346c787592a86528c5d0553b868e54eaaa1c26305aa553ca9454a3953e2d8c1a1953a9b1f528c1788d8ea9470d8ca5154ff865653faa51cb0d044e094c0c894a32a53098c16954a3939a066c3ac942596c62e841a28b8f13fe5094a514b0d961a31229edc06727b553a618c826529d1520e1959482961b0d8c586551b890610aaa80c09b2a85505e19585672a011ce64308738a59321544318dfc961b312419a952916920714aab8b0d04c607bc14c81a52a8205ec085919d121e4a82586c1c5161a0884aaa81c5161a088431291fd00de069418c919d015e05eca0b92c9092a402c7f481551e6d2c360e281b7066a01a4a8d91fd0ba20694a95919d06322c326c4cd891fe1555e4e68b492a06066c51652ad8cce4ab2a94cb49038a0864aa995290349540e0e283350656540c84f82990d7203ec41b91b12319540e2b3832b0632366c8ce86532a05554eaa995558e2e427aaa9c1c5063246740bd8717053d5546033813eaa532d246c7c1c5042e08640cd951b038a190c31d86410e2e020c84f8d8f299a004400b801504ce4674a9480b2aa9f098c19a94f70e061c1437c870b053a4b340d28e0d02d653e2a51c56706560cd43c38855231a362ca51873701f6026c14e86530632090aaa6c335053e0a740e8949eaa970c6411e551b838a0cd401e803b2a354bee2ba92faaa9312b42a8412f8b1a0d1c6fe812f2a111e0e19587832319551e14383248f771eec3c3554590be1ddc70255438eee362aaa0c33503a2044414c538180ca4e02a9fc2630dfe0b52a95c0a92a5554f60338144a9fb0caca7e42b38f7a0acaa6fc03b047927366958363139936168c894f302e2009c6c280230ca602b4a6f553b844e094c8dd80bd0ce645eca68532780ce4c9a4e6c9cd173d54c612c82530c56548e03481fe9beb187c34349cd9bea27444e68d2b18f20d2c113919d038a54c4a9d9522aa63071419a8227047e194c01382192376190431d86492a621caca4e553b844e467401d81c500d20694a95c33502f6028ca4f8298a9d3467405194e89beb34ac4e889cd02da0d34a958d2b069a066c0e289d1139a37d410b82210c4a190438b909f299a0a7c6c9826704ca467402195310bbe365c32e91fd002202ca6facd2b069a1d644e889cd1bea31e2a9cc3bb0c6d54ae131909f066a53dc367952aaa6f089c8ce81c51bea548e1108717213e0a7c1338265008654c46cb4df5844e467401d8df50c860834a9180829beb089c8ce81c5066a08fc0b6821903da48146cb8df529e653dca7c872b0bbd54d611082192a6701a495c5531838a190431d87170bbe19246c9552fa63a0a7aa96c03d053d45ee8bd942eaa5753e42ef923d03e20b52a04c13728111a0e1ac8682aa5319742ef5527a5c64e32a92c357231d548e0648252aa4302a411e551f8246465e28b9196aa3b1c1409d82d6aa37467418c8298a6f715d49bd55198b261b420fdc56308421cda0fcc1fb09be07e4039850caa1f098ca7b91910e56543aa41d18d106e03eca415517a52e1b1a415c59f06b620aaa8ac26501da0a62a89c20504a52c3e9fc8b0ea46305ac9188324aa234a44129550f84c646441a8872d24f9498e19a926305311a0e341868129395076373941caa1b0d6434182550c5e) (q (ReplayFast.packedGroup 6 0x527c192566381ba03847c356618b5a1e4c0c64d4f8ab2155c2aa8d4e81f30614011853701f1597e80680dd1ed55976292807b090e0f92b2ac58109e94fb600893ecab4f1b34ad3561182da59540cc54c986561e248c08d8b2992026cb0855878aca430213fc6b904fd52ceac394b2acb717dc8e056598c0a1b92b2bc60103b95956b258324aa43071ca9056538aea135ab25c2c92c9559467948fd302ae3ee2b27c03b2555575600495d4ac9b002400380cca7d746649f58550ac9703cc359c6b304dd59262b984d4ac8f17f437254938676524a719c575067602a47194749868a1d22afac1012be9481e90395ecac8b167497755c386a2570aab0d5610315590e024823cac833f1c6ad563f84d258c2b1ec6e52c771bdc253850690af18b442b5639807e49eab1bc105288158d61a1834719e958ce2e186012abd58c61778e0084ff03ec13f52fd80124bf2b17c155288158b60548184ac5746049765629a36a42f25fccc130cae2fe2b06c1c72c19589e19e8324ac4b025cb0a562385de0b52b10c4112c2b15c4229961508a1587e11e86492c3b1804333561b8032004c06756198dfa4bbab0bc80d0de158561c1849685630b8415856138ae2154421b84dcac23194c120560f864a06f412f95ad864e0404ad690c0ab630cacad8560d815a08f2b05c6b5095209bab04c33d0cca1b241dc55c186960cbcae0560784d60b52b02c1e906a254eab01c1e906a246eab00c4ab0d6d57fe1ab85d30bb21a14aac55fd8e5609b419255fb8ba6176434255f98032002c05955f7803202ca905d17f10c6482a8dfc6c10abe04148df55d185c209f2028c64300a11d262c58748a31b463441b80fb2ba157d60828a7eabe70ca497655f1ab6646c47e355ef836a06dc10c55ed881a11c423255e9abd231eaaf5c1c7015a0902af4c67d18cd579e0968106abcb09a416b55e388f61182af0c44509a9096e10c825b043d577e061919eabbb19f43a055db8aca4daaaecc6230bbd575e0228216abab001c067553786a654daae9c643043d50d61a881e905d6574c3cd886d1c2a50bc37386732869574e17583470b2653440c580bd024656aead58db6aba31ae48c155cf9f8e35baad5c3191c0155c6ab8878aa5630cacad5425b807e096a3b6c1e9013250e40c88db6820f0d1437692b11bf903fe07f81070ed957360fa8252ab970b1412954dba9b62172ae4c227234a08fcae3c0452b8b17ec0ed4fb78d9a3edaae1d17f10c64f1c18c920aab83089c8d788670f2a482aadfc5fb048156f63498736ab7755fc2a3926aab731b643669370ab6f159c86055b58c4a5152ad9c3270ac204240bb54238ace0424a1151af8656159c3c49181235d482e1a3920aab632c348d892eca62b0d0c98a51af9b1646bc39b55af868a4fe29a8c04d26a156b63c587b904f956ae3c49181231a09e441b55a98016004c04055a78db2177a39cc56706561ce46c546c9848608fc02291748d8b0dd41b784d48b7f01140218298869f1b242df86c4800b0d3c0028be6a6e31a049b855a58c561a12ad1c5e903855686003811aab3f406c7e980d71f0d567693694aaab370a74024829a800b1d7c0025599807a085aacbc01d001e02c2acac593068e062aac9c3390dc215cc39e54d1868e5342ac8c391022e47baac7c57108a6151c26e558d93aa19f44d3558ba95600fc14c55898756101aac2c22d014a398a9e9c09b2b090016ac493d3000956261b18004ab0f04b40938b1aab0b03ec0c25583894255fe1c191eeaaf704dca0d4005800a0d3c5f3556f8bfa19a20ebc11103ae0a7aaadc07304ad55660dc81b704a94f96a1783470b264f9275dc2591d760952a55c2992ace076298bc065254545ee8bd9518a3e718043344005800a1d640cd834f2afe2ad247bc6730e811d2637687488d9f098c36d86cf24f923d6396931691e70924967474389420ade2b8838309a908962e68668825704dc098802281fb55f40398252800b06acab7834f000a2ce4131832d1826285c707886711ea23e41a5826303d20b543738e01065a1d64382870b0e223054606829d0536087c2c5804901da019c8508741004653043399458813f0d0c9ce4005aab619ccab78759069e2ce46098c1517ae285c8f983450656560c06c957b013e0274ac38ab5295600143768c0d2ab20cac0bb8e0501f6301c2b89182800b0cac0b383450e4623d447988f711f20cb41a5874310ce21a43c491811c1e1ef40bb8e050e6e097c18c826501fa301c32a830505460894a60800504a604ac0ef82b6ab070d3cac18c12aab71d641a7958501b230546098bd7068a0d3c59c956f142e47cc1959587156a52acaad88f511f20cb41a587891c1e381418c8265180e096415194c0a9570cac36e94ab180e217c3bb9230ab0f53443ca879b230221b439b8695285d56163ac834f182630545eb9583942e362c1a29558a85b1caca1655818086011414f557f982a034c5ff557d84b2094c31581fe9c2f15c470b557b942e02845fc53dba7b6020aa77c579066e53baabcc7d526960612abbc4a90aa155d6155815eaae71e5cab8c78502c155be1a78bb2aadb1d640d4556b8d7203eca20551d86a654724c9c993132e008aab4c58b0dda37f428b849d025a200a95fc6dd257d559636e85752ac94f1e2c9834722fe218c9e355678532181414e540986a6) (ReplayFast.packedGroup 6 0x49ee3518e8307e649ea862c31d062e081410782d5000231443468321218a094c0f18c2f1bf60fcc0708e82a18b0dc418e8317040a083c16a8c511dda20cc8ee868d0e5a0c8439581b503c620f412a8629277e52e42ef83f31cf6180474190c51d15314641887c9041e08141098eed1d3a3a1c6288ed32d3a4d0c77d569d8426081410788311dda1f246288ed3007e06d4789972d0c4e4e4c75c971d2d395cb6743861d00c64b943d787d925320c8418b82551e1a375470880d10322392c2748efaad3b1f24396872b0bbe1c2cb4e8f0eae3f4924129569d9df6008419083170a760c7435c85f11e1212d497886c51c620df40198909023e10646f28253213e5a72b8ec213040a083c4188eed1d723a1c3e48c511da6187403192e50f5e1f6494c84e11e2600fc39583170a761ca418e85490b8618140e687091e1e0b4c7848e31218f03b486353938e5a1cac0da836f0c0e177a2f5c5eb096a10741be4c5184260814107872d064215341918543062e14ec2a481b506e25c7475c93931e26215c2f086010c0a072477d84d51e163c3c25a92f106fa00cc20c841d1bca3bac97383f304a631429c9c213040a083c1b88e9d0e5a1cac18b831d036a1b9c16a971f0bbe181478786a91d0e0aa430d806b03c61eb440693930de55c7e74382a906420c5c3148255185e0eac61b8efb09d60564725837f1c615c761b88e871d3a1cb4190854d0e560c8c2a183170a760c740da860707de215c2ef8f1305aa18a41548255185d3bb601f872d0e5606d4b8e83711fca181c2ef86290d3e1a643518f151dda3bca7f2c3710e5a1cac0da971f0bbe182c3148fe52e571a6476057298d323c52b8fc6010c0a5c7c30897258d3e3a2ab8fc69f200e3c62b8ed71f2e3a5ca4b92972b1d564ef4767572bae221cb439486850c4e3b149a18eb4ae533a5cb888e94ae4f183c3088e7eae4b39fcb888e7aae3b1cb439581b506de181c2ef86272e3a1a7c74594872e471a8c741571dae465c7434f86a32e4a4d0c76b94871d915c9601894871ded5c7675394890bc61a8cb8e57238d3e1a8cb8d57218d323b6ab8fc6991d1e1a7c78a971f1d82521c3518ef2ae3f4ef4781571d9d42521c74c571b9e02521c77350a9a5021a348e38e8f215239fab8cc5e70bca3b0ab8bc20f01115c56301946aae2711fc32b8e9eae23179c1e092d6ae1f12d42f886c6ae1b139c30c86f2a7830a1c9e0570b8c2218dab84c2791cd9572e18c95caae0f040cab892308d071ca434156618b0e1564b305705865e46bab7ec1031b1e475cb7e5573824e1b441709572ae070cd48c794f90d114da603393688a0314049f157018822114294cc61d25314a5e94b81c2adff43b487183d91ecd5bf62898de6adf701ac04356f98ad21352b7bc5470a721352b7ac59527dd36fe2c28dbeade715c426a55a180265682b78c17523ae16a2987c5550b024c3ca2056ef824e0d0cb3856ed8ade0612a35c5692305508619a81c528410a0e19a83190505474e2b385a723a620da8c9d46b0cce1cb48c955e784c2579ab5cc6d72d715bae31183b0ac0318e41ff46df8cbe1b7c39e485b9f8e1b0442d418f868e063aa9fc2eb0ed95196174953ea76b15949da52e98dba4ba2711c3371c450c7e193946484db09b4b00430d863e009c329830d048537461a38dd09b2f55646cb4e9f8ab23a7ab74c33729c2541415055fd82de57f2b73c7050a0d4ffe2c293ff0b55518e18b8550a78b1b74362946324064f1426d56e596ea2d740978a98adc75a7cb3c96e19eee0f4c7c956dfa4a20a62b6ec01902355b6e2ac855b11355b6628c851f13655a9e2fc96a6adaf1e2470256d58c060e6a943c587250d5b4e0398632ada301cc96656cf8f12362c04d833504860c6470756cd81ba03640708f289e3f03a40738f1ead97004400380b0ad9359cc2d656c78c62177ab62d3c710a95aee2928bf09e735aec79c80e31f614fc622493f0ad871f2c28356c184621942b31d6632d7e03a479c56bfacc6406ab50d69f1eee5a847c956bd8b860edab5dc0d901ba3caab5cc3390e7936fe6df85aca7ff4ffc40b56b786220c1c14d56b58032002c05a56b381e2046ab52c1b52d495ac62bd873cad5f560495556ad8632098ca3b54ab8016099408794aaa6f70cdc9bd5071894a41c2b55c07b02c55aa61ed9114a66f05b499b566f815a59bc22756a7808e0e62b4fd69f22420f0c89e56a5837208fab51d69f1eee5a861e08f7ead3f0f3c1ed9108937715642aa89baad3b560495d40f9866e5384a8280f8ad37194c013569981c63f2ab4bc4d107262144301829ead2b039c79556938bf20e62b48c52115055a3e8e98734ad1b0d241a584deacdf0134b37568b9e4e039c7b4554d866a55326e1c5851b855526132831d04ce5522b44c3372a0a0a7414d81b529c15a1e2bc844aacf706d4b3d47798b0e1de40c4507184ca41c2b42c5590ab62802a24c58728920622b41c5bf01651b8e371829aad0315642ad855714e5032e0048007019559fe2ac855b0aaa2a02b3ec78902f159ee0db8216acf344c48a583cf1f0d59de2ff8392a7e317fc9f8567580d64382b39c793031559c62c39449031542d63948263216959be19a804700965082b36c5a3035554a6036806f2a5159ae0508a0aacd315642ab8b08accf15642ab8d0eaccb0cdc0b5949fa34e))))) (q (q (q (ReplayFast.packedGroup 6 0x37ec21f92eb2c7114f629e805b0bc620c43468e3f28e6369271fc53d00b638442f188310d1a1844396872b036a0dc471f8db1265618a49c985df1b4218149728003096a3702995c53d00b636f434c8e109c7f14f402d82cd1c220bd46d883bb06420c3c1eb83dd1b4236a430393a1297a3aa2410c3c11e111ebe39687270d461a7c6d480291b71178e29e805b0bc636843038e110c221cb439387af25ea36e43518667087a36a23d7c53d00b6178c6d08e1107761eba3e8cda907ba36c23d7c6a30d3e36a47448db88bc7016c29e8e110c22179cb8886371b4a0eec34c932b1b7914f616687191c221ebcb8c8e110a7a1a3441893a90bc51ebe1668e110a7a1a3441885e3079e1c64071869f1c7e20846f587af0fa23c6271fce1125ae179478245e38a7a1a344188e11059a178c71f97272725178e2f18e3f8e325c64b8583e307b61a6471f571f8bce0f6c99245e388d65c7c38c85e2ae3f1c64308971f2a723a22b8fd71f07d65cb634f8ed6ae3f181c190830f0a7615249d3824709b2090cb8f57278d463b2431492f38d323bca2f1c5e30bca3c6477a8ed51db937563c881748f5f181c39687270522071478c8deb089219ba30bc6071bd24e849798eda8a7b14f470840559d0e015478693970f5e038c6f287d90c2e181c9d08efb1da61dec6ea8e4aae3f0a3c754532b8e5a0c8418b87290c524efc129868e9c230b341088e111c96084402d8db502a23bea708c05b059a08441778db50f4e03747084dd59d0e0c8418b82551e1a3754708806d01c64cac6f24ffba72618a47868ffb1bca08ec34a8f0a9ff74e4c3148f0d06420c3c04d82431daa1a6c77542cd80b60b3410f4e19a48a4d9a6f8c15b1df50b3631d82cc920b16f477342cd836a17ecaec8e191be21cb439593930bbe461c16683c306420c5c32190c704aa2412166c2cd0e223b12166ce7b26521ebc3ec82cd1d6938667fd805b036a36d42fd863b27263684aec872d0e5638642ef50c58e22371270cc72d0e525c7c8628e18ae3f0ddc0f055d98e5a1cac1b895d8ae3b0dc442b569d82b63c12b1cc1571c3d4b4e0ad81551c5d49ee0ac8d8ca38f056c742518782b63b3a6f8cdf11d2a4e4c7fd863b1d3942a602a92d3106137c602d821f00b636748548e97078639dc19083170e5206d42fd91870c7a187c12a8ea31be2315e33e8c56a30f39dc39683210e560c5c39485df218e09547518df10cfa2452863c7292a11431619083170ce609543218904a1531cb439581b506e23fec74e85fb2bb13fee02d8635043d3bb64108e9a9caf108c9414e518e5a1ca41494e3f9d9e3ad47818629272538663428dbc9be7053c72548159df60f3c6d845eb9cee390474b88151d4d078e3768ea71d260a9c72b41e183c236c476783c31d6907860f08da1079a3aaa0f0c3bf07b2369202dc205041e016c1dd81e103c617ac9e68df2907b20f475a83d31dcd37ce18e831705a61cac2a187290a92142438486272e420f2c628c6991e05204e74d83cb1d2d17ae0f181e100b6083c10985eb07760ea440993a71d2e39140a58e2709a61c7a41ec3d707ba3aba409c3cb078e1a7cb8d43a987520f041e58eb487533b3c1eb8eaa83c3016c0f08213040a3a1c1078e9d1c960a9c18b8321007e016c1dd85eb1da60c7416988132706094c2a18199157a1ebc3ec861d00c630b43948c3d0e4e30ec3b18c390252156474683a88bd7016c03583bb26c1078e02d81e1877658e202dc21303c6078402d8ed283c3078c1098c510d1a0814a398e8680b7078c1098c510d1a083c74e82051d0e17ac725872b0e5220f4708805b1ff6078494f860b054a42a4789483d8426081410781e318a21a3474e8e870bd6392c92d927a8bd7017c15381e083c73144346820f040a0c5c18e8eed1066477441e82d31c3218448e38e3f0e56150c39485491c8237cc72481e31cae17ac722850900c61c249cb86271ca117ae396854d0646150c29d81b506e218b442b93930c0218147218e4f1ca617ac72383f32001078e15481e29c7f017c9724e19907a081471f820f1cee054c742483d840a083c776883323ba20f43058611218a5c9a41ecc510d1a20f49728e18a15314143844e19907a081462892811c3239fc1d384e12152431c3968321062e1ca4313971f0d1d42a685492491bf5431e1028e7f18a24a0474993071d093866102820f1cee3bb441991dd007e0c5c18e8e1905aa43148638e1f02b23a12863c06706fe0eac04150c5840a0dc401f872d0e5614ec2a481b52726177c73d8605039a3a4478490c71c3d38661b8872d0a9a0c8c2a1853b036a18b43d8885727263a141f986010c0a39ec7418e8b0bd63a4241ec205041e3144776883323ba1a34396854d0e560c8c2a1853b0e5206d40008e19107a0dc4316850510ae4e4c3848605054a078c7428e7b25e23a4241ece19000208141078c511dda20cc8ee868d218a018cb4e918703c60a9441e518786420c5c12a862727263aac2f393011d9e12bc3e392f11c4e461c76e50c5840a38641908317218a0954313872d244b1ca434250c59cfe01749128dfa9c3308141078c510d1a3864862969d1cfe01746fd569da38e018c70350c5863a0c5c86254b99d06018c7644e199c3249ee18e8317040a083c862c2d50f4d38668628205041e3144346803f24f6471c70c82a91bfd) (ReplayFast.packedGroup 6 0x6bc02d81e71042183c00193b3056a0bfc937928f10623634940803f0c1e138a15ac00303ce016c9d98e25056a053472142b58006079c02d93b31c4a49540ab8da08007208430781e7105e0e740d79719000618dc41892810ef6390c27287ff056a3682272c5490a7613540d7805b1bde2dea271c77b271a386a001c82103ce0bfc30781af000612d46e087ff24de394c41892810ef5000e410971903ce152429d84d5105e0e740d7805b16f610143ff872917321c9c5cb860f073a1c842a185490a122e4c27384e909ca138c7298d7f200e000c4198fed23ba0df42b1840d0f66219c8d4482183ce20bc1ce81af00b6150c29d85491d72208426a8f0f096a2dec20287ff0a12392c2748b92904320bc75c81e7073a06bc02d872b0e4e18149d994ed1c621b9425b829116f6101401f882090931a646de48219d3a4e340a98e4a8fff00fc02d938c8abb00fc02d808083cf06bc02d88491bf61ffc6f18eb51d3636042f2860f0e42401c419883123ba1a3494088210aba38bc6d881e725be3a120f3c063207e079c94c8e49054a13841bf47ff909237fa2aec60f005a4c940a79495235a4a0c24e8589081a15743ff4dff9e0e1c2c7824dfb90921c4c7834df397022dec3608b529be300fc14795a9023d37be92a840490933ad442488cf8e4e1ca41b185bd0ec921266f188cf10923c0a6f1c82f1df5360e16a927e9093179c0d7872d0e523a6c42495a51d09212603188489afb01249c24d398d323c2a467c82f0d323bea417cd39105e233c2fd805b0e5a1cac29d81b50c72177c706801d001e57149e288d305e6150c1ce85490dce141c187831d11ba1c5c07184e709e60a746f193091c91233e69c882f0bf6016c396872b036a18e42ef8e0d001e57143888f07119e07fc174815b1d4d233e1908317218e09544674d7b9e364ecc71b4d3980b617ec9b981af00b60c8418b883f168709545a1482f80b6509441790c51b8236842fd839d035e1cb439585430a7615240da86e709aa36c428384b509ce34e44d988578c72177a417c05b276636346d8871b02b236720d7c82f0776215c26881af03c1215e41781af0776215c9d381e098a3016c2a6853b089a39342254857905e06bc0f08c5110ae016c02485fb03b220bc0d783bb06420c3c6bd8e89087e090a6bdcd7b1b4a3b241ef8ece9af735ec6d483c51b6135ee1e483cd1dcd314641781af00b631449a881e098a314ec2a486dd09b1215e42b882f035e36d476983cd1029215e0d7882f10ae36941e58db090af06bc1e783e31d9d20be1dd86e980b6022233fcecf1df60f1cb8d42cd859a19fc76783bd1dcd19fe1e883bf1d910b367558eaf078a3ad20d7c3bb035e0b3402d9674835f06bc0f9867f1d7207cc02d8ffb1d7d19fe0d783e30cfe4e4c3148c508cff3944b9542cd835e36849c986291b7a0eec0f98db50d2e36a402d8ebf0c0e0c841878ed5039f091c12141af86e21cb4190854d0e560c8c2a183170a761ca418e81b506ce073c2f383db059a178c42b85df0c1618a46bd804f00ea01c403583af1b220b7412e8d991b8a36f415681af186e30cc61e92b70cfe1ba44174d7b839e0f6c1dd83d71b62016c87042cd839e0f5c1ed83bb220a01ac6d841cf80b607cc0e78db5077659d20f9c1b50bf657620e7c3d91df5016e0f9805b059a081c769872d0e521a64ad28eda80b706d416685e30c0218c439687291b060b34103820300b606d42f186010c0a35ec31881cf039a35f46f98e9c9ba71a7c7774d7d8e5a14ec394854909aa35f46c1c69f0d321a1478a4d7d9d3a4b049694d7b80b607cc1668203036a181c2f191871d2d20a63518ed28faf1aa4b8445e38e5a1cac1b896c680b707cc166820700b61cb439581b51b6a36941b886310bbe180434f8db883e7016c0f982cd040e36d439687290d3256946de41f383e6178a347c0ed03224d9c1da91f88bc70b341038203085737c474e41f3859a1cb4395860f079e10ac1b78607252207cc014c72d0e4e4bd435186991de600a478a41f38bc60b34215939303e607c40f683cf0c1e20c4940949509c2056c0aa814f01ba39249f68145019e03b46f745e3859a10ac396872b0c0e0dbc94882030d323a8a215c3cf059a080c21585e31d2a3a9434781cb038a5c44016883323ba3bfc20c80e301ba375c95d8dfe8bc710ac1e7860f00ae1c842f1802d05fe20a46c181550fad20a6347829705fe00b41e7860f00ae1c840aa8d7d0faf5c447f6883310624774940971f1dfe52542ae849d098610342c4922c8d1f181439587270dca12bcb8891c52e3d178e0ad8eb48a7b1cac394862f05a21c22215c3cf0c1e015c16682030856401c4189281292a0e942708e950e5a1ca40aa814f1c4a390c414807301da4b340a293670eda07c4701868f08be3b02215c2cd040614f41e7860f00ae00b4b8f8eff1e1212cc20c937510624a04a4a83a5207610ac71080e301ba375c9758dfe8857053c25780e3085635f46bf93091af510ae20685890aba1c843f087e50d3e10aa29ec5e5079e1f5a166c05b059a384429e8d990bc639ec6e98e7f05fe3a126e9ce8506e21cb42a683230a8614ec0da8dd31d26215c30097249ba70f6c2f3802d0e561c9c3069489251e20cc70f91dd051e5c7c97884af2cb23a422f1c53d1c225c8c29e805b1b323a1407180dd1ba6)) (q (ReplayFast.packedGroup 6 0x73c74c805b095e07cc775828f25224bca147c28f0a1e056c6d4428f9d063b249a186991dee189c77941f3805200cc00181cf1d323b9c9c981af03e618843128ec91dee4d0c741405b805200cc0e78e991dce000c9c98543062e0c742a4805b1dd607cc31086250a0e0b540a981591c8e056c715837f1b51016e0148033039e3a64773805b051e4ecc0ac8e2a851f00cc01481af00064e4c02d935104e23b9c1478ef4839f00cc0148ee700b6000c9a882712726181c0d782911afa3bd471584b9039e3bac147c5e525e618a431586271d9252e41478ef6839f016c00193510522181c6be853b0a9213649d38639272500a62ae84e5039e016c01493b30bc5179e38085068bc74b4c93d44e5839e016c001935100520a449d98e2109ca157602d800307f20222272c1571b39073e014805b00064d4436e805b00064d4401482911d364ecc9d383f925a636c2014c05b00063afc01486071afa14ec2a484d9039d00a602d80031d7e00a40e7d3ab087e0c84187948e80af18bc38f402980064e4c305805b26a209c40d784af039e0fe41fb83eb0052367474e8e9b1d4a3a5c2f28057051e3a9c3178e7721523bb202ac77b1c8100a6001939309ca18bc31381cf07ee0fe40d7802900aa36d2014c003039e0fe49c984e50c5e189c1f5860b0c0e06bc424802910621a342ae8e7f28f23b6a2aec0031062015c346855d1d1e038c30b455da72e471a272c003039e0fdc02d923f26a1073e02d8003061e3afc74483210c0e073a271c3ab0a0d0ad676b84e7006100ce3518032851f1aa498392a50d8d00ce01986a10006016c14783fb1e1639340738de485271a6c786428f8dd200ce00193930c0e03a43d7869b1b6a187c6de4003800603a4019400380060a4c0f9803308d63144350828f1dad0a4e1498033000620a2149c2b505260ad41b8803308d6314402d872d06421cac18b81b51e163ae472686011bca178c2ef841f0c5209545a242b580660ad434e8db4856b01ac2ae403389c60ad400184e51da61c7400185e70c72000c019872d0e521a543428eda8bcf17ec0d7805b0e5a1cac0da85e711aa177a2f3ce97062e0c7431086251dbe360c73f44e583e6138c7288f0d056a1a5401944e3856a1a7c019c00309c63aac76b84e51da65c8402d8e4d1bb600cc2728ed30bce06bc14784191dfe477441980d91c0e42e4b858e7e89cb016c7268ddb0c0213940718da489cb06bc02d8321062e00fc1fe91d126e62d0a271c05b03e60a4c7858e4d1bca038c2728db485271cb4394829309c518169cf92f089cb0fccb3a44e3ae5606bc0da84e32e5218042f18fe489c720cc8ee81af00b61a6478a8e4d1bd200cc78187c725e235ea15ac72d0e4e314415a80031d9207cc272437b80d202020f3c6a11e15022e3968321062e1ca4342868b0c56094a01bceaf0d463ae2001c003006e314439687270116587475e408b800600dc757808b0d3a3ae2045c5fb000600dc757872d0e5606d43498ec10c3e431c2ef4037800631440d7805b0e5a1cac0da81e7006e17ec045841d0e422dda045c0370bf6079c045800318a206bc02d81b506f61c6c77381591d310dee07d872d0e5614ec393854909ba3bd430e84bd0e42195c5cb403783ce022c07d800318a2016c29d87270a9200dc30284dd06f61a7477a84bd09c50dee7758f0f083a12f45c2403783ce17b40458037000631441b481af00b61cb439587270e5206d41bd8eeb083a2e2446c88d717164a0c32a85df0f921a4c305868d1e1a1d9c94886271d0e3c4c375903c86f71a7c0f3c00318a21cb439381e7056b587477741e7811603ec0018c51073a06bc02d872d0e5606d4a7681e70c0a0dec25b8b7b11b60ad21bdc72d0e4e199c78041e7811603eca76800318a20e740d7805b03ce1f2c25e8b7b07fe0a3c1bd41e781f6016c187853b0136107c0c28b85020627e2045c05b0a76152404593b309aa079a3e5c05b1e3239346f5472191b2215a30ecb7b096a3b9a272c69f1dd5079e0f3808b000631441478eef00b64ecc77a87271dce12d4271cb970cae2e12201c0331cad0a3e39687272c39079e02d808b2766000c628872d0e4e079c20e828f0bf6199c1bdc5fb035e016c396872b036a3c641bd85df0c4a187c74591891e290dee46d84b51e010a3e20f841d00b606bc147840316f60dec37484e31bca361c02b903b2e21138e02d8e4d1d4236e40a793091c9d100e02d804900060e7420184e32b52046a271c41f00b60124040804f00ca05ec6f28dc908b23fb2147c05b2766000c1ce81af0e4e35f414786011e3237cc6f8840283cf016c0018c5111b206bc5bb839d0e5a1cac0da83ff0bf6215a045c00318a20e740d7805b1c56138c5bb94ed03ce2e147178401096a022c71c44e380b6107420f8e351c9a37321d2c69f1c69079e7178003073a06bc02d830f0e4e0c740da94ed03ce18142fd95671c720ffc6f941e7873a1cb439585430a92079c2838e3b09ce23745be82b5ac02177a0f3c2b509d2079c70d861d0f96387a15ad4ed073a1cb439585430a920ad428487cb1c3e0e9494c8e310fb220d49de43a58e5a1cac31085df11b61c3425a8e38856b23745be85df0c420ffa0f3c72b0e5213842748e1b0f96387c03181e7074a399c3ec82a5106a1c249de86211c61079e715872d0e52115c8de8e368007) (q (ReplayFast.packedGroup 6 0x17b627284b5090a17b228ad6d9138614544db45fb9322195c4e345ed8a4a26da060c59b018113961dd836f1eee17b424b848586de0dc40f084e50bda17ec1df83cd1b3e1212375c3d71f0117ee27285ed06de0dc40f085fb1b4612122fdc4e50bda0dbc1b881e1294a1212272c36f06e2078427285b3090b0dcc1ba84848b7319f47cb45b386e20dbc2d98f771efe0ef47c345b386e20dbc375837106de44541e1913089cb0dc41b794a51b5911662c383432d91115e1b883752dcd02e64c489751166116422b93e4813b15aca2b4087813a021c1b8836f09ca215c2de80b889cb0dc41b785bd059912162dc81f38b6a1542043c09d06e20dbc0f980870b6617b42fd84e507a20f7488582150426438c4328717222209dc24288d489cb17b41b8836f220e0f5c8998215042643ac017837106de441c1eb91330e2e1c4489c913b04ee1aa427245fb813a17b41b783c5077e0f2c88b8215041a439486780630e2e1c4488e911f0d524a7c15487ad101a5c322f6c5ed06e20dbc3d745b3813a1c8424385b3013a1c841b883bd104207cc0b98021002e003c00e899312fa17ec08d810320ad1c862d981f3013a0dc489883c30caa3e1a2d9c1f306de44541b8836f221202741e4836f0caa3dda043c09d0776005c007808703e602741b8836f0b661c843d7c7671ee60f147ba476787a20efc7be47219f0e0dc439083bd1efd1c861b78f768b6707cc04e837106de23842d988190bda16bc375c3d5079244222f6c3d90bd916ce1b78789230216cc6c594cb0136194c22788d88b6702741b78849168617b488a41f383e616cc47046e98ffe363a32ac3bb0ca916ce2d981f3136e1ba446a8d8f0f22218441b86b9065605cc0108017001e0dbc1ba801d04e2046426e857125da264a374c5b303e626dc37486dd0202249a374c0fb0bae17442e485db0202249c17a829f038a529a0f9c46b0b661ba40f988190f12362c04d91812996194c6c780fb06de20dc35c958f11e24604a658653124507ce04e85670b5e16b428c857f0b0a07cc4d980c1137d1ba604e867b8776124232ac017001e020a2d9c46b013a16cc28f8b450b5d0e862b394052995027604e84b7074226dc2d9d5f111a912de2dd800f02e60074374864d01661bac4bc86550f9612dc3ca85b30cf6241439091990e3616644cd898d116e1d3606194d08e4316f4771467b8dd6108caa294ca8cab1ba432683a12b62263a2d9c37306ea377c2d98fd287431c841d0809d11aa09c40b98021002e003c1b7801d0ae2264c586879110c220dc35c811909b50e861b78375105107ce1b7837523de1ce45c440ff8d7253aa060c37106ea371a04ec9790ace1ebc4fc874d0dd625e41b2836f102e20648f0878923021f2c6c78d8b106e532c07d809b03e61ae432987c90f9e563c438899f0caa02742c188f101821aec46d40c18be239b43b380ff0cf603041d0846693f31bac4fc881916871e248c08d8b0846532a4fcc9790ace1ebe2d6857f16851d364bc85670e9a16b42bf87ae8e9b1bac1b788190f961d344c747af86e20dd42d685810b0a26446e3899a8dd725e44fc832b0ace008400b800f06de00743d78b850dd61d3440c8b93134e264c20686fb01424f3a375cb8516f61ebc4bc89f90656159c4db898f16861bac2d64b8596f61ebc4bc89f90dd2159c1ba8b85106e217c3bb87eb1b1e03ecabf89b717272d0c2d64b8592f227e45bd86b9171226dc19587af16863a7c3298567133e45e45c28818971315c43624b8591e2248e3c4856702e643040d5892305e65b3a46dc9232842236a5bdc7af12f227e42b395f111aa2d0c2d68b45adae20623d7c9790ace14d42bf87af0b5a20643c48e0506e60dbc2bf89790ace14d43d785ad10324604a6586530f12362c04d84530e9a02844c747af92f227e41b7837511aa57c44db87af0d892d0e1b883750b02160c2c289a31b8e26ba4fcc5bd06de3abc75688568c9b1234326497992f21ba24c0c78b0fee13024bec9b70bf6265a4bcc46b06de0dc41ff88d78802005c0078643010119362b5864c91ab001449348578b6e16ec8cc484986561e248c081fb1b1520be23b847f13191d363c49181267a363a374c74d1302159c1b88375105e1ba42d6857f0b0216144be8dc713111ba6195836f10321e248c08d8f106e03ec35c84db0dd120be3a689810ace11ac417881912ea160c23685ab12e217ec2908978905f11ac195836f0f1246046c594cb013607ec329844f12e120a63d784d49043107c20e94168fff46c4a6547cb8f1246046c784bd106d1c861b783750ad21c843d7c73909ad1d36ad889710ad616f432647398d7203eca75472186de0dd4b7c471b8e52165c8cc46eb90321e2437d46e9a46225e2326c37306de515c226861d8ca6185e04d9416896f12d425b94ea8bf70dcc1b783750ae21354aa7844d0d72194c04d87388bdb0dc41b783df079a441a15dc03b28e10ae615d82b88bcb192432682588bc7170ca45455d82f60104b6580b10106006485244e58be600e494b970e899b041408089fa898f2d5408189f08807414c0aa90e6852301048be428f883e3b420f9c5ed0805073e26b940309b106be3a6868480b710f42fe8393099a131c39d91930b66123a019c039260100a602680031d8e4d62001c72b0e5a06bc001836f0c0e4e4c01980291dce) (ReplayFast.packedGroup 6 0x2062424c003047d210607d809b02e920a617d92ec9043040c9da47ff93b2021c44f47cb80060c84187823e8f9302740a380b92a111b162eb85c906e60dbcacb844d089e15dc33445ed8aea1b1205cc7590ed202e42f647bf82aa40ca3d7c2ef28711e8e1b9836f08d6112c41747698b4655b239fc87b010e244a390c5a90e371fa440e46f18a3604a4b3845ed82da17b2377c88f010e26aa363c775103a16a2361c5830b0e22ea33dd1d7063d19de0b58579233119562b884dc8c9b11e44a84619825a5c1a2fdd39d120d17b639494748bb756cc9fd84c2828f051c2ed89d1065223522edc5ed12c5051e47c88d504e2051c44b816b0b92008400785db0676258c3ac875f13aa27440cd835d1186243c113920b10aa4bb44cb80af047a000c0ed83252c0a09ba2f6c147112e1d544ea89a701a6066c4614147828e47d22e8c36f06ea594a2e0c33f0309147e196851e8b731b5c19c829c8b67098c1aa9552828f1d7c0a3451f84c60b9414e451584c60b941a482d289e30bd40e2829e88af475c2d7441b817a0622201c81923023f1a0c1c35528c9030608196f08173060c04e8963017225a42bb894b08fe15ec443857312ae154c060895d0b0212742d388190ea225bca2e840d12a103060c1809d12c602e44b48577129611fc2a9853506e20dd4060850708ae25bc37389350b0a0d143a28365a4be169a0c1c09d12c602e44b485730a42255a05cc09d12c602e40c183650a3625721b2c09d0e5e03043b2418386ca02744b1872f0e46154c2eb85c906de252c333865722463bf43b280c112ba16042d388171032460494294cb110e15d44ab849d097a1f84833841b03063f7a1b2c09d12c611fc4a580b98af2021c443409d8eba027405c87290eb6531c42b40b982d615bc38d409d8bae1744342802d0b7a027405c8975131225c433e846f1de60d9205cc0b90b7a0dc41b788d6813b00b42de809d0ca617242eb866906de15ac1b9844d004e02bc2e88685080613c44ec864d113d13c628a864d09e226aa28ac88f09e311ec33e8ef310ad02e61b78371017212de2de83fe817316f405c44858b2a141a05cc02d01722624242871b02d61d4c44584b7130912162b6856f08072614043888a817325d42eb85d10e7e19f434280b910ae3bcc3518f0c86cb215c05cc37102da3bc405c8ed885c7195c47742a98b2a14220cbc34b2519051e04389d0811f005c00e8196805b19541dd85d10b920dc41b7808f09ca19141b78371011e139427885150e2e1c44171873f028e081c060802d0b65051e0a3808f06e20dbc20191432282435435493290552186c1b244038786449c89290d10c321aa499482a906cb585c3d6402d86ca1cfc28a8147011e008400b836f299a00b41e19127224a42cc30c86a900564d943cf932f0dde1bc427982a5028a4212016c36504e2051c1b8836f011e52940108017001e44248a19141216e00b42f886a926ca1e8c42086c7095e046c19b90b5028a053c28f42e386de0dc404784e50e221c5c2788515028e12140108017001e100c01683c3228645042f886a90bda435410390b726ca09dc2dc87a30e5e1efc420876526de1b1c82b84af05c6046c0a782a50b82147a2f6c37126520aa40aa87ad20ae1efc1b2827105c50d96010800f06de0dd41b2440386de0dc404784e50e221c5c28a8147294a07840108017001e0dd48849127224a100c859935b21a2207c0aa84e109e6414c842814502820d4c91d836586ca047a201c14706de0dc404784e50e22449c38b91250d5214542428021002e003c01593650be609dc2dc87a30e5e1efc42087650d8e12bc171814f08060a94842811b0b83066c09f45b980564d942f982770f46210436145b3811e14540aa814706e20dbc20183c320ad147e0a3808f06e20dbc84583c3210914560a3808f06e20dbc87683c321cd051e1b78371011e139424283bb0bae17442e483cd07b2191427896ff0e221c5c88991110a3e16cc28a818f1712199c0a3910c8b67175c2e8837106de0304ac68685221d147e35483d9079a0dc41b785190a3e207c8668207215e00ac2f9936504ee545a278c36f06e2023c38e84e5ad3e0f341f183d9221512ee2cd8550891f0efc1e58f78831f1b540c7436589aa15d408c408f86e20dbc04783652d461c5c7c94365811e13941b883bf07ae1c5c7c04147932e195c4e8408f89ca12142eb85c906e2023c2708147077e146428a8b89031e265c33389d10cae3e0a0a3c3711efe023c0a3839f06ca2e244cf4365877616cc242848e831f0dbc1ba9648828f3e6427284bd06de0dc4b518f93011e3dfc1cf85b308d612143888f9b09e613c44d392692a86206a047c5ed011e051c3ac895c828f272c2eb85d113461a142dc408f8bf617442f683710b6611ac7cc8f7f1b5636bc27284850bae0dd433d84190e423e6c283850d0afe166c2ce81230d0a3e5cac6808f133e19f44df408f8d5218642f884b309760d940478873028e19dc4d7408f86ca19f433a926910de22ec2e0881722fe1f840c7808f0ed11c862f6836f06e25a8c3888f928bf717242f6836f06e25a8c7c985d706ea2e2426a85350ae6199c7ca87210bf517b627284850bae17241b8836f06ea0efc2f68515171213542b986670bf63e0a2f6c37109ca0efc1eb8f811f0a0dbc1ba85ed09aa14d4390c7110a0d)))) (q (q (ReplayFast.packedGroup 6 0x153429d8727085601940448083007a0104155947d08a6190433442ab80060c7418b82d7059a2f342f582ab20ea3962155c5f5054e0aac74945f59c92386c8368e428857150c2a4850b006e10ac01e8083002a1cb43958089001e17b631d93548baf000c187831d0e2e0a6a2e8c543062e152401d9257010601ac033806503321424388842b02f617260d185318ec60692215c317063a0b4c001842b0a62390471e82751c3514c6001853102a638bc13a8e688b43000c73a82751c7514c6190831704a63a9c74d8e7709d65312215c003063a0c3c14c831705a610ac7538e9b1cee390427582ad190910ae215814b02a638ba215ce1b02b23922149c0371d3a0a4c71881591df50a4e1498003085645dc10c442b81120a4e2158db4851f1a6434f8f031e2a0f5ca438ec0806f233c01b41e78fa20f841f18ee6806f1c7401b828f03ce374c35181e7851e079c775428f81161cb439385ff0cd1022e0018321061e08f497f8848806f1c7401b8eb91dd6168438e80371d723bac1498eeb000639ac1478de5011603a46da4037806e1a8c9798eaf0a6236a41ed8003005e00e439687271bda06b420c87a50cce48a42fe8ef51e2e3b9a298c08b00060c842a6830f0a761c9c22694b081174d24032808a806f1c7401b871d0a621a7c3508eea8b430f4477d45319dde3c2c1e98719001e3c2c001872d0e56182478c85310c1618442ef81b71d1514c60018e6f0072181478044cd98ae313a263c04105b5107e03982d6883b128426a4175820605d21bac00f048608fc048920c86e3003c1a8822704c64644a798171061a16fc01195292b990c2e18c830b05310d0e26684c685c7003c3009490831f003c18a8ddc8173002c9704087810e02e47e9841d1fa102e621084232229021e8a68fdf083e448a00bc263278d003e45d8017010e003c443851b0a4202e44ae895712de55940c785ed0b0a246c4b486b90652156439a885f0fd616b4007864c802f003c05c896f0b0a122c2d7881710c60b8c00b874685c7003c05c896f12061f2444b88d32c0623aa0e0c6e71b75051e40c91810d2a1cda043c5a3001e47d2010c48b0b5d007638287ae802f003c4b7867d12a1003e00780210f92005c00e82e3010d02761a38dd90a36208a043c09d028e003c3af81c10ab2244a007c09d028e02e4007809d0916051a007c00f03361d7c3ff400f8042066c04e81470b0a0cbc3e485c9001e0d8c3af96db0e7e16b495a8227102e206405e819110c647843c486ef2bba4fe4ad7867d08ca1b9c043889b110214c43d791490ca621ca043c087063e25048a4892a8383008404e81470f92005c00e848b019a1b0c2d692b5102e45fc0e085a1114a16b440b917f06e20dd42fd87790686048c47e919f1216166c38345a191b2241a016c34900590dce172923a86df0d2c8dd42e3819a4ad20e0c0210f92005c00e80cd256a2454483874d1149023e2c28e7880431d7c01088fb010e21da042c2fb27f100b6172934e80431d7c04e81470bae172433481c113760cc4042846b005a1f241b8837306de02e417185790cee114c2bf84970b420d2c0cd817b011e16b440b881910c6460475d82570632232c17b864303d2101401082050dce0a644478e150e8a0d1445545a185c6021404e81c1028e02e401686770afe26ec235819b0b5a205c4318915116e235c48a41c183820b8e04e849501090ad61a38dd8838307040cd816b005a15d48cc809d06e60dbc1ba82b50b42516c26a817b0e76473a15ac755038315d42eb85c906e60dbc334845302f61742010c3710042005c09f850d0b4102d61b18220810b02142eb85c906e60dbc36296870ebe19a2042c09d028e02d445980b506e2005c007836f056a52ec89a91190382021433741c186de0ad4a5d911906e244d417180b50382083433741c1856a52ec1b7911910de00bc2fa87c922ba0dc489a90d900c6236c9cb87ab0f4207047eb92e7203a095ca6148db86de0ad4a5d911906e244d405a866e90df0ad4a5d8371226a0dbc88c82e3016a3adc337cf8b078623b2171c5d70b9219ac15a80b506e20dbc89a911922aa0f0447642b58ebe0b8a05ac5d70b920ad4335866f10de1a5405a486f8f9220be8ae869922a902d63e4836f2236003c00e88ef084602d47ec466f8bae172433582b507760dc41b784011d6e00bc3af82e32232453438e871721ee3e948af42b5813a20bc0a3402d813a051c016853b0e4e175c2e4866928ae19ba016c09d092a0dcc1b787270bae1724334853b08a61ca404e802d08d6051c1ba886f056a066c0bd86c309ae24242aa85ad102e218c48a88e50d2a22da15ac2b506420c5c3e48258856b1c9c2eb85c90cd214ec470809d092900b646d87270bae1724334802d0a8614ec1b883750e22190c28388e105c63c0415a88dc91c3005c00e88e0805b00b447648e58f9234e478a48e1819a066c43748db8f920c8418b825911c91e8e3b887368cdf175c39385c90cde14ec3d182e31ddd2126190884891b3030c45248d78cfa241a46ac55f093a041442d48c3800608f245dc09d028d22dea1788a4916712042438970913f047c0c24897868a24d2447c9d9125e3f1c4df488b868a47a243dc457063d030629080c090e7076c11f48718b0616a2171c2e311f521be007837306de0074058845290cb199c9dc4857acfa) (ReplayFast.packedGroup 6 0x3c0114055a426173420b405380d64cb2027c5590b0a1e8a01bc043272900ce2af885a805701041ca40018056480400780550066016c01581b703c218d401b80030e5a153439585430a7615240008e610c1e014c04581ad0c5e177c35585e10bd64b5c025883125021dec1d38e3d009e01747b082d101da37dca6091f8835b000c72d871f24a2056470e408b8056015400085490a9a000c2a1853b1cc2014c01b81e10066016c31a830f063a022c3738507193a5b7c38f408b801e00ac02a80010a92153400185430a76398402980370066016c0db872d0e560c3c18e8e750c5e177c35585ff053632742848f6127722eea029c00309c2139c2748e750a7a38f2000c00f006e0784015803300b606dc001872d0e560c3c2a18729063a15242f480530c0649442ef82990c1618bc31b850710661e840008b53194232740e181f1006a32043768e3a8003003c0f085e9006e00ac02d872b0e5a06dc01980530c06177c305863710624a0441987a124a218bc02a808b03c64c1c00081ac83c73a5c13a8e26811716847534053801e078401b802b006606dc31a872d0e56014c2ff80570bbd014e01b81e10bd200ac02a805b0c6a014c7508ed71e32183c96b8277106620c43d092810e3e070c3bd80011c9e0e9c270853c80a7000c18e830f006e0a6c0f085e900560154019805b011617b42f5860f25ae012c41988310f424a042f7877b00a6375c72081bf81da48da029c27702b6394c0298dc08117000c18e830f006e0a6c02d884917750156019805b03c200dc0018e691d3617a40458ecf25ae20cc3d092711c5e49442fd81be8067016c01581e100663ad490080031cd217a41478ece8067016c01581e1006e022c0f185e900663a54755860f25ae20cc41887a1250249c43bd815b1c4a390c6d0803d00a701cc041403380663a5c30785e905fe4b5c9478d9d106620c471081e725020152019c5e91f4a00cc19182ff1dba014c15543238bd23694147d2d71066014e3d0805280673e942f480331dba0a3c155c83329121c2c76f428fa0da389c0f381531c8900ce034906d1f4a17a4395872722c24b5c138883323ba00cc257931d1c721b942fe83a483cf03b401e845483c7000c2a685430a76152472f8e610c1e000c17f928f1b2a45dc70e408ba40200aa02dc02b03c2016c0f0802b0116480431a8ecf102a1a7c33f408b87c60f2c1ee92011b4a3b24a43972c80b748041d4402b83c218d401b800306420c8c187831d03c6087404581e7051e0aac01583db1b2a36c46e083d71b42180c928805b048e0a641e78d8c87b7000c1908323061e0c741f183db1cd23c1475a860324a2016c12382991c5e0f3e122827516510aae74d83e31b390a3e6cc83e31d0900ae001831d061e1ae414d8635043a0c5c0158d951b6209dc1e582ab1b4a1ec41698d91054e2d3a015c003063a0c3c35c829b07c60f3c7348ecf005617ec9b285d70f3e1ec4346903f1c91022e0f08635006e000c0f1821d061e14ec393831d0a920a3c14d84c71be613540458b2e898f3a94b4e8dc0851f078431a80370006078c10e872917060c7418b870b05aa2d7c1a286b916ce1ca45c1872717020784187876316fe15641479285165e194c424428f8b0a215442f88630fd61d1c34b85ac83c7078431a8037000608640f1808b165e010418b831d098e0b4c00186350432150c2a484cd0e160a3cb7d8508851f0c74020808b062e0b4c396872b0a761c9c39485490e12170c3138399072e19a426c828f0a9a14ec2ae8450899b18d438f85490a86142c0458003061e0c7492882992496204c3948b2b167a2cdc59486ed0b41078e01b81e1098e000c31a82190c121c2c266872917060c5c18e82d316be150c2a4850b03c62df2304c037062e0c740f084c705a6000c31a8219061e14ec3938549053613543048b5f1be63a9474882a71ca518260f084cd875220f4728828e898f000c31a8219061e14ec18e854926d20a6426384d70c1217ac5a98b5507521ec42664609a6d2152429d84c709ae000c18e830f05320c842a6872b0a861c9c37285fd047e0b6c01d8453242e2ca459a8b31165e27b41bc81091c4917ee74d82771e0917b676e82771d2d133618e831705aa000c187829b099a175c25a8ea51d22521478e45d7863a0c5c16a8e9b1d0a521478344cd863a0c5c16a8e951cf6521476242ab9b8a367418b831d1b320b54a4242938322068a0f0c29305561cac01b85d70e2e000c3968321061e17b40f085f90bee08fc2a4853b09aa000c39384cd0bf618247348e731cbe0f646f945fb8a9214ec26a87271d4a17ec6f94609965e2ca413b8ec307b23c12266c0031b3a3654a5b8dc083c31cac39685ed03c2174c32241e1801e1cac39685ed26e657642ef862503c2022c19083170c4a0954395872d0bda2c9a0f0c321062e4dcc12a871700061ca40f084cd1d4639c47818f1b1f4a3b022f6c00f2cf617b22fdce9b1d2a0f646ce45f58e5a1c9c2fb86668bd7000c2f58e5b1ce609e470e45eba51609dc13d8e2085570a4c96e82aa8857350c5358ca12be234ea155c03705560c5c18e842b0e220b522e8caff13ca2b4caf88afa8857019c2a185490e224dfc28381450016020a155c711006e0c5c18e82d705560b36312820d2a450aae2a485430a1640b4190830f000600dc2e8823d0e5a)) (q (ReplayFast.packedGroup 6 0x42624e810891670a6c39c8298915b020c7c348ab8b0e1b42452c0fb28d5226e00a88e69103065414648718a4219ba411c47910e117062bd85c0802b0d741b180151046000432188c8904706dc0da8822802b0d840dc81bb064a003400a801b02d602c46ee4857837206ec19796a52d360c92424c665067a5a922eec5690942460c387850a874b061c0d140ff8ec6245c2ee83a512a612842b4875d12ca003400f875712d621240ce81191106136408080fe909322b4069894c8bbb06dc00a801f037617740ce81410eae22b44ac896b025e24c447f8351259e1c4c16e45dd8eae068caff88fe874b1d7442485dd074a068a30cc5170c311f4e13091be874b12bc48b888312ca1f4c2b086c10f161fdca20895910ae24c41d282612845215e0db81bb06a604ec38282dc8bbb2124006801f095e047c2e585dd0eba1b9400a819d122e259445686c110ae220481b81410e0a41a4291894511a2225e177888f8c861c7a440c1b7001a0054091812912b24c6483482ef02a2220242bc8ad002a007c09f8857126122060408f4e90af049c81b4849820a245a40ac815109241541ea904e90930f0c1e49050902b3d147a183bd1e8d1f4e44195b312a5151636a91828a63141c28486e702464aba1fbc59b2c310e9617089168747161c2c985911ad10ac613082b086e30d44113825902d60cec192826904d60b8c05180a900450c56b668f1f1e6e038c7d742878142286a0e9c495092e0fdc229405780ae0c3440a834b29e6089c196831b0b7e0e94143829d0532071438b8315074606d41b8870b0fa621243ac870b0ce605ac2a2831b0a9605b419681d30a622a845b28b9d262a1e54707875f174521262a2854b0a0d14c638585450a9605b42988a970dda141c54e47d3804e1a7c78845318ce615142a59503285e048c43685110f3614c472a874d16c114c63a68b8c83a7280c4ed89f32a0604bc091851113f9015e40a834b29e6089c19691a7231e464402b809b10921f4c3c78d9b2a9a074c02283a50ce6115429880af014e0ee42f7848b1102215c5018857111e156453d80d313d5223e4458dd113c5215e2ad888f0b0a47a42d682fb10ad223e2ad88971032223cb828cf6912f16b42c391791625223e40b881922fe5c14592809f1ad522061a582270ce6131c1298073033215fc440855b0b5a20643c4970502f20bec8f48ba291035a144f9888b140514c640a834b044e1f4c3c781d300ae53cc02283a508aa19cc8c78d9b10924644440853108ee11fc66e8b0322f63522298c227102a464402b834b231e1f4c6cd878f008a553442485a3050e14c424a80a30c164e4444380730f4e065a443c8871eb241ec0aa9030910f221c7a3814f2089221e0a581491ed122061a5819b0a611f4e42485a300ae0d2c40a918f044e0cb4a16828729e608ec14f85fd05fe1f4c1d280ad29be17f41a5873b0e2e199c91385cd2d591f4e11d829f0bfa1cec8d394f30c921f4c33384c7015e069217fc25905fe094a424c763000914c695588132af910b6b82881880af0cb4113823d0a622054864805703a218041a5935b06de192430f842c80af20541a5832d044e08f48ce91910a6255f48c782891092015ca2a4849902a0d2c1968227047a463c14490c906de20f6a4c871e8a630cb4113823d069620548c782892192180441e92b500de0dba143c227102a0cb41a5828729a60c341924287902a0d2c113832d02f621243c78287064a05b429843a380e201dc12940c5874603123b3c4e52dc61d9c43bc48f1ee5216e88f80e120292126424834b044e010c40a94f3074a1d648da4849869620543298027231e0a2c113804329e60e9441ec649085a189c30f871e902b0cb418e872706421cb4001800105360a6441e8849047a17f40bd887727e21c5c333885b0886205243bc32d063a000c36e829a90df016c341861f07fd20f618e832d00060a6c35c82990e2e1b6c42d883d0336216c3948b33167a034c548485b80061cb439582192bde07b402d483d81f61c9c59d94eb13d920c612c9559098d208e10c88c8902b53a420448138022001c05947ffaae2363a3e8c569070647942a384d68f93199499d47ab8e46157c3d947a38c7608723cfc4870b5d1dee28d85aa8ee316043374745895204cc285473f8032004c305471b8a36379a383c33f0af6044ca2646f58b0a15543b88fc689874c0c26142e3844e094c8d282e304791bbe3c4918123191b3e26c949709a91b161f6871e8d8716b438d84248bb71e248c08d8f232a1cd2084c5610212176a11cc2bf277508d611a823906491ab60488043001d1aae2e682e904c6173c2e182aa8d1b01c41d946838c9218a402d467f8d5a49343724677acc20bec74f466f8aaa16aa326c49d0b0213da0f2c59503c919162c396730b5118de3258095082d003e00791848c17003cb444609801e5ba22fdc00f2a0903e600780f88bdf003ca4f45ed801e59922efc00f29c1175e00795a68257003c09545a1801e1b3a2aec00f26e114f600795b88a77003c93c44cd801e528a263c00f298111560078682885b003ca4e43db801e40221e7c00f299d0ea6007950e874b003c6cb4323801e1bd218ac00f06290bfe00794908557003c93e428f801e48f20f3c00f28bd078e00791f083c3003c95041ad801e4a42045c00f0859016e00785de8047) (q (ReplayFast.packedGroup 6 0xbec457878910d604ec0ce8741110a1b9c918964512a926de208805a936705346c749af868a1faa452d1810f12363c45288369357165497746e18dc20ee24d3c8930a3a2222090c12109ed268e4c984751351267e1b383691f0e44c494d911493370ec41d985c3000e0e5a4cbc397083911c603a9212831b030c238818c932723144c689a893230e541c98007220912fe1b3836d1f8e1b0425f498f933a2636061818c931301ec7c34985926a4ec24c0c36706d201ec1f249658e4a0db41b5858f12c925f61c5945a8fe3098ca8e47eba7f21fc44ba461787061fac35c949b2dee194c30b926a92f311bc9ee47338eae1cca4b8c6b90e6e194ca4d496b8ace0d9c1b68103130238123e8d3fb24611cce3b1875d0e66259c4b688af129e25ac2c7872306ce0db41b581670ace1f843f287d1129211c44b847d18ace0db41b5872302ce1f843c384190656159c6c58177013603ec08187d092eb163c1b4836b0cfa578a1d0c36706d6120c1d049718142109a4b7c19f034221d24b5c19d110906361b4836b0b2248240c649698cfa11ec9ee49638b260d1c6ec851712c51ff61b4836b08e2118a3f1c7e3084d1cce3ae87328f5716340b4836d06d6145c3d587fc8e671ccc3ab89d712d21e6c436942f0cfa26a24b4c7330eae275c1a3939d1351258e3cb877312b11cce3ab89630ec61d5c4b58969110a25b41a3872302d20db41b5896f23021eac49a89550ac604544a4891906521ccc4ad8dd90f3621b4a09894e8e670e0c20e86b902f61ccc32992d892d71d5c4b4872302d20db41b5896d12d61ecc4b7c7950e9a253a4b5c5630abe22143e88949015e23a23e8c9550fa225224b4c72302d20db41b5856706561f843d9878710aa1e546c7923121821cd436880fb0d7225a44b5812912aa51ac4ad496bab2a25b24b4c0fb12d25654496851f128525a60a6814902960d8c1b3836921da439c1f78f6a8ffb1ff44ac4965a7aa4fe24b1c5910b2626b24afc65729950e8632b83a092bb0684449495986da0da409484f692af16749f74953865a4a524a8c62d00a525360bd9643023d252e2638198928b564c370948c89bb15d40f184dc928335bc6bc8a8d2be23302465c8cb13c1007e36a88d1253a007a3ddc91b23ae561a047c563011d0ac686087bb056124d61b5836d0f6524c61958e9e8fd715c4a75883701f6217ca8092528a5f14847e3803310be14bc3f58870925f15b439e492b97ea2ef450795f117f5249e02195f7023523de1a48e01287207a418c86e711ee0952491c5850b0e2c6222bce050a42115a48dc557011d245e1b1805685b7233c16d491589d6139c83c4913800a327a488d3510dba4e9a487c0492b89242e83c908109ce41f2421c8430385242613d94e491cf09ec47349078d524012473d5170385003600688e691b7003446d46ad801a1ab2341c00d0d0521be006886e86e300341b846ab801a1aaa1bac00d06e9003e006800e920b0034aec4609801a182207cc00d01f1240e00693ea8bbf00342ef45d7801a175a47fc00d2e3904ae006812a875300341d4455d801a157229ec00d0a7914ee006853a899b003426644c7801a131a0dcc00d0371168600685a08647003419142ab801a0aaa147c00d051d079e00681e683c700340f1408b801a022a02dc00d00b5008e006802280bf017c98948fd8b2a475247dc6fd271d23e62ac917891e315649f48fc6860b098418248ef866a42d2476c357002923ae13082e12b59239e2ba81e3230523969ab96c291c307442fd48dda676194c74f48db8192031c011812b2c7d236610f803f04310b2e16582c50649235e134941e8f1f01dc3c7426b8df209ac16b48d3894251a2468c33f2d61233e00580070289232e4f58fc713d122ee45d831e9137411c0a48f6a91070d4418c826b05fd0ea617483a88c9b144c3264235800608d20bac56102e921e60b69524835f189c0d7448f879a123a42bc3112b95214e17095e68f1f000c9ad45458ae615123a2c03d27191cfe2ce87448dbf002c39f437386920dca20ec569083906fe02181be8b670ba42d945778aee1b7a0dbc313036d18de21c86368bb319749a345d387e648ca2e5c0031c7916860b69274899b02a426643cf82d6214a155c35105550ea61a885a086370c6caa4433386225ab20ddc5f72c6506e617483a8836f0c841e741b584d61ada07fc75f0351007e26d92ff0b81006e25284d6801b226c0dc81bb001a006c19796a50ca6009c00f835d0029007e19796a5037206d411e88cf122206e40da832f047a026cb528653282e21e200dc00d11fd00563939626801b226c00681b9003e06d400d833302e600540db8965299220642e5879110c2532c41b86530d7209043c780b3122e0464af889530ae203fc8c1895f0e3625622e5c567037206d46c590c10136466c48b41b7836e0dbc42b87292bf50056393885700290cce199889b0bb2174c0db85cb06de489442b45cb913617642e581b9036a232c44148cf815e17642e5866691970cecb52823d015e199a464c3590649215e1a5885686671d74393889b067a0ccc8d38857034d0cce1ae833306ae23fa424c4db09590cce3ae81a8802b003400d801511ce21240594015837206d400a88e7067a08f200ac1b9036a0ccc11e80148fff04043ff48bb8f12206438d48a58d72229245bc07b07cd) (ReplayFast.packedGroup 6 0x6340a384690ea212fa361c5210a3626c2337c0a50156008a25fc521137111a60a3818d08d212fc27ac88513ad12fe19f87510daa499c32985250a36261c4e48743133226b42c184f488d3051c0c68469097d13d61b3836b0aae11fc36144698a36149427a833f24ce1b543af87270aea05ac4ad84a109aa11a422283830b3a22c2234c94f1292120433e855708d113d63af81870f3912fe25f88c50336259a25fc347030e13d223ac5750272079c0f1897c87cb14843ac89bc828f051c1f28475118e1d6445744758336051c4b6819b031a146c245855912b61bf49c7894f0ce611a68bc87ed10f90f962c387230ab205a41b5836d0fc2205c0c38121035223e43ac89ac828f122c2c285590b5a205c1b5836d0e461f8418091e905fa051a0c6c469031a0f942ac836d0b0a0dac39292a705fa013c180869527fd0f961f2875f0cde0f94234818d033623141a384f487cb11a40c6848b0b5e205c8f08975129d0636234866f07ca0634090875f12c1063609089c10242273c0c687eb124a0b8425f8961127a237c4da84a128d22304a1a890c831b048439081a902421c84460818d136a1dcc08287aa831b04844448721118215d4a2d81210aea0cc40c28347031a0484a73843f12fe01ec4cf84751349226631b88d09113048407d87211182164c3b989b5022a2494ab9893d068e22240c6c995031a2692444c34702420d9c17690e7070626944bf847513191dce2c981690e4a04843b988058ebe273a3b9c36d06d6157c91687729003163c4d2477386ce0db42af84c08eab262c4ce874312e511a633783e502421d543b9888508d21f763ac896088d31c8c2ac846912b620143ee44698eb21564391836d06d611a440088ae88d31d6437e8559271e19cc234894e910b1d644b344698b0611dc234487d86d20dac2c184608ee719bc3aa877313ad20161b6836b100305a42c392a68ee725b409089d30ab21c8c1b6836b0336231c3b981690b0e4a223fec4a90266042c93247f38e4e128436a95e124cd1dce090802113a51d563af875112d919be4468121112a1b1c23c866f12e91b1e44e87590d8b04840d5466f8fda16ba27ac9a908f2264a25fc55f097d11a61b4836b0d8e11821f2c66f0b021d540918129025a11a443a887f06a622143af88990e4615643ac82ed113a0f94373934f09ea0ca443e43e58b020db41b4965507ca1dcc180943089eb221417685590b561564391836706da0da41b58817103220743f091810fbe1cd435c84f52cba222227ac36706d23b2c3628eb088d311a4337875509ea04b42c087f30ffa25544a4880112ce1c8c2ac836706da0da41b585ab254e20743ef965d128e0e0c75848019292255419f92670cca23a23fec5810aae16ac40b91e106d20dac4998353090223a44a787fd08c202f4480867323ed1fce234866f0eaa13d43cec121035113d60968129024616041b3836b0662066c45e88a90aea13d40c287f3116a155c24085ab10321e7445187e703c608a49f084248fe715d419884f5030a0d241b683690fe616bc40b879d0ff6078cb2a84130dce228417582d72872034418c921c89eb160404d84f5116a02bc45147f388f222e23cec36d06d2205c3fd96550dce2284175944489eb0d9c1b58557090213d23aac66f06d20db42c084f70ee61cce40d80208cdf048444a81210e6619bc4604733824216344ac88050f3a467c06189a488d30484399846911822254390c1210cdf066c4b0446988d20d9c3378eb108d219bc2aa858b095e13841b487551d961c843f98daa8eab11a433785550b160da43aa87f38b560d9c1b68369102e20643fd87f509ee052426047559d960fbc6d5472180d65af4287466f8aaa162c392836d06d64a9a27ac721084d11a6399812106da0da41b584f5112a227443a85810fe61dc43738817271e47843fd867309ee048c46680bd08d2223227ac75509ea19bc463812113a616042af836d06d212fc3f98771125a1b9c40b87fb09ee048c096894306a60ba49a7466f8abe04841b683690cde23042c084bf0ee2229c40b87fb09ee048c09685b311511fce1b683692caa47643b8466f833619ba3d5c7eb124919be2af84bf12321fac2c087ab0cdd1fae09080048f570db41b488170ff613dc091812d0b6624ca27ac12106da0da41b589cf13ae23142c0866f102e47843fd84f709ea048c37388cd271e02f4339846913511d563a888c7033625b2399c12106da0dac0b4858d025225643d588050ee61e744b1818b06061fcc2aa89d312c21d544e741218e6604844dd473382421fac399836d06d21d6c4e48987033e231c2c681290a3a13dc40087df130211d44d643e586da0da44c2412187ca1fac399836d06d222fc4a3895b110a162c0ce88af068e04a428e81211bb122fe1f2896f068e25741f288bf0fd61ccc094818b0f2e1dcc4ac81a1134d25761f287eb12b922fe3f5858b0b26224c3eec19b117d0f964df875f0e66067c1f28567130623141a389a287cb059c39287eb0e660d9c1b6836906d6270c45f88b10b1601ec28e87b311721f7423a83e493871c943f5836d06d6164c3d98795068e4e746ec89a0937f1fac4ad858b0e66251c0b3872506da0dac3ae89670ace1ecc3ee851d091226023f5c7630fd626ee3ab896c8fd71d8c4a787630b1e25d433e89af0fd6034c3f787751266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33342d28d14912756bc68a48918cc2196c02d488d85ce0714131933706165024aa082290216008a444c751105121fe1a8942890d346dc137408f961a475c04742b3856621a243ec32b0ace195ca6d92ec90bb195c5fb482984ca0c6c3b18d2690171234a4d48098e56490a141c2832e05048609088088f9b04843e647eb8242202a3f2c22902550c6e18d876304c91f8632b951a8b4357b44b487ef05f658aa18dc31b0346099418d8a5f188e34541ab85990b42342c5f287e1013602b40538d8b0f0e218c3ab8d292b5e3334095819911b62dba3f0c2650636297c62387571a522f941138d150ace2dbc8ce8c9521821e1c43195af2352333437382ef0ed916862b38b0d0142195c3c687e926d6345218dc26503420c6a259c6570ac64dac3f287e910c6217441493f8884b48d4075436b87fe18b49e1431b84ca0c6c5788d1501a61d5c694431b833a09961328d2510021fac132836b1a2a160c23c8c4717ca089c47c88171032218c3f3918110fe34a418d8c95065221f218dc5830ab21c8c18d8d0b0cae5c4c20691a30e62109417e809b0fc24dec2598d1c86370d5c39494f3044e0cec0b6942d11de0c942cf80af292615e497d94ef27820c6c26382450826104446686630bde01cc2d0487f844e160c9fc82fb10fb3a7cb8986532676342a402d4ef066e098c17494112af61b7c2ef84c72b0920061328d268fd706ac132c2651ae60dac3f58801069a05b42b3832b000a303465c832f044e43043c888610e6e194c8d287cb047e011419281bd04be56b41708b9b19da236c6db480183362a123f5cc7304cb1d6443e880106d6066c2458265065e1fac8d7881910091fae48b8227065e15641a6816d151229dc51e85850cfa45e419497131d3e222c40b8a6f0ca6293c43191a50f960bb48d480a7015a0c94373812b04d21fac16c42658ab20d3450a8c11091656c42c2880508ae2fdc4988819180a194c3c49181063e362c6c788371786026c07d86b9065a0bcc390958f053a2f541c8831904ca222c339883090fb1d64400836b10fa066c43f488586525c4a43fc48b0ab221fc5448cbd0cf6201243fc5850b5a20643c48a2b063e309243ec48b03360bcc1968a2b1762201440c88758f1246047078d8b29f6532a402c55911f216b42c28d6490031d641b58c750336122c6bb8585181e2a1c2ad85ad10321e2418f891719750dae1b581a88fdb25c439a47eb83ea008a3eed1af10311dce1318e0e8cef02bc8e6436b8cee0dac3ac8d748cef0dac0d287eb0ee61f743ac85870ab2122c2d68c11102e45fc3688cf1173a089c245858705d636dc02b80bd197a19dc194865711ba354a3f5c36b0eb231da3eec759163d1dce3ac8d7686d70dac58d80d31ac10dae1b581a50fd6089c1a587730fda482c40b87dc8fdb089c2c287dd091620648c087ed0652245c56b47eda5da237458247eb98ea2b1c3ee881722fe1d3463247dd8ab216143d5c48b0b590dae6068773156615645d88585091616b440b917f2a320dac5ea4773963a034c6b147558dce1b1e01696d106e51b16191938e8d870cd40e282631165169611396031b6e19cc05e95ec89eb476c1dc43e5858a0db6079836c874303cc0cb885706db01cc0a2436b85da570a1b4c2270f910d9e0c381a483f71e544338e152b2a1b9c091802c828f18b42d24121828e04840b986c4824307ec09081470ebe13d41b383e50eb2146c29289c9130e12841b489990e861ce4abf43698ebe0e8427a43678eb20d9c0a3875f09ea07ec4b589bc86cf1d7c27a8121028e156c1b6836b0e46059c95383a1095e0d9c1b4848b0b5e206440e91810fbe20dcb2e86b90242160c2c0875513410e861d0814689eb07ec27a44bf8c060e4a1f2c1fb07ca04820fdc121028e156c1b6836b0e4a059c2c292a70a4a148436387912182517440c871b097e1dcc1a383450f5607ec45e86c3124224ec09d87c38e0a00b20fdc1470242156c363879105f605e404d817701f612fc2c2836d06d6517440c85ad08d61c940b387c310be1d7cadd87dd0e4224a40fd891c8fbb051c090855b0d8e1e4417d8179068a16141b6836b28ba20642d681670e4a1f0c42f893f03f624e23d5c97712f622c446989368ee70db41b58121028e517443385850e8e156c392816710321c6c25f85ad0f86217c34994cb0ee61d7c4e24773828e04842ad816706da0dac363879121821c942c292a70a421dcc4b285250eaa267436e891e8f3b1b743a14773824216140a3836d06d6517440c8e80897f04842c281470ab60db41b5945d103216b43928167254e1b1c3c884bf0e364304292895b1232251c36e874309022522390c6dd0a3d1b1e0a381210ab6059c1b6836b0e4a161429945a5a3aa496c03888cc88d31c0437b805a824304844b08121028e11a42b3880488d304841b5836d0b4a274c392814702ce1b1c3f08787028e048400284688d8f04842d2880113a5169609087dc88d3430449241478242051c44a8961033623043ac89d301a626920c6c59d03ce06620a3c1470d8e051c4468147031a146c449852111221284234887528d226bc43f4469828e0d1c44684791319051e0c68469028e148439085a50ee622f41a3898e8ee7066c25f47218a42161439284bf033622f40b489350f2a1d344ce44bf8a4225520a3c469031a051c29089bc828f) (ReplayFast.packedGroup 6 0x1284283807502d61ca42ba85511c660cec3a8828b021a078c0f088a10826464c121428b867625bc0c241c381161d440e14285a23a433c7ba881f21c90a0e7ee8f9101ae408a0e1c5a30352022c37e859b06764e3c0e18283017604e485f85070a6e06140c885a3092e25ea141c9770a19070e04586fd0e7e4e3c1ad859b0e520cec0b585a30d9602ec09d892511020a14a498185091614e40c8893703864eac1c683ed05061c7c14586e50d5e49cc9ae428b9b0a1a0c93142838c520cec0b5828305f223bc9ae85450d110a0e3148d850d060a0a0e1c6fd271e18a427e813b07761cfc1ad859b0e52070c38e871707ea2614353897d12fe260406b8fdb1fba3f3c3eb8fb8838700941dd8409007e01fc01788e5048219249918667044e17842e385fd064a09bc13881c30f4a1e84914883312124c0414590611ffa4542145c4b505152426867970b222d0a2e8a9911512124162142c08b0dfa4e3c2cd835b0b461b2c4408629124a04e405d873f0e520cec0b589470516116c91c804b26221c7c142970285171bf439f938f06b61ca414586430c7e0fd44c285d51b0a199c48782408517102401e81e1023e0a34192828b0e3d251e2d1808b0d96249405d83bb0dfa1cfc20c8947070e064401e804908121c74245959f005e37b4872815b1ee9220609d80bb0e7e0cec0b58507269a14dc0c28191126e04444404925827602ec37e873f271e0d6c2cd8729067605ac24a85792926251ca77888109fa18a44a785510d1210c499c4881ac76249413789668d971bf439f938f06b6166c19d89710a16143446684a70c520eb445081850d9612544408985009623744b04985881218fc48f86830456090a440c8a106761f5401e889f03c223740e2924e8d970cec4b881850a16129c286888112d21b2a4c1d15b22b2416c88b84bd0be21aa447349819f1e3dd47c887d71e8d25fe7b480d71f9125f67f4902120165c24807497ba7120c524bbd38f277e23324bacf891f1a1a447c54973a64208723f8c2e90fe125c629b912e92df02ec0d4496d8b0a22124b5c31924c125a6331865d00b5250e4a1802292cf53e448f49658392016c32e933a92c7089c11e4881a926042ca77833b02d601c444081e1285922be36b83b8910353bca4980af0af20cec0b580710bbe0784209893f048a198c32e805b0756000424b865b889a2de4228408b8b4606a404587fd1102028c0548023115e06043b28d852d72198432d889108d20ebc286496187364eac2fc85ff2801256638587130539252e19d816b0db60a2ca7c8666927f000caa34881811622bc2d181a911021d9244cc41508d122062bd96b90cb619842348d851122170408886d70e4e1ff42ce816b1132512c1d786230bbe078438f8881243922be02c85a3035202ec0c98139011622bc2e049378272079c0f0921c8177028c49b408b8b4606a44a580bb015e524c045893f0ec9022e05d85a301161d924a5c959017524e624384791a6d227e29b84a9113d249691c803d0809247e31c863f00b5247629285211a7523761ab894a91672374658452f820a14ba05dc0bb00b11b4e25091928a8b09bca7c40bb8b4606a4459833b0af6061405180a903ce16742a28939123e226403886d30176066244cc50d2c761c2c380891c8da7028c05481e70af61c9c2ce816b075e01c40cc83130da61c2c44c84fa8da7512c499889111a219443698e0c921b0eb41ff88b58e221432459c8b30b4606a419d8925127224341ab88b4927315ec393859d02d60064254873f0aa21c2c20b865b11a124362d181a90b3a22cc19d8925121a0664189894c924b591449c9266916705ec2d181a9026604e4459891f124a064424a8314927701542a848b38b4606a40c88193027204cc09d857b0e4e167419d816b094238cc2a881e1002a584413786af0a0e173c46884d5116624ea486c8b92c3624324aec5590aaa31ba4adc431062925660b585a3035216742bc84a1129e02bc7199493021a251c4aad64512ae18b44a4494fa8ce17624a4c4a10bae11a41c796f2928f04e40c881e71287078473146cb8b3a1b2a49fc3b90cca167438586cb8e7e142c91c95068117524c0d4808b11720ee433280af0af20cec0b5813b0266064c30a891f247253e4492944728de1b2c3698405127b0eac02d408b87721c9ca4985790b3a05ac2508e330aa2104c20881e703c6022c1d789569277014c18a49398cc2196c23449378152079a49ac5490a0d24ce253850a925b089c19d816b129a469411e8185046a14dc28587050d6523be11388ee925348049df91ba924b02a4490c03d0b81247e08f80230146170248ec89111a1246645c890da6fa047a480c2ef042d23c6385873e8d6f129c35b48ef86765482450c0a3114123a6134801491bf15642ab8d5891bb33a46af87d31ad5231e035850c918b160c23688f091830eb428447d385c21f4a45fc6e50bfa4aca45ec6e72a7d22e60098007023d22d60b58227129a03bc00a48b388621252458c8290ebe228a457c16b0bbe534c114801491531234453c3830801164606185910e9a19f490348a390521d742d2436d86da094a450c0a9004522761bb8428912b2334449d585025516962d28be4911304140b046b18d6212b607a84ac8b4b34940d588891a52514c6238b6f10520da4685891b102e218c8f08d0b1126)) (q (ReplayFast.packedGroup 6 0x21a42508976819f06ec04580cb0b4625b43ac80cf0e22190431d88ed094e06940c892da819f033c0d2496f82de487a4b6c1bb0116032c2d18965892e237e18a8779815a029c0d2835d031915f63bc81a48377022c3af80cb065e06ec32088df042615f4b278957a79609022bec1bb11be3acc109863b0c821c5c04585a30ebe032c17b8001065e52b40d2835d0b3a54dc0cc81392712020c26d829f007615f44c5824112971544496c64b0ccd24360e294cd233924260d281912c89237e2d1808b01961d7c17b849903761c5c320863b11be1c440d281912636143246fc001065e0c54a5681a506ba204c2ce9537033247f410b81c5038e1344338898b0166136c04a94e28377022c2d180cb0375231626f92b90a1906ee0d282f7069a06ec2509469118a06444ab964500e2137ca9a9171043d23162ce8199027221a410f9171043121a62ce8f612402141a0ddc1bb019e1fbe03292f6819f0cbc17b834d032216740b69227043e01bc067920104521f0e2849353133906ee1a6859d05ee1d7ca9b819902721de4041803b038e0904aaf81bb1ff11de61a6859d033254dc17b875f244e02d410f81c909be3d844bb40cb81161d7c065460186960cbc95a81970c0246dc8da88f5035918560ab80dd1fd118061a582272afa4ad4232c01310d10fc682c8f870292423a088c3890809032e04587590b46032c48b8d8505e61a2c088819b015e524ca7785d901a2042ca69854529ee11a402d8465092e0fc418a4465875e247cb69850c87e30ebc033850c8223122c06595651a9e022c48b87590336044404d898d132a25b409187c28223022c3ac819b0196245c2d184950d1603441ae848b2aca353c179832f07e20c5408887050e2225b44c3852115890446044956529e211940c281110faa1d141cd890c88cb56a429b853512e2141c03392f9027e4c344bd443d82aa3faa1f8c1c5233a0904185894b29990b8e11e8d7d0503090c300823c819705ac0458759065e0b8c0cd80af0af2524c1ae836301f6032c11391cd047a194c32e8663037a000c024823527ea11a412f80ef129a12841f8886d1b6e2024a1b9439017a48644b286730246154430f857f0e3e1ae4269844d08d60a04b028779031214b42ac8799281e35aa140c43d0a5a15645928b1115b64f7423282fb0fde1edc140443d8b5a20643db91810e622c9456d91e905f60a021f8c0490c2a46dc9e040cb81160b8c1b1835d2926066c19785a301a20fc40658e33021a24242a2931900ee4d4a065c70501a2524c21e8049007a012c4bd80cb092e2314321897c918b101411092f8887b047c48495e487e30b8c04587590d1617640cd80d106c60d74a498579015e05ac19785a307e238cc08688c90a8a11b42a096150cc6261418a8497087a1d0c1d6871708090fc604587590d1617641f887010dee11a44b48241039225fa1f8c8b923f203442d1944b0a1a137c462849707e20fcc10f897e918b1134228831500960fbca05479b901225a2171c08b118a0d2c113896f02d61d64197836305c615d4719879b0e0a2024436892d256a065c1b891b50e5a06b2436c1f5027a4c623cdc48b0c2a19cc4c7858711be0d1ca1791e910da15642ab879b0da2338246fc5870916267c40b88df0b59267e8bf91e1133d263e4d09669131d18561a5822702d60cbc1b78ebb047a090c0c28ecd046a1854a15871e93432c2c5928add16261b2e2c1888485c7168c24a848b01161b2c382834b044e0cbc1719245129a24b49c8813d110d24b611380cd2546002411e824327ea18043338649286d1b2e6a7848b01160d2c1138759125a19cc36585870b5a205c8bf91e12416267e3688ce919c6030caf646cb9a9e263c365492d8696089c19792b51d761e9c922892d129a5372171c22702d60cbc1a588091b6e4ad40cb82e303ea05ec450934b026a221a4cec5492c160c924c7c58523d2222c17d8ae32e262b9a462c8c51c66022c4b7875906ba0d8c24580d11246263c4b68705132a048c16b93192896143418c826924020eb44ccc023114248724cac5870b5a205c8bf87792b2a030c635498f8ab2155c62f496d8b0e16b440b917f0da230f47468c3292472b345658abb12da2b02462c08b0eb225bc4918d4f131e14844628e8d18d214bc61048c598c231ac63e88c51855264e1f88506931f2b2c2978aba931b2b345658ac109662b0a4c5c4a72c1653e402d4987a29e1a648a54923924631bc62c888518452616009806700d614344c0c4690d6653e2463c08300ce231a4bfcb47167e14bc5a5497da5f218940fe9352819702a4065831492f71c1404c9319047a04f409a88a092ef58f438f496f8336022a4b3c3e307ae3dd24a7c4a124052526ad88d2e928f2d1443849438236221a49bc3ff0082101a492c5372615242609e81350a8923b602d868b0bb118863168621080d1ce6087957e88db1284283807525dd118e2c1840d08da118a2a9c7430e72560a271c5530b3a05b4b3f968109421d0c4a788c909c6175a464c7011291220611388ec903f011495547d79a22326cac38a648f4b1c449a646cb96322b742978b248d4f0104861468382de55da2f0c4a712d1110622085508117022cb3645459286029c01145398e52089c46443f58b0657b2145c243048201240f041c380da47e2045c08b0b46070c1fb86fd0b36) (q (ReplayFast.packedGroup 6 0x1e3e763878e8473082411c46ab86a21aaa298c3450a6119fe301867e8ddf0cac377486f8c9221ba266c51b261d08ee11d84cc90630d5c418460587ae18124c2c10317c526060818c9292ff195c60b497d9b0a1b6c02d497b882a5b024bbc08b175125c609c90be83bb077402480450b81248601d892092db1c4c286496584324d8410f49618e26142a4abc03f12ad256e0e2922712ae0864034860b014624324abc03d0616537a4a1c041073524a6450817b283d242632182208c671c0431948ed89a2397411f42e3a92602bc17148df9f5a038c79a48d786922022463d25d2d55227e286850725c6128444f48c595f223145804371832e07d41b848c59b964fe2271c227065e138a45fc1591e8d22de0fa819689771ca425d40c18ab60302459c5f72b7d21ce58596ef19c521a60a7908e90b7402c06e8f688eff16bc3bf80ea903f149445b47ef8336034226bc4a109ae1adc04147c39ab2561c6614779a186494439e44d7808200f426b46b780ce01ac9f746b3914205ec328c13511ad180638584d884d74b8c409826a8bc3072410d44e3a39a207c11f44df8032002cb0d818c88833e1c0718fd284d757dc09f42518e5625a43e5423389723d1a0fcc0412da907469bf8506819701bc032821e8117032c2d1808b0349063e113832f27ee4732067c0030169022e045818f0696245c11380cf0eb20cbc2ce81d103f206441198251015a131c254873f2bfa51a4380947712d246d44394251844e0cbc8e682810cba11a4286850b07561782119c08b031e07440fc8363017a032c3af80cf09c60d2c48b82270eb20cbc321823300f201fc26388db0e7e57f4385870112d21d0c8e6809b091603ac3be881d0b5a45e42c288b2846746e4113821f044209440f681c710621764afe805a83f3063c0e880c70192022c113875f01960cbc0fc94d5239a0a0411e8667261a1924102836e83f307440c7808b0b4612542458363032207e411992eb110d08ce2458917044e0cbc8e6823d27ea012444341f983a2063c04580cf044e032406385a3092a122c1b1819106960cbc32191cb016a000c917896f110d07462ce816d0116063c1a589170eb20cbc95a81972a6e06643158133236e1f0c342418f83a203440e8818f2baa555c0e8808b0eb21a2c065875f031e168c0fc85d9105e25542458b4b13de115c5a341f983a25754b0d80cb0116033c1a6816d031e168c24a848b06c606440fc87111212250a0fcc0cb2baa4aacb0d808b065e168c2038409075a4be44b081e1263224241c4823d130224fc44341d5906e1cc432b8a7483a3032c2d181a5031e022c19780cb0eb21a2c0ea85d90832074406783bb0ebe16741a68363033204e43ea934b271a4c34ac18041047a0904185866308d208cc4bb83f303f108ce38b86390d6d07e61a1848b005e37b482841d583a2063c067808b0196168c24a81a50ebe0cbc2ce834d06c6066409c938d26964c340208957048218fc2fe83ff0a0a1c7a0e8c08b03f2063c06780cb0b46180446f81a50eb21a2c2ec832f02da16741a68363033204cc09c8545070e02b479c823304d607440ea84411302264a220c4050756141438f85d70a422d1a135c23d04820c844ad84408467129c27e891f080907e604585a3092a0d741b1831509161d64345818f019e1d7c065832f0c0252b40d288ed03f216741358233047601140c680950ca21de4ae382859b0a247a135c48b2d7e1a2c1dd802f0a4241bc142840708021c4431f826b0a0e12841cd4285862a138428284df0e2e0fb4142885a89bf10243bc871f0c6e17fc33393f10e5a4932135c047071a255a0c7c08b05ee033c3af80cb065e168c26f882f0d6601f40c78705069200b444b931904d6242410288be831f168c045875f0d6601fc03e832f05ee20bc32188c5043207140e4818f01a2586c2ce834d03c226044ce850a8d670bdc4178643244e087c110806f039223143828349112e09ac48486e489bf033c321808b05ee1d7c065832f0b46180426f807d00fe1acca99820523fa231438f85cf0b86173495685452a2a03b4ac186e48d67022c06785a30196137c03f807d0c02190c17b8219000607140e4818f034a0cbc2ce834d033204cc4c081e1276e1c7a2bec5c31ff1137e300864305ee087c26f857c8c0354dc0d2457d8c8610142038495070615f2067c08b0fde0d2c48b80cf0002032c19785a30d66245c1138759065e065ca5688ed059618023f7c5a3092e1fba417c19103491fbe43487ef019e20bc24580890196022c3ac85a3034a0644345961b2baa17644aa894290d30d8c045482f819e022c06585a3011225943f7c0cf0112022c3af80cb0eb2168c24c848b0fde14944c447ef93ee2ddc5c1808f170106ee18c82292d05033e04580cb065e168c067891706961acc0dd47c384de23d2359c227295a06942ce819112521f0a357c6af0d661c7a0ddc19703d6089c6db82f70696245c000875f065e52b40d288ed064a26742ce9611026609bc35785070b8e175438f9223041a20fc46f8864819f033c3f781ba8ef320bc34a869f22ad06ee06781bb01160cbc3bc87170e2218ec10986b7015a231a35bc241047a25a418c86b68ef3033c0dd808b0196168c3bc875f10d223b60d2835d2aa921a617b832f00ce4e2404181c72bd6086411e86631ec20c2c0d2859d2402) (ReplayFast.packedGroup 6 0x11fe96095e5023d0dce4b7811e850f0c045b541bbacda04c60608131037622c4143819b0ebe155c28d8581090216a440c9181157225fc37882fb0e6e305a143c0c1037622c428d8287122e0dcc0cd855712890dce48b82f301820cc40b5834904c6066ca7b94f9051e00b41b98073259a05044c98b4c850f066c28d85570b0216ac143881923021d7c4cf899c850f066c3af85570b02146c2d588192302205c8bf899d233e02f414389871856221463e428796b622145d141bb818206ec1438a1b11621c6c40c87890ebe1f320ddc4810aae263c2c0851b0b5220643c481bb122e28c49da8b0d02061d7c1798ba31ae21b7442041bb90321e243af81bb11c62a3a0ddcb0d0f8504c6098875f03750b5637688028377066c0dd80c11162155c2c2851b0b56205c4318dfd132a0cc40b58aa706920bb4551847f04c623d41d494112b360a6c14a822d0c1607d416a828f039a2a4223fcab7110a2a920ddc19b018222c42ab85850a3616ac40b88631bfa26540dd891708fe2b9c4428ace88ff245c24085570b0a0304458851b0b56205c8f088631032265423f8301162111fe2ab8585018222c428d85ab1032460440b8863132a4bb444282fb0e8e19ccb018a948377030445885570b0a146c2d5881710c637f44ca8abd018222c42ab85850a3616ac40c9181132a0cc40b5834905da2b2c491865704c61cc4a7c94f70d720a3c36f802d1cfa0dca098c75f090226f42ab85850a3616ac40b88631032478409881bb060228420ddc5570b0a146c2d5881710c637f440c8789014227049da808f02ea03ec5ec8721181104c63af847f137a161428d85570b4e205c4318dfd026206ec2718a53122e270a271c5850aae169c40b886323c22064047891709c506ee50f808f187504c62c289bd0a36155c2d3881723c2218c40c813105ca06ec271830114f5138e2c285570602221451c404585ca089c197834d02da1f2c8e684e3047e0c9440995f9130e011498683a10232125444341bb8b0a155c04787bb060232ba098c9bd0a3642ac4cc8131134228ba098c2ed065e0d340b6826329ee53e41478667245604dc09887cb266e06ec9cd81e09343161428d85570b4e20648c089a0933316142ab85a710321e2405093b5011e05d407d89990e4231ba4e1c08f0f763222121c24304820c6411481c702560b5a4dec0c11161243661b86d1158d21060e2890d10820a7a4d9c2e90dae53dcacd828f02564d3a4d8c301199126be62183018e4a103433e91a927f2118427683010f6526561a386f083af20643c4881722fe1b44aca89b319dd04d6382835102d60cdc17486ab04c636144da886d11ea016c09a83a92ace075c011829b045a0a52379c67d2a05030637980c101162f7a4a9c67d1a0d22268608c8e8de71d6404580c117fa2224060819b0916161437985ad10321e2440b8863011619d45f987f12b5e2f3a444c8890eb2022c0608bfc9113022c0608aad0182022c0698bf28d7b279c8608ad48ceb1af450743f599a6348c64d82e111110306060867524b219cc3a887590116155c5f48be10cae45e440b881923c21f9c1fa80d923451b2e6688cc90d9631fa060c48b132a254c060401d827600724a9c19b01162fac48d881710c647844a989a9937a2f2a4a9d537135e2f82060c0c110af168c28ac75f035510a64a982490a29030606085a30eca066c4ca40c1811603045f48a0b011e2faa060c08b132a061c2ab86751352161448d88190f121f9c4e18857138a28644d880a101824ed42148c0901f60ddca3049c59236205c431808b011e2824ad78a1090af246c40b88630116195c5ec95af10ad270e48d88190f12205c43185850116155c09d87f111ee27b44e0cb0d136123de17588f6937b56bc5f049958ed211fc4ca808b1572022c554808b0aae16142d6881710c61d7c55b971305f64fe455749958916168c4ca81a90cea022c2ab8587137a16b24cac6750b4606a42ab85870b5a205c8bf874d0116155c2c385ad102e218c70a86e722fe565409186d117a226d44ca88850ebe30024dfc1e9043926be33e89ae937b205c8bf85870da2155c4d3834b102e47848bf8c03018657b40c4867302462cf417581e929b2380242bc6571801106e0f4943905aa048c20d885693770d4494a49b99a32221464849b585d245224d3c9a717b526564ca8bc8936343045e349af817a0fd24d6d1e12bd9269e7468bd0932b3a345df48e3910a290a172c2e500ad211e341802286cb16141b287408f9b362c60b46758cea022c5d546f38ebe5a0235ed0c1177919e660f90c1144919d6245808b132a155c4bb84e1176a238cad88657140a1d645db858512365c4c442881710320bec5d2917f230236fc8f49565250a1aa433a8679175e1af43e688470de654644d349a98eb2022c60b8ab92b62066c50d49a783362a8a4d2c1751811268e2c18585162526864af88851439267e2c385572dde33dc4428c8a933b2c94af98adc933321ec61441fd8c5607f24cac75f12ed251661e96ef15990b8e19d82e28ef3012c3bc481f890e207a446c1e113311f8619d888c8ac7158c3f0493f867225122eec5950bb90a5614a893e926b150c49a496b866a25aa4c9c33528291dc6289877086371cbc18d49538692254a46ac51711a9263e04588b0931b0fbc94d498b80ca4d2a4c3c2271b6d)))) (q (q (ReplayFast.packedGroup 6 0x14ae113835111d1138eb5084e510ed1266314920104ad0c16204862308010876194830483af05ac19d853882c700543a8813103aa343c09881d517be04c400a852b0cea168c06082650a3607540eb8cc7025a138c2ac83f510361e145b4816305ea0cdc0e2848b0d7a23349f688cf2a2a008ca9e8073043a190c24c898919f11af62458b69038a15641fa881b0f0a20643fa851b0b4602f435e80fb022a057c684807b092a12742608ded005d1af60e282f50ab20fd440c91810fea146c27886b90dba4a1468486532c5e498c04d877e82c70bd40b196ab00f233e4321922717bd19d600a84f78ea203040eb852b0262075464788b1198e04b417088b10a3616042d18d0f2cce19d419483f50aea205c40c881b0ff646043c2873502c65aac0b086b916d201e467c80fb0c86136424d84f7073a125420346a58b4619e63ac81aa8be717cc47346759a16343c64788d51a1114ae0ea84e30cea075a271c1d523550dc60fe8a37020a29b20fec1010206328a0ebd66d03ab1d6400ac015026234443af80c1026200546a981d719c6146c6ac855910e6066c6ac855907ea20648c08bfd0f1204b428d8a7503aa363c6c594cb03fa1ae407d809b0ca632aca108b8a83af1d7c0608131002a354c6ac855907ea20643c4918117fa075c585819b14ea07546c790c10d7203ec28f8caa83af0cbc2ac83f51032460440b917f0a3604a46ec944905f6318405e87370ca646bc3e5837114e900560eb8015026203044518cc7008b146c2c283450dda0b542958dc2802b075c00a84e3008a19d60988c4117be1cc45b4404582622bac09489532a05005627181d7008a04c433a8679002a2f7a33cc1310cf20fd440c87890d4919d633a86798ab6296233ac99515d5138e0eb81310182342a0ebc75f008b0114b33804503ae5a02022c5a30eca01140ebc19b03ad0116060813103ae20a41fa881710c637f440c80451a1e331c3c4816d14b21a946208bdf04c6464419a800309c513be35c81ba808b0304098882907ea205c4318dfd103246043c48045149233846c594cb01362f3c32991cd1861011609880c103ae20a41fa88190f12011453990c117f632a41728c5e808b04c41fa881902da16141768045065a155c50781b91449011609887890182168c33a832f091619e402291af0ca628dc1948e9e83af04c406081d70ab259a46a881292a0619f46a341d78262075c4de899515d6265409883f5102e218c5608b09155a089c19d8dfd15c60d440b5858501820b9456a848b06523a7c32987cb06e20c94134936711ee2a6a0ebd6810262075c277899507ea2c2440b881910c61e246fe86bd15c62ab419a855683af5a042c28131018229bc6a88b050656251c6a58d0b0daa1dcc8608d8f194a03ec0a6872103ae540c34d85ac8ee716143c387890f22218c40c8861285e56f42d646d58656013c42e95c118b50b566fe812d05a91b2e14a86c1845a008a352c88914b1155e174877289df29d44ca89e6890304b40948ade88c704b4376919688bf1b04b1b41bb866a05b41a982e904c65044acd829b29f253dc14a828f03750ac609682b088ab37543fc41fd85c21ffa0c1c7290dfe1f842d9818303fa4e3a1fac5810ef50bf64b7802284770d6c23141318262030411d83f51146146c3a884810b4619b424a8be90cae453211dc1310ea2168c09886d5131e160428d8557090216a440b91e10ff60fd41ad816d0e52030424a966d067613bc17e82270a721a945b9845f0d9653cc22a82f51b364674320823a88bf146c772845e8d4b030409886d50aae263c28d84810b0216a41fa85a3102e47843fd966d067605b424a84ef05fa14e41ad87290e46117c33986cb29e6115436d86a5081a57b423080bd119a54f43a588cd0246263c2c0859f0e521eec27c828309360f3a352c557131e146c24085810b52207441d86570d4a2dac31a82f512b51b2e339833b02da14e4113898f0b020d6c06089b92bda02f4231c36d1199117e28d85810aae4e3ca7f914f0dce051c388870b1dc244c436587c3081a117c953901b08c6064484747c399924b1c09694a1232e344a365c51b0d96592c096908e85fb155c28d84810b0216a440c91810fce310c625840d2e26158caf9872305fa026c60d92a726f6127462244ef8aae263c28d84810b0216a440c881723c259b43f3816d0e521bfc9c7867309de464439889b9081a11848a987bb0e462dca3ddc58109da3b8495344ef9886312c20695ed01b2158a231c12309de233405e84628dab0fd48d544e3a3021e24a4143f58eb204c219cc26305ce071414c956b213d0c0647784c7130d0a1e19a8227118621e200ac26306a605b400a8229066a53e44d941bb8fca48aa098c131050e016418081bb17d615ec0b583390dae5ae45ba81c505ea5adca66942d112218ec4ad4301826203044519453050e01642ab851b090216a440d878510321f9c3c487d707ea0c045f543f5867e326c669812d05c20fd40b092670daa03ec32985c109b6026c44e4301a35631343988b74850f0a1c06081311146514c48d881710c6478440c84810aae0c045f04287818204c445194530aae246c40b88631bfa20648f08481136204c406088a328a6155c0dd891b102e47844318819090246ac27182870e6323bc46d898689c7246c40c881723c2218c2408557135d) (ReplayFast.packedGroup 6 0xc6432285bf288e244442e8298811b55f436083192b3501762d18271002e22c418181ab05e60cb41ab816d12ee190c02e80c70192033c03f84c70bf61cfc47a870b2aba11a202ec9770c8622c42d18271002e0c0c0d582f30b3a0d5c0b6955502660174385850509fe023403f818d023608b4a89829e811b02d42028407000610ec9d1405d916209c400b83572aaa04cc4bb864307760c0c2d181ab0ebe0bcc1968d85131e53c438f897f00fe063408d808d045a107ca2c82530136081402e85d3091603122e9c48b0e35017603c871f0d720eec1388017060616744c78419030e11ac2e983f90a0e126c02e80c58a4259fc06285ad22f216146af40c590321e245098d8b18110176377877f00ba03142d78819102e218c3c9845d0d6a56bc50d497f86ae05b405a863d0006483c1ed49779162168c1388017060606ac3af898f12e7122c4b5c9ed166a115c59d46c18d8255f2486c22f04b1238e84784f3226117b6a7785ec886715e41bf953d030a03d421948cf85ce56aa326d0bb0c9a095a43ac8190f12205c4318d8b17b237f460b423b8632098c11d484390861a5434c9166908745bc34f91688617072cacc830a9047449c27990848ffb54ac5e9463d83da18f410f42f185e227b202bc057065a0d5c0cd88cf2b3a0db618c836c85e3383c59d40cf85e20cb406785ee8f7f104c0c647938b0616bc40c878923a626922f7c0c9018e0d5c0b682210bde087a38dd153005e452c82c860d006a17a442146efa21237b485b46b5941251745ed45ef8492072c2f7464d84a646dc8da8629036d19162f2956e8b5353341294557808211320a3c075028d107e1168e6286731284ac8430386ae1ff4a7784c72b0a0632132c5c70b861c22121c7bf1eb507ee5738045164904c620c813083ab0754ab285590ab627aa0eac5590aaa2c5a085c5590aaa3572016c51b0059026624e81290a4215542c3816908ee16a4322881710320c0c8bf87fb0f6619348cf4017802e090c0c18abb0eb230ac0858c290ab20262085c75f048502667468c20805b1e4caef40178306090c3af87590132005c08585210a4a146c0ea875f002e00b419685a3131e09945db833911c607ec2ab8a048673148429288ab0f2a2ebc36e85710dde1d0c511410b805a15642c385ab2dde042c61e8823132a263a085c819102e0bcc196834904c6155c9e38a30805b31f4517855b0d69005e0ea875f0b46005c016851b0a4209944c79565175d00b62ac8587065a16acb7788190fea00b44c792fb132a31c461e8339169900b62c385590b56205c8bf8bb7068e370caca86e7024600b45d340178b0e1d7c1798c7d002e205c438871b18de559463a4017a2fe22ac61d8349002d02663ac8acd0b0a07543af8acb0ab20cb404c89df128e2b142b8810b22f22b0a085c585128e2b1440b881922fe155c377890d008a2af204cc2f3065a05ac2458aa3131e4beca4980af008a2b1407d810b157a13341a482630d7253dc14d94f9046a0a54147828b083e0262411c5592dde2e9a3c9c79310451ad67468c68848746ac0c1c875030604c460f418390ea122c0c1834d0d6a30ac2c2896b185215642d68ba510322074197819b131e1e243ef8a1d0a365bf4022893123a6363c6c58c231832194c35c80fb01360bb494e958f183a0ddc03d83e9167e1a441b286e7048525ae3af818290eb060c35a801503361d7c179832d12d6263c28d802110321fd44b9855b10ea31f40228c3b03762d2c36e833918dd25ce5188a2f008a156450f81bb13de1b7419c8a2892d7168c4b9851b0a4a148413287f1140a156c4b59179175e1e746274973940a008440c8bb50aae25ae40b8863176e2e9cad78bac8d6b1d640c1cc1b030604c462041838d6a25dc451851b0916168c2d781ab10361e1440b87fb1146146c2458ba9292602bc97d818301f6311461684cd025a1ae40b08b4105be427c0e2897312d51ad66268015091625dc451851b008a16bc616881905d21ad45108ba9115e53f462546b5891625dc451851b0b5e20643fa8045185a0cdc7118c450aaa2ea419c8b4084df1ad41374979873e59720a3c14720824e3a371c1cd0dc525ce28d82a5105604b46dd815f0dce01e44b9938e8fd7263c5d4464d88ba19322d3c4771a25146628c85a6893f0644838440f982e251c60541218fd6048424f840f254d259e36e81ba845308a4731495b8dba254e252810f26d9251601d92d092472a3c47c8a7c9237286c6fe8a0891d303eca4948e7a9261e148c5471b8f3e1dc438d8c5518de4ba451748e3986a1e74617479f8a4a1e7a44ec1b704a9224632994f49113113c920838f136d21de443887686830d041924887910e259c346488787a20f741ef8f78910b3e24b3c83cb1ef921deb708f8690e7012c1cb485d81da4a4a420c007023120ee27384f302c11b262b986c888c7162c23148038c9e06b23ffcb5704c22d8a3fcc58f13591fcea8895ae8fcb19d402d47e18b3a1fca3ebc63b00b51f3611791bc8f87113c22883910826008a0eec33f0af6509c0ee47c186321eee13382fe8ef7103436a47738e76558a0d9c641039208820d8c1b103661f02390c40d0cfa25e236ac589287519d61a881e905de0a3cb0345db8656176a1d8c67507611b2619e873d2b261b2235ed54d0d911a3688b914b07b23e2233ac68d0931)) (q (ReplayFast.packedGroup 6 0x37f43ac8ab880af16041a582f3066e05ac1318e2311ea015c55841fb8ab2007c13880170eb204d455c8aa70916222c33e8aae83ab53bc00f8271002e122c0ea8b1d0b02146c2d788170ff608ec3ac81fa84772c741a582f3066e05ac1318e2311ea2c5c02bc3a90a3e015c36f86c7045a008c373951f2835075600f848b04e2005c3ac813503aa2c94573888b0cfa2c420fdc1fb163908be3af85a3003e06a20ecc4a50e71074e9ab95230c5e14320d6d34d0899045e2d88684811b166c28585070976048c1ce840b0e29016600f90aa80af098c4dd80030535007e0b18271002e007c48b80570b464c12010d6a109c6139424786ea803f058c02b8271002e0084a77801f093e131a00fc5a304e2005c02b801f00424ba424b808d05ea5594000811526f6066c19b85710dba05b402c859f29fe08ecb0986810542151c8f98ebf08950236a77956503361b7436f92bf098e08ec3b240218b4606ac02b86dd04e2005c179895b035a015c1968271002e0bcc4ad85a3022e0764458808d0eb2007c117824b0632150441891b52382585404d851b03a60082125c11706ae131c117836d11b908be08b86dd06ae05b437188f5053a0a6c3348295045a02c4011961528fe150434288dd2a7a06da0ecc6dd06ae05b42ce879d12a6000426387bf1c2d023602b82f304e2005c19686dd295602340d6c32d06ae05b4131957b0a3e0a6cacd86ca811b122c138801706ae0cb4179805729560764458851b0eb21b742d185af103208bc18c808d022e131c41891b50f81045e36e880e811b099c18c94ab06ae045c263883104a602348da81ad2d96588208bc391022e5604ac7422f85e60cb400f82f083b30bcc19686dd06ae0ce4263818d0022023200fc0570ea2564c36e8271002e215c9bd8115003e178cb5a920503b20bd4151853b045e20c20ecc333127d007e08a801e839715cc0b687e0836f07b431d821e80af015c0b141afa4224dda0a3c3c9227903e67cd8f5b09e63dfa067c537280d031612b82530c3e06da02bc271002e168c02b80c50eb216cc0d5819129de2252062c0c50336201436b8764818b0ba43f8826302da06e41ab81ab065a1d7c47a83a90a3e0a6cacd926d0236000c8f989b50852233c00c864d0e2256a475f80b1080a511a02ecd130cfa348a02bc271002e168c02b87290eb206ac18180c5047621e402e40c5a9de0cdc3948357018e03242ef85ed0bf62564126938e80bb09c400b85a300ae1d640d58303116253bc28d805d018a4f6c24b848b2d7d031618188cd028e0d5c19b816d0e5208ec19288f50af2167c32180c52a7a0dfc21980f5030a111c1ff40c58c860bd4ae992d504961b1202ec7591659015e13880170b4603140cd857929de1d9436b96b9115e197c06785a3018a066c3b285792d72197c32c8057115e1b5ca77805d04e2005c1ab958501f20bd4305947f03d6072c0d7883c8397087c31d868481f309c400b87c1066e02240ec82a102f6146c79c40c580ae168c02e81ab0ebe168c0d582f304e2005c48b851b0512026c06286b901f203240c8848b092e25ac879908f029e3e1c0e5808281f30bcc1968271002e0d5c07c8f39035e1c7c0e580832b4210ec9c841cb839654b20d7c2cd042616a207cc0891e71033e06380c90c16182417a81d880af01742708271002e168c02b80c701920644067819b0af253bc2ef876501f217ecb5c93df089216e4a2882f52695033e138801700ae0324063805d0a360d5c0b685a30356245c19682f30ebe122c4b58643019e01fc2fd88f5018a1ae414e829b052a47cc1268842818b1604207405780ba146c2708271002e0d5c2d18057066e066c2bc94ef2b0a1d9436b96b9115e197c06282df05ea1c740ec81af00f254c418c82a101f605943c28732835f0d5c32694b4818b1b5c19b860b018a07ac03e95d2818b07643b994cd0f75015e02e851b04e2005c1ab816d0b4606ac48b832d05e61d7c144809b083e015c38580c51e7201fc03e85fb004623d44ac829b01da08140cc81af04ad0316388832d09c20d5c32680c529d254c421dc31912b1015e138801700ba168c0d589170ebe0bcc28d858100ae190c38f86b9081f103c022843a881f103c50d443bacfe0fd440c87f50ffa2822144d67f07ea074e43a8a09008a286a02bc1ab0ebe0bcc196891709c20d5c02b81990c9a53c40e980c529d254c418c958a83a7150429a853f0e2e18e4a5794a9066606dc8e0957d2d96074ca0640c5880a101c21f8f3880bb168c138801711620c0c0d5875f05e60cb42ce898f00ba000414487010e2203140648191200225cc24b85090bde14dc2a380832692155a062c05d05121c443858271002e22c418185a303561d7cb3f82f3065a263c1ab9555027204cc0628965087654bc05a443b84e2005c1ab95550f621c046c285a3039a4e9c1028469036e17949b18673092e122c3b396bf123a14844458cd48513168c138801711620c0c0d5875f05e6263c14480c903221434900922112ca25ca144c0010b4609c400b88b1060606ac3af82f3065a36142ce898f06ae05b4aaa813902660314144871f0c7619040db805b04a60964208883f217e125c14f8507261214dc32d42898ebe0bcc1968d850db61c5c322896503da25f40db83db26c60a2485f80b50a0e020c9a480412a0d0316abe86c1011a) (q (ReplayFast.packedGroup 6 0x197c32c828f026a2cb2191c01706a2007c35c870b0e321c5c191847f16da24844df431b802e0bec00a851b0916007c1b481dd0b820c6c468844304f600ba18dc6b906462f8a0f1c1e30ca2131a09ac1e903de0bbc3f289210f4500b617f83290a5e156417d801508f21394016831b131e066c266848b026a16b440c91810e6a1ae43a182fb2d762f6cb778ab8805b0ca42ac83f51032460439b8653002e0bec00a86770059139623c82ff065214bc2ac82fb002a005c2d184e50636263c0cd84cd091604d42d6881923021cd435c8743092e0bec00a87430af25aec5f882ed230601ec4368113115913962ac801f05f6005400b84e1047600b60cd82fb157200b4601427980f6121c13c815e88f30bfc17d847919a60b84272855905f6005428d83f5025a206c4738bea88f30bec17f852f1a460ca423c84e5931e2faa23cc2fb0916007c00a80170b46160474f8beb0ca60cec11381a9015e38cc122873122ea4d4427242ff85fe122c23c44c38a36130a23cc2fb0ebe130c17d851b0b5e205c8bf819b164a577c6b542ff85f6005400b8d2f06d22faa11dc351067605ac1138809292602bc8e6830d047a0a040fb800300920bfc0ed836f12de4d9c1759499287107be17788db112650e20c1c2eb2b55005e17d80170306005429a823b11760c7c4c788290f122ed440c852f0f3e23e40f784f6847714d42958a2f0ab2005c0c18329144e23e440c91810e6a1ae440b88630a5e28a423c82fb146213d400a85a30d16281433e91a92b5e263c2ec86e7143e146c8ff82ed0476125c8a745358ebe13d2295c017033613d227bc95d22f2318a27ac7eb17520bec00a85a309ee13d43b244f785f6005400b8183188a0c8c35c83b909ed147e33e8c4289eb0bec2d184f4899b0bec60544c3931e305a23ac4791ad50c8e0828322851727ac45d8b1c83df154c627410985f62b7400a831f0a5e22ec3c48b19163e20642a9879f1601005e23a851f0212058c24584750986005c45d851b10a6277c2d78abd1032460455f833106921334565855906521cdc5518653015e524c0868a93267609041458319045607240f744c388ea130a0f7c1ef051e588a084c4750212147e4c78aa2821311d4084801715960d54562410988ea058c0848aa2899b1d7c55f410989160ee435c8017158a042426688e913bd130e17d8acc88eb11d406984c3131e2eb227bc017189614bc62244c38916027423ac2fb08ea263c5db447585f611d463e8559005a31aa23ac2fb0ebe31321adc5a301fd0bee00f87590b4606ac17d875909862b4423a84f71772022c1ad85348987061c3b4447585f6060c3b442fb85f61a921fbc22901225892191c5550ee2127428984c285f705ac39487690b3e0bec37e88fb01820c8c70b83f708264d3423a897086470bec045875917c614bc3ac875117d10bee2958759114616043b485a302c60c8c245835b17c2147c19488f91d3e207432987df05f60ddc1c1897917b90bee17d84e502f6195494e8547092e5a1a28fc7690ea214ac3ac816306462fa41adc35b0b3e524c0eb8e33021a131c46e889506d90c8e3ac8ba90eb21da43a888a30b02058c29585a3292602bc07d848b0a3e156419485ad1d3e206440d865323021e14b0a873508221ae4272838f085e0c8c9c786890c3e18a438f82df0a36454c41d91308a571d6445187690ea21d6413881630a5614d45f1835517d114d61ad87290676524c113896f080514ae3ac851f06aa311228fc7591895146643885a70b5d0c36113832f239a0c343cd4425acd62f7a04fc0c3084a027a243c51b118e1604243851889cb5bdcb0a414180ce0502271cc8b11562b72084c513021112ee1c493c2893f2604247c101020a297223bc4350cfd117e2b984d90ef21352144c6ed051111662b887c288970c6435e42d58b160b5219cc2ef067111262b0952a887f171c33a443b8abe117a219c16f0a5510a60b68880881f005c613426f81ee09ba114c0a70451100e4a6811c874306441d043a9806a17ca0fdc06f03f50d56201877086730d6437f950a86670c240c2432d9a5e348caf88c9a8607294c7e38a4c85bb0d5416e427ba0b209ec8a842fb8e1614f49c742f18c5a4dda159d09722a613a489d42a3948637f451942a188ee19f41b2429d99f656bc662429b93522faa144c2b31bf9099e1a28720849b2b9c5928dfd1639092e33781848477247c38f422fa38629ea0fdd35703fe189420341c180da556a09ac5871345042eb26825c80af34446fe8cc6803f007c2d181a900ae09c448b8016813355d40b2405780ae058a02cc411123d015e00f91ab00b2042c458851b00ae007c09a8559132a1bc41fa96ef05f6205c40c87fb23021cd435c80991c4600b45e84099825202643ac851f18160704363409997a602645e8413580b2042c458851b00ae08bc09a8e23091616bc40b917f11562f6209ac1290a3604d42aa848b0b5e205c8bf95950eb235c209ac1290a3609c400b834b066e05ac00f899507ea5bbc40b87fb026a098c3ac88f51ae20ea46dd87550a3d04d63ac8cf68217016402b822f04e2005c3ac9565026a042c2ac81d583aa269a085c1fb0aaa35c4069810a83f7075467b8e8d19cd0756093848b08b1015e2d1801f03520164a77822f003e09c400b81d50ab207ec45883f5102e218c3fd8057154e) (ReplayFast.packedGroup 6 0x263c41484cd0aa65aea04ec2fb0985022e0b1802d05f65a44547851b0a4a1564194882914d61d0c35c968f1245013e0608585024a03042c2809d017e022c01681210ab20ca42d58819103646043c287350d72013c4c7882902c61d0c2b8918301f62824170816500f62832027c09d017e022c06081210ab20ca42c285ab1032460439a86b9103a1f7c40b8863009e029401682fb1bfa26544f1891b02da0bec00a8653002e0d2c0168227065e1f2c192826f149604c415b8a4682630e7c34f881e824300b452980450213263c50c40c1813a02fc04582fb0212156c09888bb1052030425085530ae2176c40c89390b5d042601682fb14aa2a3c17083290212263c50d41098ab20bec00a802d07ea04b440c881b090e46043c28a6b0e6a4d140b0408b8116156c090809d017e022c2ad8131117620a406084a10ae251a42ed92870211075600b898f065e1f746f341218b0a0482098c2fb08ea21ea045c0a5017e027400b81e30b0a022c2ac8329009e16ac40b82ed0262570c11781d511a620a2117c0a501160ca404e80bf03c6013c09885590b0a16ac40c9181132a075417d80150ae21cd435c88170ff6218c117802d13d908be2c28017005a54fc47b86e7024613e424d86ce83ab00b44ee41318ca600b400b85a30262058a045c09d017e02940f1808b005a2862045c2ed05f600b400a80170b46022c113832f02620754a5686630cba07bc46b828f05560e8416c41ef844e0cbc46b81f712d204c20f1c02d05f6168c547832903c620a425094690349078e01682fb151e156400a80170b460fd440c91810e6e194c50d81318f9604c20eac02d13d60d1c11741cb8e4e1994098c0a7034902760988585024a00b405f967f026216142d588192302205c431809d060637f44c78a13005a59fc2c285ab102e218c6fe898f0dea286204ec02d017e59fc09885850b5620643c4831f005a02744c78a13017e0274414802d2cfe04c42c285ab1032460400b86f514c62804a1a801d1195027601680bf2cfe04c408e85850b5620648c0881722fe058c00b809d14ba2a0415a8329009e1cd44f486530d720bb42f58a13014f05b41a88227065e473419280ad014e09a426388b700450276270802d2cfe16142d588170ff6218c8bf80170dea127453182b5051602740d8c8f7283a54fa098c0bf02620bec45d898f024a160c6b5852f181504c601682fb150614bc54741258ab6048633d85aa817f1d7c052c02d2cd9027601689fb06aa2802016c09d03360bec2d18765003e00b400b82fb002a0da45dc409d813a00b400f82fb002a005c09080a50ab200b400f80be824302742ac802d003e0bec00a801715ba326c2c3848b0b5a2f2440b808b22fe08ec27140bf932a3a344c78bbe814b2b44552898f0116011411d8ace813b00b400f82ff06b62b6c0698cae81331d7c661402d813a00b42c282fb002a078c2ac852f0652026428d85251162263c0cd80a51562122c2d6881923021cd435c87431555029604c851b131e078c052855905f60752052c09d0132146c4c781e3005a0a942ac8e8d039502660f183290a5e156404e802d0b0a0bec00a8579002e16ac02788171032206c329886323021e1433b87350d721afc35d80a503de22c40cd80bf15622a9c3a18345118a370c03d809901f6460a05fc5850b56205c431917f0e4a04c40b4834723865344aca942f1c2a06c405f81250c26191c09041ef814a005c17d8015013a078c194802d009e194c33b85850ab216ac40b917f10a60ad40cd8aa6814b078c1948559005a16142d5881923021cd435c801705f6005404e804f0ca619dc2bc85a305da0934458886d04f207bc3a19183001a125c08680a508b109e604e802d03c6005c17685590b0a16acae18816849b027401681e3002e0bec00a8329009e194c33b85590b0a16ac40c91810e6a1ae440b917f003e0ad40f7824d0cee15e41c1929d2dee212c229424d802e0bec00a809d03c600b42c285590b5620648c08329009e194c33b881722fe0ad40cd873510361e144318aab04f2048c47b8a9083df14bc0cd8ab083c702740f1851b0336263c016875f156e034c60041e3813a066c0f7808b03c609320f7c1e3013a007c17d8015002e122c2d7881710c607bc126c09d0ebe2ada0f7c2fb06d208ec12641e3805a0d1c8e1809d091616bc40b917f11561d7c00b8ce7286a2e420e5c01717a250d45994135ab0609fc3a1409d8b460bec04e872f0ec902760168585013a04d40e58cd10916011417082611162128468c80d30cfa56bc57a888b10d61674296877503bb11841ce853083970bec00a833f235607740e588b083bb005c17d801506d200b44298bca826b027409a898f03ba14845f141dd85f600b42c28519102e218c14d4135813a00b417d8015002e214c66883691795027609a809d131e22c45f482fb002a005c2d18707035254dc06480c703c5027609a802d05f6005400b851b03ba122c04e85af15ea205c4318d1923521b9c5b983510af207a40f796230156044c19941dd85f6005400b833f06d21c1c2bb91ab24ce196414781ef165904d600f82fb002a005c8d58135131e22c45f49537019204ec2bc85a30e0a51a49a9873f2896129c33785c12472541c226865f0cb224f424b4135a3560bec2d18765002e0bec00a801f06d2077418d832311a2))))) (q (q (q (ReplayFast.packedGroup 6 0x4acaf280228ccb0b84272453f8a2609e429f885309c5031610680c48887340c67c895f14ad0d1e505834713ba067c221459384de15421a3c44314160d1c3ad8a1a868f034c508418b8b260d1c4e6818a8cbf139406982fa8cb33ef47e681591fbd08962e182248cab424487a814b20b5090e32a824302b6056479f46559ea641f40ab902e822f481408b464796e62d445b695f113e90a6618e80030531158e2b187c52be5137e219830084fb0d4ca9b84df1231097e13081012ba1007e0d280050a56089c1a5832f02d602bca4987c90cee08f414080fb05ba08d40de804903b60ca412f801f0a5e0b8413e87b510c61d64084c1090535007e16e852b034a0cbc1758329044e58341a580af292608ec33b830d12c603ec382801f10da194c0db81bd04be020c44b86b924ed04261a281088c8b1c7c8ff86410fad189619c82e105f50c2e18582310045184e094846e8c17195c37446098afa373a2f9c3092a9517be104837a802b0054afa45ed802a57a22f5c0150ffd179600a89408bc7005448945df802a52ca2e9c0152c69174600a8bf88b7f00548f145b9802a2eca2d9c015159116c600a8c788b5f00546aa45ad802a2a2a2d5c0151a89149e00a85268b53005461c45a7802a29422d1c015190d161e00a8cde8b0b005466b4583802a333a2c0c01519e515de00a8cf48ae700546a6455f802a2c522adc01519d5156600a8d1e8aaf00546364555802a35b22a0c0151add14fe00a8c0c8a7b005469e453b802a2a1229ac01515f914ce00a8b068a5f0054572452b802a2b62292c01515e5148600a8d2a8a3700546864519802a3402289c015178913e600a8ca689ef005465944f5802a325a276c015197d139600a8cc089c700545eb44cd802a304a261c0151569122e00a8bfe890f0054603447f802a2d5a23cc015169111d600a8b3888df005454f4461802a2d8a22cc01516e1115e00a8b9e8887005450b442d802a2982215c01515190fd600a8a6887d3005453843b9802a28fa1d0c01514fd0e7600a8ba086eb00545ca436f802a27fa1b2c015170d0d6e00a8d6686ab005453c433f802a356a19cc01519c90cce00a8d16864700545c7431f802a317218dc01514590c0e00a8c6685ff005462442fb802a32b216ec01516410a8e00a8d3e85430054696429b802a2c8a145c0151aad0a1e00a8d7884ff005463d4279802a3052126c0151a8108de00a8d34845f005469841fd802a327a0f1c01518a5078600a8bee83ab298c0508d0e83974f0c1d683fe838f0194a364165ac0605940e381630612261c0f482ef0c86032c46c88db03a9071e0b2960302c60cec1978309044e46744c381e906a24efc24981c703c222cc092839704820ce417788db2c62588c00f870d042619c426d81cb19f2078c40a41cb844e467404381fd1a3a14740e541fd8a46072a0f0c1c7044e07820f1c1fd14b107861a881e12722020a0f0c1e905de087a0e3c9872c0605940b18309038e09040f4857d240a0784a4c82dc83c30024003933e83ab07a49678351003e491a0e5c5d12c0a10aa0dac5bb0aa105960b2873105de261c951806d01961c443d74165930e059411b81e92c9e24020b2d603130e07a41138091102657e495594d506ea071c85e85f70435058e113961f2349058628493990a1504c62b2846f081a11842768532824b17dc85e41218e561cb402d4109802a2c3c59140bf802a02fa060c0151982573c6bc40bf978a304c7e38c06814b00546b396411959027643b8887013a1a341ea9120813b0f84b544099802a2f9a047c85b01c203a479a408b86760784450823c810b1be40da404fa5921cd2002c0150009011600a8d68803f1c14a854015803e0052016c227066a0a1c470823c802f1f2c0534015802e027400a808b011e16142ac8085009e122c2d68931177a206440e86530f1246043ef8d8f1b1620dc07d809b0d72563c1bb83831776149403d869f07d1005e00a808b0132029200ac09d014a022c2ac804f005a005c17d85a3140e122c4c780151ba2146c02289e1146605b4084409d814a022c027802d05f6290c5e48099931e146c0ea408b809e005c04e855b014a022c05f848b178e263c6e8851b008a2b6c6448caf05421b9ca9f8b588117029402782fb013102160278017011616140428559024204942908c93091603045e04125824202140458585009e04940ea894717810496090808501161614027894719250486042855901161614027802d002e0bec2d18a3b140e122c4c785ad0a26205c43182a3146a37444f0816d002a04260f7836f0ce60d9445e89f0810b013c04285211782146c4c74085813a156c0458585009e00b400b82fb0b4616ac40b881910c61e243fa8015014a0484042898f008a0422042c55b011616142d588190f12205c431804f178202145df4121996a32bc042c085246104261dc81cb0d721124641409d809e00b405f8a408117013c01682fb196e290c245808b08ae330a045c2fb009e122c0168a43196e005429085af10322f243fa898f07721ae4224404f8116027402740c1885a16b204ec5850ab60c7c3c488190f55013e0b1808b0b0a02fc027809d0652146c4c78829005a148406081090a4a2832084c5590e861ae424591ed0e6903060168a12813b00b428d8108811702fc02782fb02c6022c04e95f10a36) (ReplayFast.packedGroup 6 0x8bc5749469114a219c14e423785ce060405382a31a060cac1268cff19fa48c43c387fb08c605d41738181014e33f4081824d19fe08dc57488d529d6323435c81bb17b9093612682a3814e1d7428c424d85ce06040538d03065608dc5748cfd24621e1c43195f1191a1fc414e4237814e0b9c1d2422f814e0b6a0f1c2f319f5029e3b180a683c30284aed40a785ce06042f181010ebe0a8c6c795b10dd21e1c0f0822f0ca61d64431824d014e05d4ad78236814f000417381a5014e078a173c32105ce066c29a8759049a034c11b432183420b9a179c74d15d10b9e1f28d0519f614640ce882485b7034c67d42bf85ce1b0a144c39103cd09b61a1904484d7054481a4015802a1b1c1dc42018846108482841b584de0d020c0c1b5030229ac4f280d314cd06d61fa819f14ad06063ab83f482eb33142c281750ec233620baccc50b0a05d40d08a4682eb33142c281750eb6336a0bac17515c2331461795c1179905d6662819f0b0902ce1b682db05121ea415f8073086647f40ba840901660c8439681210bfe0e141c687cb030204fc92282f2830304cc342883082ff192c34140b3857e01cc059813f06be1ea41b68175080e0a242828503081210cc0bf856b070a1a0c208805b0e3209b20bfc7a906da05d4203828901660afc039813f248a47e41af8503086607fc10191fd02fe52fc00c856f2dda1a0c183842c82ff09ac0c096b502fe1a0c31b93b881670d7c15f87a906da05d42038369051213f42818409033a111c10082bb016602540da4201851205d41b687a90812101c28184fd057e0da41af844700e610cc8fe820108ba00240c8842d0369117615f807308660a248fe813304020b6c0f384c70d19111e1c3856b088e11149c381e686bf0afc3d4836d02ea101c1b4828909fa140c2048073086647f41af8387088e117409981e7098e107a22ec2bf00e604fc922831486d305b49718ec686bf0d7c21982bf00e607fc17b81aa86bf1ea41b68175080e0a2415f8073086647f41af840709fa140c0c88369062910b620b864f12190da615d818126f2079a1afc2bf00e647ec09f924503520d7cb468325044e0bceb5a831482eb0db43d4836902e907f61cb9715072905d69008433057e01cc0ff817505ee14620bac28903fa167421682bf06da0b6c389850703ca126c0c8819f05e619cc6828cc519f633f41a283150b1e026c3a3951102e907f615f807305b60a240ef81fc885b0afc03982db0512077c21681fd8e2607f2216c42d0a32067452b442d833610b2219c36d05b60a243d482bf00e6077cac486310c5e18ac0a381fd0b3a141c24d84a106c60bca216c19f07e90bce28c819d032234146628cfd19f6295c1a2856102ce163c392867d27f211ec4339137203e11743d941fd82460b7c09f80f50a0e15fc2ca85350b0a174c36887970f7a0abc13081fd05e614621b6c209011241cc3d489370bdd0da6900814685b70d8c15f82db0eae06a216dc82b0eae02ea144d0bb0f520afc0ef812305be0b6c1b48407085a0db47ff82db0f520da4203842d057e077c09182df08660a240cf8d048513067c14488a288670d8c662442d8f520da420382db0eae1d6428c43e58eae14621b6c53d0b0a0a241264369857e082499342db8f520afc1dd814704120b6a18cc081011201ac1ff4301a63e090a150c52b03360ee2133c3590aba22720ebc06d259904c606e8fe681e70c6447940bb817603dc39785be8177026407b80bb06d206aa05dc2a10a3604c404c80f301ee00140eb82670322026407b842906ae0c0405d868d03cd0c0611383e504a5099e28d82a101e6026407b83570262001427a81d7098e55542d288530b060c0422c41d78af60cf411386d7026f38cc2014131866610b409880052b0e13d2098c1670cfa163c39287870f22218c8f095af0e8257b42c18131017a54dc2d240f3813203dc3938357086653cc2c184f501e6167c2ce82a110a61692079c1ab06ae026407b842901e6066405e83330866160c1b4851b04ce1d4415040f7813205b429086a50eca1ca42cf91f5085a0cec0eb800509ea04dc07780f7292606142a8851b0136102c2b14137813247d421687650e42167c46e809923ea10b43b281d7000a1c842cf83570322592c3a7872b027204dc1b6472b867622842a281628e4323bc22c46a58d4a15d42bc80050d771b7c17f845902ca0262352c005085a1484ad886bf0ae2146a346c22d28b2487412991b5236e200a24cc499271519360d7864c828f1a3435281470d763dfa38dd21124251c5612987cd04ad0f6e09083da8e0f14aca8184e48dff115ca75836e8df33f2c7df81511e4d1bd63788996891f127c2478a348de31074025946a8ddf3d740a68f4a8dd74d249af46e38dc6422c876814f1efd1b8e371907902a23d9a371c15302b63d5a36fc4f50a4215643e985828daf0cecb1646cbabe21f4c2d346c7820613da362c7250e460a1a360cd090142297235fc4f5085a1564af885208d7b56bc1ad4693a5961a4c881869d22011a4e96586930d2e43fa349c69325951ad683d8f6902a243ca331c6630d691aee35283c71f251ad61c292d88d4b1a340a383dd078a3e020a3c3e107be051a346c8852cf20f8c1e691328d032454878467f89ce13a484e467b8c0624ba28fc51f189919de25084a9023d19d636e946a8cd3)) (q (ReplayFast.packedGroup 6 0x19f45ba41078bd60e740838460812703b402181bf0046024c14682bd109910ce2ca8e16885b017c1568826884705ecad042bd857a0a32210c90b084243b427990fc884313a434040f9879a03e220dc2090416051a18cc31901390a860cb82a0881303dc7ca43f595de1d8c2af43f1881a1f8a0e7c569039d0fae89580f722d50f9e41191088777136c250936d1d650df61dd837c87cb0eec98043e38776149a1d3c3bb074d029e1f380a687b30f6405343d787ae029a1f0c47d014d0f7e23980a687bb122405343d587aa029a1e9c3d3014d0f461ef80a6879b147405343cb879a029a1e4c3cb014d0f1e1e480a6878b0f1c05343c3878a029a1e0c3c3014d0efe1e080a6877b0efc053439f877a029a1bfc3e3014d0b961f080a6852b0f74053423b85ca08ea0b7c29502dd0ac690882b086db0d4c334430d86960c320b9c173093d097e193825e86130c24225435f8baa10fa187c4ff0d610a661878298866f1d74002433386a2106a185c1211205080682e82011f710bce0098840811b1d5c046427d82b2021a07bc3d1014d02363a882f30eb219e404686df0d7606a407b827d29260262046c7590cf205ac3a886a50b361bf439484a106da0ccc23d808d11f603dc31494670d11023629280c301190bce3ab8004859f0b9c35a41d1a5de12840e842c38a46029a14bc6f712650a5633f909909e645b2121c227065e0d2c192416fa11a44f42759146823305bc2b585510b324912042c08501da0a3c03a85bd0812012c011811924da4bf42b7819d259a04fc2ca82f30e3d0466042828f00ea03b42de84090096008c08c84d304861c7a147c5bd028d090e00480110ce2067409f4119810a48fc2de925b028d0216076803d0e8a019c0118171010a384c08c82f50dba48fc09f8599059e090c1bf841d1b0a1c041c4812100b61054267424380ce1d1417a923f01da00f4011817105a20bd407682c3039a0a54185828e827f03b409f8705259902163a280ed010a0bbc121408581da0214121c19d2aa102160428705033a4282042c19d0e3e15bc03380ed007a008c0b892cd0b2a0a5c08f8677010a079436c83ab0242090c02d429780ce4b342ca871f0ade1d14076803d00460cdc14b82f3126a08640b881f1059608c44be42f38db605c41d584fd12fa0484121c4150aa10716053808908fa148c4c4407b80f6029a029c4fd0a061112026c24306bd00de318807711f900a690083eb0052080c318805305e6013401b931f011d00de02682f3013648041f58029040618c402986b501d200da026c2f3009a48041f58029040618c4029878f07ca0714173966302b2056c1cf8f4687cb0bcc026920107d600a4101863100a61e3c0e2966302b2054c0ad838d073e0e960708f32873f05ec98481bf0706489c05b41c5838a0bce90083eb0052080c318805300ee0c5411b91d5074a0b9c07380e90c62014c90083eb0052080c11b839f01f60bcc18a43a5876a1e9a1cfc301046f08dcb454301860203a4071965086030c040ac839e86033d1c0738f2085e73cac0a983e484870bcc12141c5a40200a4101863100a60e941798300806f48041f580290406181c3188053011e3c9c1f88383263e0d7c0e2803687e34bac98f835e87cb48043188053005201dc1f28f210d1e3c8a1f2c3a5263e3cfa1d2c0910c0e4ccc01b8383038b07148f5439fad2a11021c6cf4701c23cc21bcc8b924250db6250934d0aa10da65b48a9916ea16445b543619fce05347f742db80820b6a190c32114c90d7e121889b029a05447a042e785ce056c434434187e20d040a681571eb10d0e8a690f702b241721a0d059206205447a3409d813a102405343218206348a179c14b02a6053c7a442e79f0e054c7ac42dba18619ec1cb42b1a1764ddc12942a3873e029a14ec7cb2c1e08fa0cbc2a3053a47d400281730ebe13b40d2800502e61d64272816d081e0cbc8d795b110ce13e417681ef032e20bc17d91b305b10a8e8fa82a3000a168c1a282b08547001415184ed0ebe47d2151c005081e00148fa829d065e46bc43382a305631d6427242a3a7f20bea14ec0050a2509de1ab92110e360ec4800948084e704040818bc0849b0d5c3d380fc846f03a40718fc8845f03840738fac810b1b340424147880e051c05341e38d520ea2010c021014d06061bc80a682f30d741b0832482eb06f40ba846f000a11fc139827708ea0cbc3ac875f05c20e7422b846108f20d24113920b047e2154a6b41758336001423f827504ee1d7c37f40cf8ae2159c19587892302176c0bc94cb0a8e2242053c0a7019e0f9468240cf814e33ec0538bdd187e029c173818101a62ba40b6858f000205d464681e30d7208dc3928167066a464414e88672302033c67c844308be159420693d6819f46043c480a702ea323428c82370ad20b9c0c086e11a06159ca6586530bb6362c2de809b019d05d6053824d014e05d467d822f19fe163c05382e70302034c33e847b17ba2ba4adb81010f0e1e2c43191e10f0a46a461f86e70546029c41d8467017a261c5b342a3814e0b7c3b68b6682eb05d41a282e70302159c053822f19fe1bb415841e3814e078c126c2a31a05078e053822f19fe0b9c0c08567065620dc027885510be05d45ee917f0eee078c05382e7030205b4adb8c8d037230fa117c237014e146417381810942) (q (ReplayFast.packedGroup 6 0x2344318861050e56bc05241198aaa0e842ad84f72b6e1e1c43187590bca56bc19f40fd844e0d448c8837281c30bbc4c3835f03d2236caf588d90c7625a2067c58305c213d2064c4a509b1031e1708460814303d4aa840938b2a5b9a040c459010212bc5a0801b165a06744fa809316e638143c888610142031c19a8646818f089c1a9816d064a4fcc3e540a184c657c45a84093833a27d40b687270ada10a419e919116a256cc3c687e901260c2439e4093844e05b439391912c122da432981e116d502065a0801b02da020422c8b6d16e61c9c0ce89f5165a089c214875323221b24b048b7516a219845b4832711061bec05e878716d606fc3fc408188b22d040b6801b16da234c4518b2d033a06e44fa8b510656159cad890c102022da43c687910dd21f7c43086a10d3e020424687ec81030f3403d80a705462daa023c5bd013900b606788668037006c2de800505fe0264113801b03560cec016800b1c66100c023402d813206ac19d802d05fe06a406380c9032a089c011808102f6230c4b74081813206ac00d8047a9261252016c2ff0132089c00281a7035206ac1ab80fd067655f412c85430b3e1194192401b88b202843ab801b2b52011c451953d012602049a5800901c24e04b268357165a089c01681af05f20e3449b8421059a429c8dd40e1808e006c049934b0faa4c3404095a92a7a03840d1921b0dae2cb2070c59903320c1c1898357047a2ea2056c0ad01c2045615988e309d6139c84440ad815a045427584f3202d04566998ff08127006c034806b00ca56a4023953d11461d5c5968b4104ae089c853824d088e2a640948d88808f02843ab801b165a2d040498227008e1654b1d811500ca019c35b806901fa095c28691b50c4e1c44a4c81a303964cec4a14115814202049a5930d0faa255c49b823d04820e3438b863907760cec4b4814b04d9024e1139357075a0eac9a5930d047a090418392052375011e00d82f9165a2d0411394df01024e34035896c80370284049811900362cb45a087a7008e1c4c4d540478f4e0be419a82df0b2a1c4c285850d0e3a12a41d6809d022a0024b26804705c504561138023098e02440d18281022a543208ccb2d0036228c3ab8b41044e5b941ab864d0e3a051a00dc09300361e9c16740ada03240ac2748ff6803711ac04981fb0122006c149933303520644026401b88d6024c05081c50ad207ec0488b2d046e0e0c0568401060a027403882510046006c25286ad2de60464a28870d289508de2358093048e07ea117c17b009907160e281fb88d608dc04980e701d202840fd8f25054e3c8c1178300838b052c149846b012602840a581c5071a2cb40578b4106c202bc05680910bf6099c20093f10f9621e40d14267812202b42fd80af057a099c90883572545099e1288879019907162358093014207ec0a5856b168207141828b2d0eae02bc0d18195022e46ea0e2c43701420e1423580e9038a3dac6ce809303f602441f08023023212ac07a84a91ea6228c2758f710c42099c38443e188d6024c06481a3015e2cb21b0c0c903450a4e9d28098838b02b4596414b81c2039c0e2838d05262cb44ab80812aae019c1b0881302963fd40ac817b1fc5052e0a9814b02f63faa1b0cfb102a63ea2149c1c501ce03a42358093048e0c0479581531e4608be0c881c2838b11ac0e2822f012608dc123d2eb08b908be07080e7048e08bcaab803d1f6a05347df81912a4d091e4c5934b00ce108c1b041c581c2039c0e2900d13163f2a0e2c0e91ed50286050824716d1028622580a1038a2db2050c2930142001417c40a18896091c03d80a101123da41f083df0b5511763d3804c85270224225807b01420a4c17c83dd1ed10a4e044844b0126091c03d80a10dba0a4c11b8f6b2d5e0f34ab288a285270224225809308ba228c2ca84a12aca0a4c4b0445d889601ec04483cd07ba3e1a225c5bd0922091e0508089048e0bfc04c82270356125c08a40fd86ae03f40cc42478b7a2cb45a0822701420224049811503460d5c13b8757048e051a171c237005a0be2123d3d12b6a46ea08ac2e3015e08da050c07b08b202240508b6d05860f742de8f8681430e3436e80a108b22d7408a96f3083a126c45183cd0eae0b545ba411596ba0e3405086dd12a60cdc5b9845905be02241c78115009a19d414f93670126091c225411581f604544fa8d8f0f0e218c3ab8b752b5e2daa050c38d08b20b7c0448b6908ba1b7405084d1053e4f246c98b2c81432d7403d841d09b6228c08a83cd025a27d47ad80a127da4ccc795445d80f62da41c682df01125a5c5b682c308b90e365ae82e116a10a9e1538b5c8127024c18a8b41165a089c12681a302f60e3423382f9011e0564b314467862a2cb40498b41044e09340d1817b071a119c1d281432aca598c5b681590972023c22387191e75119e5a08b2d062a024c113824d034605ec1c6814d2cc509361ab824d0332166422c43a5874a3d62049c07908ce023c06e80e91c160c54704807b2cc6055c0a88fe91fe605ec9848093102601d4453446780f2056cb3144639e560a54796445f9fa63ca41bf8fd48887038406c844288bb06047bb444b9d7e4d4474490c91681111e5b580c31531110e7e78fd507ae3f4a1fac37507ea50d42a0443f807600fc2f942bd845a089c05841bf96d6) (ReplayFast.packedGroup 6 0x190c7b6406f8ebe20a4094836306ba0184198819b02d61d6403780791b3a3d4c23a80c7028501e63ac8078818f0e7423c8227059654ea03cc00508fe0e7423c8195018d01be3ac875f105204a41ae819b02d656a40a0806f08ea0e740ba84790b9654ec121843f06f501be3ac875f105204a40028107073a065423c406180de066c03c81430ebe20a40d0806108de163422b800508fe048c06e81890f2a1fd421d83750aea038c176814e81c70684030806f0ebe20a4002847f08ae066c23781230b1a03740c48795230211d4af980af06c90186037819b00c2050c03cc36300f201340bd80e302790186175806102b60554071817b02f2037498f8fea81c705540ad812301d205f40a780e31f8503a60718fba80c30684175806f00f61d7c0cd813d02a203a40a788390af2059433685d100c10546175813d00de066c0bd80dd1c3205420c2c23b02c9054680681571fcd053e0378331033603a40eb8184827b01e411780e30df1048e0d0806f0ebe20a403c819b0246053c2ef861302a20bac1179698816b0014055c7590a7d01be0d0806f016a02ac0cd846f011a06541ce40cb80e24862055c7ef031d01be0d0800500f6063c05a80790ebe066c175806f0156032c1c08217043e0124a1940cb85d601e40bc813d01c6032c95e92bb03d2575a065c5d10cda1962055c079016a063c03d81a1000a01bc3af819b02ca0342037c2eb033601bc05780d10c7a0c32037c5790662066c17581c70ca2061433780ab00de50f406541c785d6071c0248ea92866595c06582de838f0bac1c08216831f02d40d08363039603a40bd865102f204f4337849481d301e479c815b03dd02d60d080b501d105e603c8363009903a603c849503961e9c098817b01d2110407181511f8104c603c80e9068102d603d81a106c6066c09880d1069649143d3964d000a01e4198816b04961abc47a818f016a087c001824902f1063e1988079034200140cd924506c60344b2685790ebe08bc0c2818f023e1d0c1c1956f038e0b7a125c5790e2e1c443a1850d023e01c4125413180f20d8c0988f3902f6037421e965e82630d8c0ad81ef02f604c20f7c07901ba237a098c15702b604c20e5c079062a598c0bd80e90c2906fe04880cd0d5a23020d8c75d0ab1021e043892a835f06bc0d8959f06fe45620d8c3d101be40a20d7cf991f420a547c741aba2b244741eb9150834f0f441e180f71ee504ae09581a71dd20dfc6d341a787a20a546d9412b84ee36b205fd5a1263902f62998587002b00543ac80bb81760bfa00ac0bd002a1d7c22b85b1099a005e0708164802b02f43af819b037e069cad880e70dd2194c00b827f017a069c00a88d311621d7c0cd81bf2b62061c4b382a12b6e1e1c43180e70dd2194c00b831f05da162c23c95eb0bda0fdc3a0812b0dce02fa00bc01702ca0d920d3c0bd0b72069c23a40bfa88a0db205ec7650356072c04c84df05fd005600a80bb05fe00560cd81af02da1d643af801502760bb498c81b12a6e02f400285e5030e0a8419395f124620d6c3c387910cfa163c8f088612bda02fc2d785b101c2115a0d8c5552b6215cc24381ef0aad0056002875903361d7c2f28015035e20a40d885552b621ba42b984870ca6005c2ab41b1833606bc0c3800505420c9c2c595f12462127428b878710c61fec2d881b108ad072e0cd808081cf072c0e240638ad64e1a030cfcd01c6039c7b790f700ca0ff41fc90fb21fe43a403087d520961f1c3e7876f275a4c3485640619f9a039c87b80e31ede0fcc87783fd21fe183c1fc90e921f60c2403084e109d241fc94790a1209501861f990ef07fa43fc30783a700c2018c83f90cb0f4e0ed492443098fb220d4937430186020c248a2839f22a90c261e983bf22690c06894910d078a4462172d0e521e60f647b442e3860e4f6216fd2a32432114a166c61b08590af615e91151eea0f2c88342bd857a0f641e09130857b3df41de8f86856b13ec9f141e1908a078415a83411eea4dfc1de8f7c856b0f0c07b8f731e864dfc0a68f5485670b94149424790e6133c008c5c3048e004490942b18b2a0a9e2838711028d0a8e38881d0852741940a4909884ef3b8c1728ef884e7185c688426d9f2a0f1c89f42678b8618fc25d42598b2a4d5c47282a8849b0f541e89122848f17141c7841684832a040808237996a040c52041fb84e60d1a0f0c15707b20dfc1e89051108a416a0e5c101032d07160d58135834a0c6c002875f0eb216b42158347037e169c1a283b90652098411380a505c2214c29d859d09420d542c793f90a62219c13b87b7230204d497683e8837f06940d7c36f0eb20c6c0d3c2eb069207a4a9f87150e22236446d419581a650d4191415d82ba007c2d9415d865e16cc0b192b4819f029408c8515019e01ec08081950f0605743c088630b7e1af4143419587ba15c4091812d116202348c1876509aa0bcc0258083092e0d8c16740cf8a2a040405280c705c21604a7595b10dd24ac435c84e30b0e194c3ca85712bd6033c25091830aa61b3c17983dd0106125c17340cf8b021ba432984e30f9656c42c394eb0d72033c3ac857710520ad429785a902da0d34113824304de1894158847b056e125c0a5c3cd054644c2052c0a50233065c1dc40a58a2a1afc08c86cb0b0216b417083270c3248c440087870f22)))) (q (q (ReplayFast.packedGroup 6 0x89c0ce825704aa4c5c18b96ed047a083c10985b7000a019406692fd270648642b7816b099e154426584b705e21c7a00ac005001e028419d8227033a15bc0b58595002a00f433b85090a1601aca158929047a469400194990aa2486412b4015800a0cecb76819d0ade4c5ca4986d7001e0284113825704a60c441ac892900d6143405a9499236a005205ac00500d6143403e81fd0e26095c28680a7800a1c442de949906020f7434f86548143001419d8227033a050c05095510b2a03b492296ed04ae094c18b83ce80db1d7400240498a1a1b8c45183cd01f20f041f3400f800a1d7419d800f29260594113835100925724092825480930014113833b001e524c036816526a21d5c024823e80db003c0364021880a0082036c005292615bc36b806d012f16f4002409389d605347a8406d82ca0c62024c351044e15f49028254801f00140b5822706a20cec404819d0ade003c08980a9009200f402582452c8e01b438e8047808e0012036c005009600f40038351012602e409f871f0b7a01b42be8623035901b6113896900d9024e003800906a2089c16c93190e06029c00380bd00db0494085400f800a03040b5822706a20cec40480cf2582024c0b28987015e031c007806d012e16f40db926b2639024e00280cf258203040b5822706a20cec4048079033a030cae280b509923f8404992cd00da097430f80c7268202ea05ac0050e2e05ac11383510676202403c819d083a4b34036825d0c3e031c09280b4807300e47d540c3800a1d1419d8227033a05ac06e871f09a6030a06ec35110120b2409f88f5064a0aac03a81110001033e00280c102d6089c1a8833b101201e40ce82d905a61c0c388831d01fa031c0b29341000a16f418c9351099202ee002833b0ade05ac05d8244818f001405789690b7a2222061c5bd0631030600282ef00f20cec0ce9341014902f690a83b7004102ee2db9192816b4d0412240ab800a15bc0b5843103e5029e1138969019a189c12e40a5844e4fdc8d2409f851e001204cc8a9000901e60d0800480df01ac033896c80c31b7415b4045a6a2243c04e401f800e4b1200ac1db05c5001600281a901760016002801f116201140e280e7023201843ac8015014a14fc04c8515065e0bcc03786e92b6e56c4329878b0f961ee403c825f10a606f49dc827e80f30cbc29785870b520d3403c4015808a00540d24099808a039ca56801f000a04640308759038a22c4052853f0a2a01bca7586e92b6e56c42b386b90ca61a7c35086950f0e1e343c588630fbe1e1404c82e1017a15dc94e858b00f60f34053874109e6057a04cc32f06ba0d8c14e9049209a089c1158df480f3473411383f700860bf2037c28705ba214c00a858080c30d9c022c01f00de007c0cd8045000a22c4150852f10a61d6414d4045808a007c0374045833611bc0cd84c3003e066c3af81850b65007e00f80bb000a018400f859d002a0234022875f069a066c09a80e7014a128403c80ab013215dc14394eb2b621ae404f828a8157007c00a80050336029425080e7026a1d7c19c835b29d656c435c85ab013f0adc067409989421d7cad791a90b0216a437394eb2b62089c283846d0d7202f415b871a80f3007c00a8005033602942508045054204d419380e70ebe1674046886710d61e243ba95b702ee0a1c1ad85810a5a14a423d867d05c209840ee4061803e005404680990ebe066c09a819704f21334271848b0fe656da00fc1a501fe0114261808d0eca011403080af003e03440ae4061808a02343b2800505420b7429995f310aa218c2d980610a5e05942374061811a0422022c079011a001432f8187035202340308045032a0c0a030c187035202341d1870506c6034c13f806106660e72030c187034a06a43af808d01a60a1c194847b01861c140308363000a1e543cc91810efa0304af980eb05160e7404d8279239a1974329944f0c8901e60c381a503520234030875f066200142e9809f024e02ac14384e50fa60b842a08575008a0e8c03c93d32ac102ae00280d305f6027ca8c87970f7a049ca8186730f2a034c0c381a9011a174c3af86c506ba05a41708261055e077c2f6835b04aa088c10e409f811a15dc069833880f311ec04f406f8eb21d7c03780b5105204a42c6800500c2174c6ec8795230202ac0978079050e1394ab095f301f6524c14540ab8ebe20a403781290aee1bcc19c4079825e1992037c06f06c601e405585b9286a060ca1c80f310fe1d2c13c40ab80de1d7c4148129030a1d6413f85ed2a0501e603c806f0ebe0d8c1ae8005033642840a082690eb202ac0c29493063e103c2d8827f2d8a57ca055c079033602e4033808300de190c3ac814101ea00643af882906c616e4002875f033607a4a1a821904b60a1c2728ea909ba23541fa40798ebe01bc055819b06620184002882900f203740c280c710720d8c1ae816b0eb2038c32183dd079a3e1c79c80af28f9038e0d98221043e07c416882c529f208d4343805b1f6e210c28b8556818f04a43ac80c704fe3d7434c950281bb04a40a18759018e3d7434c87072a060b842bb40c78c860f347ad40ab80de0d8c00285b90156066c0f4821f042e50cc05c8711287101e6037875f105204a41b1800500c2066c7a98143017201e40f48185287d01e63ac812904fe540c0c58699079a) (q (ReplayFast.packedGroup 6 0xcec0099579001e01e401482f9000a0cec113816b057207dc0ce93410242000c0b5822706a20cec404824512d217d42ff8046805300140ce802100264b342b78015067655e40078079044e00a41c6835103ee00dc18e800302420b5c3888093067617fc0228244806f25bc01b4029800a06740108013259a005419d80791146003c113816b2176108431781ff058e3a5c74d84e91c81004e002804900f2005400781f505f201a40398013033a01140144049800a003c034807300f200540fa82f90676067402296ec8043001400a800f00f20cec0ce856f00425bb436b837b009207d403982f90089012600288a10d6612a412c4021800a003c010800700ee01cc33b82a88043008401bc8a10053005419d8227026e0292010c015001e004c25480ed004207fc38280050b2a142a010c0050b2a18bc3188510802b001400781ed03d20cec2b7816b002a0084014808b0e1209942ea80490616258c01b85b5040e08140a34049800a003c0f681e900420054014808b0e121754132875d00f20cec0578049040a2192045c005067615bc0b587290b2e164c29c4049800a07ac450819d03d2050c0f6833b0ade0114101820b0e1e4ee405e93f1021a0322014c005033a003c0f48021028600540f681eb00f200a445087572682479a022d341009900a6002854d0a8e003c3ae833b044e258c8d28281040e08143258667086a02ac04e4021800a005400781ed0eba07ac477833b044e023437b80450042012401491a5050225a44964029800a003c0468045015e16f4014402183da07ac19d80030242258c3e582510bfe17d418e89290a0a0082024c0050b2a0cec2b7816b0aa21a0c33b88a12dd90116002859503da07ac477833b044e06742b7816b040a258c9dc808b0952481431b94631d750056002800f03da1d740f581e911de0cec0ce856f02d600542ca8049008a17bc10682050e3e4ee404585fd095204844a54049800a16542b7816b292609448fc867728961542022c015012e00a6002800f00f20cec0ce80450c86472c0a3802912c624249a080a101661772022c0050b2a15bc007875d03d623bc19d822711da000404e8ecd0c824ee4045817f0ccd0056022800f00f2005404b8048802b00140228015001e07b43ae833b0ade05ac10682050e3e258c9dc85fd015e199c090864b01710126002819d03d2050c0f5833b044e012405789632176081c0a34049809a029c04e91cb109e0122053c8ed08b6223a022c005002a003c3ae88ef067615bc0b585ef0406082c4b193b9015e011420d809d006e464c0504045808a4fc4049d0bb0041011600280af0ade05ac2da9192802b00140ce800f03d2050c0f588ef0676089c0b585470a9209bc192824f111a03c425296ed2926028400a85ef0416011a00ac005009a083485d84b70105003e00280150126029c05d8045292616f4007821f2ba6190438b86f503c2598a007c005002a024c022833b0b7a524cb7680bb014e01b40078079071a031c38b946b01964ebc066c3dd05c9032e002871728d60cec2b785bd009a1b5ca4996ed0b2a18fc31c81210736100427e83cf04ad031e002838d0ade16f402686d7292616540b5809d028e07f428284fd07561c7cb6a85d72326519c34940bb800a029c0498015001e0cec113819d08ba070c05d80c701e2128420140c7800a16542b7816b0552032c2a840bb800a003c0ce80150126029c22e81c30b2a01b4113856f02d615242a6872d00060004154850b11fe06fcb2692450cc602ec08f4045800a031c03c819d2682029c2ca8093002a01b419d82270ade05ac2de80cd00020114477821f0c8219dc4a591a4808b0114122860927920272066c2272ba6011411e40c7800a01e40ce9341014e165400a800f0ade05ac2de80c70002196c2a3841105624f9c285862d11920de2063c005014e16540498015001e0cec113819d2ba6198c02282450cba11a444f83ab075a25a48fc8296814f00140498015001e01e40ce81431146031c24080a6818f01ecae9801a816b1d5c00240a79ea63d6c1c695d30799024e0028015001e01e417c80a70b7a024c38e809c81270014a49833b2dda089c0ce88ed0142190c203800506765bb42b787130e321364a3584a51146050c45080710262598c04983a4814f001403c800f05f20cec113819d014e4d0411e8211000a005404e8147044e0cec03c819d268208f400188ef0ade05ac05a924500e2047c90c84c9017316dc2a840b5800a051c19d91a50eae0b0412b40a7800a01e400782f9014e190c2468005002a086c00185e111de01b403c833b033a15bc0b593410b6a46940b1857d0cce095c32592450aa2047c33b84c926ee0082053c00500f2003c17c88ef002a0cec113819d268208f48d280031d1208440108493015619dc1d840a1a7e24eac9dc401580f2003c00d800500f20054451800f01420cec113819d11de02d405c933b234a4ee49a09317041e084c12983110186031c03e84d1000a16f405380ac818f001404188a127fa4eac25b40c380d6410205cc005016a01b419d8227033a02e44b180af262e094c1ac96288173001405a8079002a228c00780a1042602e4925949902de16f4060c6a3022902e60028213041e000c05a801500da15bc0b5807d2082526438f85bd0b6e506423b83fe816b001447780150676) (ReplayFast.packedGroup 6 0x1284064846d023e0034367405f99a6049c57b4053812e1c64389871d02ee0004044809d02f204ac052814f242642fc2e180530942385c9b68391019203b402f40538b860f74044812b013a0e64025817b00a60d020bdc07b12e905e605280290112001c03a846d28160f74a25845108460d020bbc71d011200420bac493002103fe03f807d0045035624e85170981030e06a80fe8163027406183fe8087010cb6e80b082df1f442244115916a1c44851934d01d10306060816e81bf0a0c08a8fb301be3cba02cc3ed00b2029a0b8c0a52b120eb4090884682d300a402d89692e01058e022811e82c304841c2800082bf0b0c82c4131880204c20aec4eb013d056e03a814682ab29146648cd110fa331a0a8d63b0c66016a008c09d0022051a0a7c5cf08e20a5a056c44f01ce02b4b75937f00a90526149815704d503960728fe8828312d409fc3e3100e0f9209ec6110c09039679880e51f4d04d673295a2823301142674117814a058206dc0db01be118a08ac28301b6039479e410b80d20462082c093033103f646e868a81eb187c90240dd846e09c40828240819f3da445f8f8680bf1044209805b075e008a018c0290c52045a004c009012e00c41e383cb229900260048097006244d41e8826c8063002404b8f831f160f0c13640098012025c0188f8b07b24532018c377049a1022004c00901fa04f408580cf01ba480486f802917da459c1e89155085e04d4018805f266222c4275909a80bf186c5f680a50aa213f484d82ad00be1eb44068149120e41ac928917281bb033c00480fd027a2fb4b75922126fe001cb49805501e5033e07e912926fe421cb7584e12402434c0048029027a2fb402a84fb00620b34354871722590156388944a801303f409e810b17da002489486232002404c24981148013266c05280f501ba0024003921300aa170c1c9924d019d04f67858ebd0bf2241208ac0df2231042e07e8f7b1f3a17e4b759221000e00541cc40fd97da01ec7bd8db91f2a0a547c580fd1f4649447a6810b005210bc09a8031022a02942a884fd029a3d7a085c603097e0e5c00480071336015408540fd9f2a0a547c58db917da03f40188501026a18b49f180f52426001c06e4135805210bc15a40fd9f2a0a547c58db917da1aa407e8029085e48047b2811509c202942a884fd013e3d7a08ac8b1266213ac7af40fd9b722fb42688f63132212bc1d48f4d1336029407ac24710a103c6112938a81ab1284b5940cd852a0f4437740c588a2104434240b7a04a0f4c808409f8d520b3201fc0a1129d00f682883d720b5009e32b8d10803f00f404f8711004e143404b80c7108a04c403383dd010601a400f4027807a025c013813121864bfc9e488b107ba002c01f83cd2b3d009e01e809f0bee1c440228049012e194c0008eb300da1c5c33385d50c96009c2a883dd116204549c480f5109100f605b8097018a00f439d857d271500f605b8097007a170c2ff938b013900f605b8097007a0316008809c807f4d9c1a0403d87ba4f3405b809700d60334333866b067a03c40418113004a00fc01e80c5005d03362e6938a818b03148a99059222a1aa425e83a8818b0b0c4c183d7223e078c82840b7812e1c5c38e80b7266a03349bf83dd05cd02de2fb96772186033c003884e813f025c07b86a7013d00861ef80f7026201a40a588a3026a007e098810901ee022410a8021042600f401d80d50a6e129c05b8137003e1c4428680c503461b5c2e0866c818b04c407b86410322064c0628c44816f00f46848bdf0586255c05b8c8e81ab003c38880f6803f09f410040118022007c91040118056266c00084a1014a0284095855100220e5c439800701f900ae422839300560e542e180d5028d04de0c082c32229042605280a109ad03de07b8108815b04c401d80ad026b020c03388b4815b04c401d88b102624e0c04180670e2202b2098c2bd034e0af40988f77073e3dfa098c2bd078e0f54884412f8a8a095c5d44129a036409c34e9024816f00bc82c827521e5025605880b7012a039a07bc0f7052a04a207bc12f078603dc885412fa22e0ef4899412982120f241eb9106824b158422a84c48247519c4bd40fd814203f409580091275047e014817123410466241847b1a0d0436052810c81f3128407c411383560fac14a83d32249044608389510191043605086d2821702949264021821604341e18020821b43941de90ea821743b4879839f21cd0426084911522120f148904109821244c41df914a82130e7c1e9913c800b202c002406380c60012083d6f5000903fe154800481fb073c00240f9a0720012079c433000903c616d800481d719d40024085810a0012074d1df0009039e7e2800481c71bc400240dd83fa0012067c6f50009032e4528004819326ac00240c783ca001205ec41d000902eea35800481735bb400240aba5b20012053d1e5000902962ca8004814315a400240938b320012045c19d000901de0cf800480e7123400240698ec60012024c5bb000901162db8004806f15bc00240298ad60012010c0f721c5005600285950545004e002856b0c3e045a007c4850009000e002856f02d60674113833b00f2003c00a8021002655e400196ed114200a41a8880903ee09a41ed83250b7a42ec000863f028d00a617c8143045d000e002856f002a))) (q (ReplayFast.packedGroup 6 0x59c08185610a2e01b468781d510421e1c3bd8de1124e38b2021ca59004a009e0368a62804b021c05a8a64803f11ec00180771146022c0b68029003e297403480b50a2e1274039806d14ca0b54531867d148a23548a78a35236e1a2c8da82e904c60aac4fa8027095a58c200fc00300ee022c0b6801f08f6228c03480b500e601b46978d210cfa55a4081851719a241648a7811d236e1a2c8da82e904c60aac0dc86ab0c92010c060401f8832000c03b88a30116007c6c780fb02e601a405a8e0500e60c845f1804f19960afc012404f8ace0cac0018077009e1ae42788080803f1e4443088370d72532c329878b0fee1e1c431872f0832000c03b88a3011601a405a8073019a2f8c02e801f0e92332c62281bb002e191a066c5670e46059c08186d50816033406a406991460f7c04b806881a31d0cac180c90e321c5c04240998206057a03ac07700ca04e403a809901a2228a06ed1b7236a1b9206bd06122be0dc432b80dc81a7004416740cd86ee039a034c3cd00f6138403480d0818b567c0ab965101ae0392038c04b0082033a007c00f00e211a4208801a80cf01cc033809d028e56241c384fd02c2058c011406780ce056a022c04502a102be0228122815b011415340a9808a0a5a051c04503a101e6022896080bf0114341403b808a237201bc0452c75009e0229466803701142a8400985ea1c7c04b86432d2602b2001c5c900f2002400d8aa9157e01e405a8003066e03b200dc0090b9201e400d8027015e2a62013c0090b9201e4554401b80f22afa004c5c900f2002400d80b51899006e03c80d3188500262e480790012042c23d8b6b015e2f82004c5c9003617240048079016a2faa00dc00900f2034c5f0400980f2000c19b8009003602d401380d30076195c68c4027804e34ba00dc00302d606e4057801a8013000c0b581b9001202bc066400980060cdc0b581b900f202d407a9341012e017c0048143263e00dc17a8368806f028c0548003006e0a641a19629288607040624009a11e40c40ac800920f503d6001816b03724724066c0790035017e02f812701a63322057c0af019903b65768af515ee2bac043c67d0b1e103404385a0819756bc4338789019638145f1409f86ee027a06fc3ab0c46036e08481748123193c342406380461514048806281b3596c96180a481a30f7c04b814a8027452c8a7801501ea004c30f96a7018103368e48002818b0114341888c80cb019403381048127152404940c18052031205cc0a10c0102de039861681670284367401189420042028c07300a102961ff80f6813f028426a40938a9606d2043c0d9096501c602285490bce0482037c47b0cfa417a034d24b1f0d014e08583408077034c68340359f8202147dc402fa6fe48840388104804b2db430b8b68803f34bc1398d228023024c08f8288801b001c046896d001a042c0148713289602941d6806925de25842548011013a0e1c14b83ab070a016c00f84510582008c1188e6302d2152c2a4802501160344017824f006a0a3433b40358d461a6c0a48f9e805f001c4b6800d02160eb405289610952004404e838700460a5c1d5838500b608c404680690e264bbc00f8e6302d2009404580d10052512c22882c104aa0c1c1a880b9001219da012c1a311ba2ea200fc023046219bc9f881a301fa4d8a008c0a5000e25b4006810b12c212a4389944b00d200a41d683ab052e02341f78925089a00c44b4803b0cde25142f7812e801b0294003800d12da1c4c977871900d201ac1f784e1006a0c643ea930d0022009400f802f05d217a4029806f20a20504830406f829a425484184b9027d014e8a8911520b209ec25e8c92806b0294006896d12c21c64389800707de138417a820900fe083c33b802f003e014c01a806f211e435c8a8809f22a501be0a69077212a04f484140538166418a008c007001a25b438c871300d201ac1f782f903a60c649a587d5261a09c40128011005d007e82d914b029a4242008c983026a17a43d088332a72183430890dc801b02944b08069013a0d04025867705d2002617a801a800f1c740038097028e022417b8009114603dc020808300ce1c4c06040098e3a001c04b814701ee01040378082800f025c38e801f013a004400484350256003499890b10766001ca058001116204641e6871d068202dc15986971f2d002600688b1079a007c004871d21620f748a58691229d004638e8011003f492c006c71d00a60bdc17a8097010e00344c681092e2e01ac0419349263a03a438c801f02260f74375802f17be080409b947a801b025c38e809d00a60bd400887130e32000400693a72402086a05bc0cd02923e4a059d03120b241840ae9042810f029404b806d00a60bbc17a871d0a8e258405980b7010e011c754821a810f01d44c6810901064d2498e92e3011603c422783dd010e07ec01e40b7814a151c04b89610e321c4c2a6854f00a60bbc17a82f70e3a036c00f84450872003404e87a70932311422182c3016e406a06dc0a50a8e025c4b080750e321c4c02982ef05ea1c7406d86eb0105036e008804700ea153400684370f4e484c9d385c30732012c06f81af0d52036c07680e507520f7401740db835e036c07284b90251036e0d780db08be567c06b823281db037c0d780db0d52117c01780d707523d1a006c029014a) (q (ReplayFast.packedGroup 6 0x24451800f016a01b468d8d19065602dc6898be12ad257c40b78cc9002313bc648400f80ee022c0068a5a8013296c004800d9a0e56c4005c06d1a31002652d8073002e01b46898d19020657c4a7586e919221ae43298be12cde2dac17a84f1213e03bc08d40058006022c002800b0022005c00d8009001a0e141c3807300520474013811b1b0a0eac1f6801900b610440b8400d800601dc007800d0e7e04cc389804c801f190c040400d80e6019c006804c8013000c002800b0022006c1c2838706ee01b400b80730052004c046808b00ee05b41fd898d001e126c254801f0d160d5c263803b00ca54dc2a2818d271a0c3c06c8bcb083e08b404d809300121ae401094eb024a3482010c1030642032c690401f8052000c0b6800f0952022c0398017004e01b40468077003e008c07f8021009e0c82010c0370dd253ac32986b912f611a402d80450a1a1c7c0f68238803f2db45ba810300dd006e001800500160044036801700e6004c04680770036007c05283ad0756009401085c7005e4d2c5b9802b089d00be00180210b8e01cc05283ab075a01b400b808d011601dc03f8023005602ac04a81c900c623c4954402b8ca625a44c286e88047000c0458077009e34ba010c073014a0eac01480770242008403f80230152016c20885d900be00ec5d4402389fa058c0f3402180e602941d583ad00da005c04580772696029c208805b1b0a191a00fc0730c864cd408a401b80da01cc03b8305239604c404e863f0242006c054805500b2039c30e8b7280371c74039802900ee05b40c8813b09fa006c208808f050a0e32008c00b02da000400f810901e61044464895501460044023401f812e0f7c003800b00260234045807700da007400f802100460a44020829f0732123c19691b500dd008e003808b003a007c044806d011a01dc0159349089e03a42a381170322064c01780f70062008c07891f70a3e010a017c02f0f4900ae09c806b116a03da010c089042608149d380f700d6259200fc07b019d007605f95a1003a217494984a9022d007609892210139002e009808d011601dc085800b000e025c036801f003a00ac0108023017e56849108174804701ec0679059266a00f200fc01501b5002e0858013011601dc04b800b003e04742508023017a02cc0888079059d008e38c870b0e2e0214064401f811a01b40b680230942043405d80f901721b64366838b0e7e007c06340238216059c00e832d1c524164037858f2c52037406b80231a42343c0ea8561096212d41f840238c163424af88c8e803b040c1908d090d8212cc690400b82da025c011810b0026022c03b800b006a4eac00e8039053e07e48018053019e0aec0c880c4807301b401c403580ee022c009810b012e05b4011800b007e007401a403f826612a4932401d80da190c00e403580ee022c009809702da008c02480350216002c036809d014a00fc00682990e3e0a7c00e84fb039a226407f403f814a01b403b925b0e3e00e617a801c806b042c005806d011a05b435c87190e161c5c14c873f013a02941d5897d003a03fc01a84150fb500d6036810b00fe00ec28f8c4b0d16010ca75400b806a00e4478800a806b009c42e83ed131a0034167400b924e03ec01c800b0e7e03bc38987110632427c2128fd31f92054c01a403980da384c8e5801c804f009c1ff84010c8653a2013c85d0096030a011cd8500da043436e803f01d6038c1c4810f003e031c08387130e22021200fc4a10142037c1d6805b015e008a00ecb6910fa2dca009c08d011601dc532801314b2021c0134013811601dc00f8a5d011a299433e847b002601cc00e803913ea013e23d867d229e01fc021806f023a49b417a909302a643e2021d14f091e056417a90f8807301cc7c68df913ea04cc3218066803b01b4531807314ba023434589f50c86007452287d3146a0bd401c82cf0266019a01cc08d236a1a2c039802902da01fc03e8025001e12a401184c704520d1a012d1b50a1e00c2009c2c3012e01ec003808d0026453c7c386350d160d5c0328083217e01c4052401f811601dc0468a650cfa11ec0b6806d0942298c0438a59002e0004084807b01e6025c7c680910c5202b200bc0d10e161d0a002c003011601dc451847b003e005c034806d004a02d4039838314ca099c33e8039054a04b44298a350dba07640308005094621bc849819300ea051201cc38300e610644fa864307fe02c41b590bb229e446c8ab916521b620b442c402594c6009452c401780da007c257847b000601dc45185890116005c03480431a1e0754206856517d2013c64c95870f1a2dcc3f48427007223ac625816502a9013e687856503aa059c45186dd0376055402780b51291013e3928dfd10ce1f9c3d984270936027a021c00300ee007c00b8069095e11ec0458419070602d40398d2f04ce19f40218c990dba018400284a310de458c88d834f0be21dac1be4043816a34bc0398383114604044298cd106a62dcc321805105de0dac05280b10e3e01fc85d806f1022588a00bc077002e02dc034401790fa01dc5ef80171b1e56dc07d8c8f0dba13c45b4401790fa2f7c451878710c602d402b8c41002e2da200fc00300ee228c045801f0086013c195887d17be3424af88e0502de323c3c386b910c606ec05a8056809f013c0d88d20809f) (ReplayFast.packedGroup 2 0x6022c03b800514b60024000800d0016025c1ee8a5b000e344c00e8098800f001c084801501a60272005c077001601dc04588a300120f3405a8d1b001e296c5f0801116d603846214011999237f404b802c801f296c6898103093a55a40368cc91a3200cca75801117c1002603b808b14b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37164 : (runProg 6 (evenMask 217) (s37164,get4 s37164 0) p37164).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4571 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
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
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [12, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [9] [12, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [10] [12, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [43] [12, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [12, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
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
  have Z6001 := (m.poolC false [3, 43] [12] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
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
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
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
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6203 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6207 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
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
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 43] [12] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [12] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [43, 53] [12] 0 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h8 h12 h24 h56 h64 h72 h76 h80 h103 h108 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u23 := (R u56 (R u24 (R u8 Z1211 8) 24) 56)
  have u22 := (R u56 (R u24 (R u8 Z1217 8) 24) 56)
  have u20 := (R u56 (R u24 (R u8 Z1220 8) 24) 56)
  have u32 := (R u56 (R u24 (R u8 Z1221 8) 24) 56)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37164 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3721,Z7087,(R u1 Z3 1)⟩,⟨Z988,(R Z5086 u20 20),Z988,Z988⟩,⟨(R Z1866 u108 108),(R (R Z5486 u22 22) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2555 113),Z6130,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),Z4144,Z7351,(R (R Z188 u72 72) u76 76)⟩,⟨Z1332,Z5176,Z1332,Z1332⟩,⟨(R u8 Z2045 8),Z5588,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨Z2828,Z6418,Z2828,Z2828⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z4379 u23 23) u32 32),Z7719,(R u12 Z471 12)⟩,⟨(R u29 Z1475 29),Z5276,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2232,(R Z5712 u32 32),Z2232,Z2232⟩,⟨(R u124 Z3033 124),(R Z6636 u108 108),(R u124 Z3033 124),(R u124 Z3033 124)⟩⟩,⟨⟨(R u80 Z712 80),Z4572,(R u80 Z712 80),(R u80 Z712 80)⟩,⟨Z1736,(R Z5380 u20 20),Z1736,Z1736⟩,⟨(R u45 Z2383 45),(R Z5926 u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3432,Z6850,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,Z7149,(R u65 Z32 65)⟩,⟨(R Z1041 u88 88),(R (R Z5104 u23 23) u32 32),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1940,(R (R Z5513 u23 23) u103 103),Z1940,Z1940⟩,⟨(R u113 Z2603 113),Z6192,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u8 Z262 8),(R Z4191 u20 20),Z7490,(R u8 Z262 8)⟩,⟨Z1358,(R Z5207 u20 20),Z1358,Z1358⟩,⟨(R u109 Z2110 109),Z5616,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u56 (R u24 Z2856 24) 56),Z6516,(R u56 (R u24 Z2856 24) 56),(R u56 (R u24 Z2856 24) 56)⟩⟩,⟨⟨(R Z511 u76 76),Z4443,(R Z7748 u108 108),(R Z511 u76 76)⟩,⟨(R u93 Z1497 93),Z5305,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u12 Z2255 12),(R Z5736 u32 32),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3105,Z6714,Z3105,Z3105⟩⟩,⟨⟨(R u80 Z819 80),(R Z4627 u103 103),(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1784,(R Z5411 u20 20),Z1784,Z1784⟩,⟨(R Z2433 u103 103),Z5992,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3489,Z6871,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3847,Z7212,(R u65 Z65 65)⟩,⟨(R Z1144 u88 88),Z5125,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1964,(R (R Z5533 u23 23) u32 32),Z1964,Z1964⟩,⟨(R u124 Z2669 124),Z6252,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R u8 Z307 8),Z4235,Z7543,(R u8 Z307 8)⟩,⟨Z1395,(R Z5226 u23 23),Z1395,Z1395⟩,⟨Z2158,Z5646,Z2158,Z2158⟩,⟨Z2965,Z6556,Z2965,Z2965⟩⟩,⟨⟨(R Z560 u76 76),Z4508,(R Z7779 u108 108),(R Z560 u76 76)⟩,⟨Z1552,(R (R (R Z5329 u20 20) u23 23) u32 32),Z1552,Z1552⟩,⟨(R u109 Z2319 109),Z5782,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3232 u64 64),Z6753,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4675,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1821,(R Z5436 u22 22),Z1821,Z1821⟩,⟨(R u49 Z2505 49),Z6020,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3589,Z6924,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3879,Z7269,(R u1 Z103 1)⟩,⟨(R u29 Z1255 29),(R Z5143 u32 32),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1998,(R Z5558 u23 23),Z1998,Z1998⟩,⟨Z2778,Z6366,Z2778,Z2778⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),(R Z4296 u20 20),Z7625,(R u24 (R u8 Z363 8) 24)⟩,⟨(R u12 Z1416 12),Z5248,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨Z2189,Z5678,Z2189,Z2189⟩,⟨Z2991,(R Z6601 u108 108),Z2991,Z2991⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),(R Z4535 u32 32),Z7810,(R (R u12 Z588 12) u16 16)⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5355 u20 20) u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u45 Z2336 45),(R Z5823 u103 103),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u128 Z3306 128),Z6798,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z5060,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1837,(R (R (R Z5456 u22 22) u32 32) u103 103),Z1837,Z1837⟩,⟨Z2522,(R Z6075 u108 108),Z2522,Z2522⟩,⟨Z3665,Z7029,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3733,Z7093,(R u65 Z20 65)⟩,⟨Z1023,(R Z5090 u22 22),Z1023,Z1023⟩,⟨(R Z1870 u108 108),(R Z5492 u22 22),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2574,Z6138,Z2574,Z2574⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4151,Z7362,(R (R Z192 u72 72) u76 76)⟩,⟨Z1342,Z5182,Z1342,Z1342⟩,⟨(R u56 (R u8 Z2049 8) 56),Z5596,(R u56 (R u8 Z2049 8) 56),(R u56 (R u8 Z2049 8) 56)⟩,⟨(R (R Z2836 u103 103) u120 120),Z6430,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨Z478,(R Z4396 u23 23),(R Z7734 u108 108),Z478⟩,⟨(R u93 Z1485 93),Z5283,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2237 u108 108),(R Z5718 u32 32),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3051,Z6654,Z3051,Z3051⟩⟩,⟨⟨(R Z746 u16 16),Z4588,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1752,(R Z5388 u20 20),Z1752,Z1752⟩,⟨(R u45 Z2393 45),Z5958,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3452,Z6857,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3769,(R Z7155 u108 108),(R u1 Z37 1)⟩,⟨(R u93 Z1076 93),(R Z5108 u23 23),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1947,(R Z5519 u23 23),Z1947,Z1947⟩,⟨(R u113 Z2613 113),Z6203,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z290,Z4207,Z7514,Z290⟩,⟨Z1369,(R (R Z5211 u22 22) u32 32),Z1369,Z1369⟩,⟨(R u109 Z2122 109),Z5623,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u49 Z2895 49),Z6534,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u12 Z519 12),Z4463,Z7754,(R u12 Z519 12)⟩,⟨(R u29 Z1507 29),(R (R Z5314 u20 20) u22 22),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2297 45),(R Z5742 u32 32),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u109 (R u93 Z3147 93) 109),Z6723,(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),(R Z4643 u103 103),(R u80 (R (R Z828 u72 72) u76 76) 80),(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨Z1791,(R (R (R Z5420 u22 22) u23 23) u32 32),Z1791,Z1791⟩,⟨(R Z2457 u16 16),Z6000,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3498,Z6885,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3854,Z7242,(R u65 Z69 65)⟩,⟨Z1186,Z5129,Z1186,Z1186⟩,⟨Z1969,(R (R Z5537 u23 23) u32 32),Z1969,Z1969⟩,⟨(R u113 Z2708 113),(R Z6268 u108 108),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z343,(R (R Z4254 u20 20) u22 22),Z7559,Z343⟩,⟨Z1402,(R Z5230 u23 23),Z1402,Z1402⟩,⟨Z2171,(R (R Z5655 u32 32) u103 103),Z2171,Z2171⟩,⟨(R Z2972 u60 60),Z6572,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4519 u32 32),Z7789,(R u12 Z567 12)⟩,⟨(R u93 Z1580 93),(R (R Z5335 u20 20) u23 23),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2323 109),(R Z5795 u103 103),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3237,(R Z6757 u108 108),Z3237,Z3237⟩⟩,⟨⟨Z922,Z4691,Z922,Z922⟩,⟨Z1825,(R Z5442 u22 22),Z1825,Z1825⟩,⟨(R u113 Z2509 113),Z6032,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3632,Z6984,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3883,(R Z7275 u108 108),(R u65 Z117 65)⟩,⟨(R u93 Z1292 93),Z5152,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2003,(R (R Z5564 u23 23) u103 103),Z2003,Z2003⟩,⟨(R Z2782 u120 120),(R Z6376 u108 108),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),(R (R Z4327 u22 22) u32 32),Z7692,(R u24 (R u8 Z372 8) 24)⟩,⟨(R u124 Z1443 124),(R Z5258 u32 32),(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨Z2198,(R Z5686 u103 103),Z2198,Z2198⟩,⟨Z3011,Z6606,Z3011,Z3011⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4548 u32 32),(R Z7819 u108 108),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5364 u20 20) u32 32),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u109 Z2356 109),(R Z5831 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3321,Z6831,Z3321,Z3321⟩⟩,⟨⟨Z967,Z5066,Z967,Z967⟩,⟨Z1844,(R (R Z5462 u22 22) u32 32),Z1844,Z1844⟩,⟨(R u49 Z2526 49),Z6088,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3675,Z7045,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3739,(R Z7130 u108 108),(R u65 Z24 65)⟩,⟨Z1030,(R (R Z5094 u22 22) u103 103),Z1030,Z1030⟩,⟨(R u109 Z1905 109),(R Z5498 u22 22),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2579 49),Z6148,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4163,Z7371,(R u65 Z221 65)⟩,⟨Z1348,(R (R Z5193 u20 20) u22 22),Z1348,Z1348⟩,⟨(R (R Z2078 u72 72) u103 103),(R (R Z5600 u32 32) u103 103),(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u56 Z2841 56),Z6440,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z502,(R Z4414 u23 23),Z7738,Z502⟩,⟨(R u93 Z1489 93),(R Z5290 u103 103),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2241,(R Z5724 u32 32),Z2241,Z2241⟩,⟨(R u128 (R u124 Z3083 124) 128),Z6666,(R u128 (R u124 Z3083 124) 128),(R u128 (R u124 Z3083 124) 128)⟩⟩,⟨⟨(R u80 Z755 80),Z4600,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1756,(R (R Z5395 u20 20) u103 103),Z1756,Z1756⟩,⟨(R u45 Z2397 45),Z5968,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3458,Z6861,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3793,Z7180,(R u1 Z41 1)⟩,⟨(R u93 Z1088 93),(R Z5114 u23 23),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1953,(R Z5523 u23 23),Z1953,Z1953⟩,⟨(R u113 Z2617 113),Z6212,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z294 u72 72),Z4215,Z7523,(R Z294 u72 72)⟩,⟨Z1383,(R Z5215 u22 22),Z1383,Z1383⟩,⟨Z2139,(R Z5631 u103 103),Z2139,Z2139⟩,⟨(R u113 Z2933 113),(R Z6541 u108 108),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z550,(R Z4470 u32 32),(R Z7769 u108 108),Z550⟩,⟨(R u93 Z1529 93),(R (R Z5318 u20 20) u22 22),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2303 45),Z5756,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3179 u64 64),Z6731,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4651,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1812 u103 103),(R (R Z5425 u22 22) u23 23),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R (R Z2461 u16 16) u64 64),(R Z6004 u108 108),(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩,⟨Z3506,(R Z6894 u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3866,Z7249,(R u1 Z89 1)⟩,⟨Z1193,Z5133,Z1193,Z1193⟩,⟨Z1974,(R Z5544 u23 23),Z1974,Z1974⟩,⟨Z2731,Z6280,Z2731,Z2731⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R (R Z4270 u20 20) u32 32),(R Z7590 u108 108),(R (R Z350 u72 72) u103 103)⟩,⟨Z1406,(R Z5236 u32 32),Z1406,Z1406⟩,⟨Z2181,(R Z5661 u32 32),Z2181,Z2181⟩,⟨Z2978,Z6578,Z2978,Z2978⟩⟩,⟨⟨(R u12 Z574 12),(R (R Z4524 u32 32) u103 103),(R Z7800 u108 108),(R u12 Z574 12)⟩,⟨(R u93 Z1590 93),(R (R Z5341 u20 20) u32 32),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u109 Z2328 109),Z5805,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u128 (R u124 Z3291 124) 128),Z6762,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨Z926,Z4704,Z926,Z926⟩,⟨Z1829,(R (R Z5446 u22 22) u103 103),Z1829,Z1829⟩,⟨(R u113 Z2513 113),Z6046,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3642,(R Z6994 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3946,Z7311,(R u65 Z127 65)⟩,⟨Z1307,Z5160,Z1307,Z1307⟩,⟨(R u8 Z2034 8),(R Z5571 u23 23),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R Z2786 u120 120),Z6388,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4344 u22 22),Z7703,(R u65 Z441 65)⟩,⟨Z1450,(R Z5262 u32 32),Z1450,Z1450⟩,⟨Z2206,Z5697,Z2206,Z2206⟩,⟨(R Z3021 u60 60),Z6614,(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4556,(R Z7825 u108 108),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5368 u20 20) u32 32),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u109 Z2360 109),Z5852,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3331,Z6837,Z3331,Z3331⟩⟩,⟨⟨Z971,(R Z5075 u20 20),Z971,Z971⟩,⟨Z1850,(R Z5472 u22 22),Z1850,Z1850⟩,⟨(R u49 Z2530 49),Z6106,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3684,Z7059,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,Z7143,(R u65 Z28 65)⟩,⟨(R Z1037 u88 88),(R Z5100 u22 22),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1924,(R Z5509 u23 23),Z1924,Z1924⟩,⟨(R u49 Z2589 49),Z6164,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z244,Z4183,(R Z7377 u108 108),Z244⟩,⟨Z1354,(R (R Z5197 u20 20) u32 32),Z1354,Z1354⟩,⟨(R (R Z2082 u72 72) u120 120),(R Z5606 u32 32),(R (R Z2082 u72 72) u120 120),(R (R Z2082 u72 72) u120 120)⟩,⟨(R u56 (R u24 Z2847 24) 56),Z6504,(R u56 (R u24 Z2847 24) 56),(R u56 (R u24 Z2847 24) 56)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4427 u32 32),Z7743,(R Z506 u76 76)⟩,⟨(R u93 Z1493 93),Z5297,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2247,(R (R Z5730 u32 32) u103 103),Z2247,Z2247⟩,⟨(R u128 (R u124 Z3091 124) 128),Z6680,(R u128 (R u124 Z3091 124) 128),(R u128 (R u124 Z3091 124) 128)⟩⟩,⟨⟨Z776,Z4619,Z776,Z776⟩,⟨Z1762,(R Z5402 u20 20),Z1762,Z1762⟩,⟨(R u109 Z2412 109),Z5980,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3464,(R Z6866 u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3823,Z7204,(R u1 Z45 1)⟩,⟨Z1139,(R Z5119 u103 103),Z1139,Z1139⟩,⟨Z1960,(R Z5527 u23 23),Z1960,Z1960⟩,⟨(R u124 Z2662 124),Z6224,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z298,(R Z4223 u103 103),(R Z7539 u108 108),Z298⟩,⟨Z1388,(R Z5221 u22 22),Z1388,Z1388⟩,⟨Z2152,Z5638,Z2152,Z2152⟩,⟨Z2946,Z6548,Z2946,Z2946⟩⟩,⟨⟨Z556,Z4479,Z7773,Z556⟩,⟨(R u93 Z1533 93),(R (R Z5322 u20 20) u22 22),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),Z5768,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3183,(R Z6741 u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4667,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1817 u103 103),(R (R Z5432 u22 22) u32 32),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u80 Z2476 80),Z6012,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3566,Z6909,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3875,(R Z7265 u108 108),(R u1 Z99 1)⟩,⟨(R Z1198 u88 88),(R Z5139 u32 32),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1984,(R Z5552 u23 23),Z1984,Z1984⟩,⟨Z2768,Z6352,Z2768,Z2768⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),(R Z4280 u20 20),Z7607,(R u24 (R u8 Z356 8) 24)⟩,⟨Z1410,Z5242,Z1410,Z1410⟩,⟨(R Z2185 u108 108),Z5670,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u124 Z2986 124),Z6586,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u12 Z581 12),(R Z4530 u32 32),Z7805,(R u12 Z581 12)⟩,⟨(R u93 Z1594 93),(R Z5350 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2332 45),Z5816,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u128 (R u124 Z3297 124) 128),Z6771,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z932,Z4732,Z932,Z932⟩,⟨Z1833,(R Z5452 u22 22),Z1833,Z1833⟩,⟨(R u113 Z2517 113),Z6066,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3649,Z7012,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,(R Z4134 u23 23),Z7344,Z141⟩,⟨Z1323,(R Z5167 u103 103),Z1323,Z1323⟩,⟨(R u8 Z2039 8),(R Z5579 u23 23),(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u56 Z2792 56),Z6410,(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨Z455,(R Z4352 u22 22),Z7708,Z455⟩,⟨(R Z1460 u76 76),(R Z5269 u103 103),(R Z1460 u76 76),(R Z1460 u76 76)⟩,⟨Z2212,(R Z5708 u32 32),Z2212,Z2212⟩,⟨(R u124 Z3029 124),(R Z6630 u108 108),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨(R Z695 u16 16),Z4564,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1723,(R (R Z5374 u20 20) u103 103),Z1723,Z1723⟩,⟨(R u109 Z2364 109),Z5868,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3341,Z6842,Z3341,Z3341⟩⟩,⟨⟨Z983,(R Z5079 u20 20),Z983,Z983⟩,⟨Z1857,(R Z5476 u22 22),Z1857,Z1857⟩,⟨(R u113 Z2551 113),Z6118,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3715,Z7082,Z3715,Z3715⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3722,(R Z7088 u108 108),(R u1 Z11 1)⟩,⟨Z1017,(R Z5087 u20 20),Z1017,Z1017⟩,⟨Z1867,(R (R Z5487 u22 22) u103 103),Z1867,Z1867⟩,⟨(R u113 Z2556 113),Z6132,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),(R Z4146 u32 32),Z7354,(R (R Z189 u72 72) u76 76)⟩,⟨Z1335,Z5177,Z1335,Z1335⟩,⟨(R u56 (R u8 Z2046 8) 56),Z5591,(R u56 (R u8 Z2046 8) 56),(R u56 (R u8 Z2046 8) 56)⟩,⟨Z2831,Z6420,Z2831,Z2831⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4380 u23 23) u32 32),Z7723,(R u12 Z472 12)⟩,⟨(R u29 Z1476 29),(R Z5277 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2233,(R Z5715 u32 32),Z2233,Z2233⟩,⟨(R u124 Z3034 124),(R Z6640 u108 108),(R u124 Z3034 124),(R u124 Z3034 124)⟩⟩,⟨⟨Z715,Z4583,Z715,Z715⟩,⟨Z1749,(R Z5381 u20 20),Z1749,Z1749⟩,⟨(R u45 Z2384 45),Z5942,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3433,Z6851,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3764,Z7150,(R u65 Z34 65)⟩,⟨Z1042,(R Z5105 u23 23),Z1042,Z1042⟩,⟨Z1943,(R Z5514 u23 23),Z1943,Z1943⟩,⟨(R u113 Z2604 113),Z6194,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z281,(R Z4195 u22 22),Z7493,Z281⟩,⟨Z1359,(R (R Z5208 u22 22) u23 23),Z1359,Z1359⟩,⟨(R u109 Z2115 109),Z5618,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨(R u56 (R u24 Z2859 24) 56),Z6520,(R u56 (R u24 Z2859 24) 56),(R u56 (R u24 Z2859 24) 56)⟩⟩,⟨⟨Z512,Z4444,(R Z7749 u108 108),Z512⟩,⟨(R u93 Z1498 93),Z5306,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u12 Z2257 12),(R Z5737 u32 32),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6715,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4628 u103 103),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨Z1787,(R Z5417 u20 20),Z1787,Z1787⟩,⟨Z2435,Z5994,Z2435,Z2435⟩,⟨Z3493,Z6875,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3848,Z7219,(R u65 Z66 65)⟩,⟨(R Z1145 u88 88),Z5126,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,(R (R (R Z5534 u23 23) u32 32) u103 103),Z1966,Z1966⟩,⟨(R u124 Z2674 124),Z6256,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u8 Z309 8),Z4236,Z7544,(R u8 Z309 8)⟩,⟨Z1396,(R (R Z5227 u23 23) u103 103),Z1396,Z1396⟩,⟨Z2159,Z5652,Z2159,Z2159⟩,⟨(R Z2968 u60 60),Z6560,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R Z561 u76 76),Z4511,(R Z7780 u108 108),(R Z561 u76 76)⟩,⟨(R u29 Z1565 29),(R (R Z5330 u20 20) u23 23),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2320 109),Z5788,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3233 u64 64),Z6754,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R Z907 u20 20),Z4676,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1822,(R Z5437 u22 22),Z1822,Z1822⟩,⟨(R u113 Z2506 113),Z6022,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3591,(R Z6925 u108 108),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3880,Z7270,(R u1 Z104 1)⟩,⟨(R u93 Z1281 93),(R Z5146 u32 32),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z1999,(R (R Z5559 u23 23) u103 103),Z1999,Z1999⟩,⟨Z2779,Z6368,Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),(R (R Z4313 u22 22) u23 23),Z7688,(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R (R Z1435 u20 20) u32 32) u60 60),Z5249,(R (R (R Z1435 u20 20) u32 32) u60 60),(R (R (R Z1435 u20 20) u32 32) u60 60)⟩,⟨Z2191,Z5679,Z2191,Z2191⟩,⟨Z2992,(R Z6602 u108 108),Z2992,Z2992⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),(R Z4536 u32 32),Z7812,(R (R u12 Z590 12) u16 16)⟩,⟨(R u128 (R u80 Z1651 80) 128),(R Z5358 u20 20),(R u128 (R u80 Z1651 80) 128),(R u128 (R u80 Z1651 80) 128)⟩,⟨(R u45 Z2337 45),(R Z5826 u103 103),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u128 (R u124 Z3309 124) 128),Z6801,(R u128 (R u124 Z3309 124) 128),(R u128 (R u124 Z3309 124) 128)⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z5061,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1838,(R (R Z5457 u22 22) u32 32),Z1838,Z1838⟩,⟨(R u49 Z2523 49),(R Z6076 u108 108),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3668,Z7037,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3735,Z7120,(R u65 Z21 65)⟩,⟨Z1024,(R (R Z5091 u22 22) u32 32),Z1024,Z1024⟩,⟨Z1871,(R Z5493 u22 22),Z1871,Z1871⟩,⟨Z2575,Z6140,Z2575,Z2575⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4152,(R Z7363 u108 108),(R (R Z193 u72 72) u76 76)⟩,⟨Z1343,Z5185,Z1343,Z1343⟩,⟨(R u56 (R u8 Z2050 8) 56),Z5597,(R u56 (R u8 Z2050 8) 56),(R u56 (R u8 Z2050 8) 56)⟩,⟨(R (R Z2837 u103 103) u120 120),Z6432,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨Z491,(R Z4400 u23 23),Z7735,Z491⟩,⟨(R u93 Z1486 93),Z5284,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2238 u108 108),(R Z5719 u32 32),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u128 (R u124 Z3079 124) 128),Z6656,(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4591 u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1753,(R Z5389 u20 20),Z1753,Z1753⟩,⟨(R u45 Z2394 45),Z5962,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3454,Z6858,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3771,(R Z7156 u108 108),(R u1 Z38 1)⟩,⟨(R u93 Z1077 93),(R Z5109 u23 23),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1948,(R Z5520 u23 23),Z1948,Z1948⟩,⟨(R u113 Z2614 113),Z6204,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z291,Z4208,(R Z7515 u108 108),Z291⟩,⟨Z1370,(R Z5212 u22 22),Z1370,Z1370⟩,⟨(R u109 Z2128 109),Z5624,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u113 Z2921 113),Z6536,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u12 Z520 12),Z4464,Z7756,(R u12 Z520 12)⟩,⟨(R u29 Z1510 29),(R (R Z5315 u20 20) u22 22),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2298 45),(R Z5745 u32 32),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R Z6724 u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),(R Z4644 u103 103),(R u80 (R (R Z829 u72 72) u76 76) 80),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨Z1799,(R (R Z5422 u22 22) u23 23),Z1799,Z1799⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6001 u108 108),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3500,Z6887,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3855,Z7243,(R u65 Z70 65)⟩,⟨Z1187,(R Z5130 u103 103),Z1187,Z1187⟩,⟨Z1971,(R (R Z5540 u23 23) u32 32),Z1971,Z1971⟩,⟨(R u113 Z2713 113),Z6272,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z347 u72 72),(R (R Z4256 u20 20) u22 22),Z7583,(R Z347 u72 72)⟩,⟨Z1403,(R Z5233 u23 23),Z1403,Z1403⟩,⟨Z2172,(R Z5656 u32 32),Z2172,Z2172⟩,⟨(R u124 Z2973 124),(R Z6573 u108 108),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u12 Z568 12),(R Z4520 u32 32),(R Z7797 u108 108),(R u12 Z568 12)⟩,⟨(R u93 Z1581 93),(R (R Z5338 u20 20) u23 23),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u109 Z2324 109),Z5796,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u128 Z3242 128),Z6758,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z923,Z4692,Z923,Z923⟩,⟨Z1826,(R (R Z5443 u22 22) u32 32),Z1826,Z1826⟩,⟨(R u113 Z2510 113),Z6034,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3633,(R Z6985 u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,Z7278,(R u65 Z118 65)⟩,⟨(R u93 Z1293 93),Z5156,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2030,(R (R Z5565 u23 23) u103 103),Z2030,Z2030⟩,⟨(R Z2783 u120 120),Z6380,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4328 u22 22) u32 32),Z7697,(R (R u8 Z375 8) u16 16)⟩,⟨Z1444,(R Z5259 u32 32),Z1444,Z1444⟩,⟨Z2199,Z5688,Z2199,Z2199⟩,⟨Z3012,Z6608,Z3012,Z3012⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4550 u32 32),(R Z7820 u108 108),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5365 u20 20) u32 32) u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u109 Z2357 109),(R Z5837 u103 103),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3326,(R Z6832 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z968,Z5071,Z968,Z968⟩,⟨Z1845,(R (R Z5463 u22 22) u32 32),Z1845,Z1845⟩,⟨(R u49 Z2527 49),Z6092,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3677,(R Z7046 u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3741,Z7132,(R u65 Z25 65)⟩,⟨Z1031,(R Z5095 u22 22),Z1031,Z1031⟩,⟨(R u109 Z1906 109),(R Z5501 u22 22),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u49 Z2586 49),Z6150,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4167,Z7373,(R u65 Z226 65)⟩,⟨Z1349,(R (R Z5194 u20 20) u23 23),Z1349,Z1349⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),(R Z5601 u32 32),(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2843 56),Z6444,(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z503,(R Z4416 u23 23),Z7739,Z503⟩,⟨(R u93 Z1490 93),(R Z5291 u103 103),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2243,(R (R Z5725 u32 32) u103 103),Z2243,Z2243⟩,⟨(R u128 (R u124 Z3085 124) 128),Z6668,(R u128 (R u124 Z3085 124) 128),(R u128 (R u124 Z3085 124) 128)⟩⟩,⟨⟨(R u80 Z756 80),Z4602,(R u80 Z756 80),(R u80 Z756 80)⟩,⟨Z1759,(R Z5397 u20 20),Z1759,Z1759⟩,⟨(R u45 Z2398 45),Z5974,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3460,(R Z6863 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3794,(R Z7181 u108 108),(R u1 Z42 1)⟩,⟨Z1127,Z5115,Z1127,Z1127⟩,⟨Z1954,(R (R Z5524 u23 23) u103 103),Z1954,Z1954⟩,⟨Z2626,Z6214,Z2626,Z2626⟩⟩,⟨⟨(R Z295 u72 72),Z4216,(R Z7524 u108 108),(R Z295 u72 72)⟩,⟨Z1384,(R Z5216 u22 22),Z1384,Z1384⟩,⟨Z2144,Z5633,Z2144,Z2144⟩,⟨(R u113 Z2934 113),(R Z6542 u108 108),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z551,(R Z4471 u32 32),Z7770,Z551⟩,⟨(R u93 Z1530 93),(R (R (R Z5319 u20 20) u22 22) u103 103),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2312 45),(R Z5762 u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3180 u64 64),Z6732,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4652,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1813 u103 103),(R (R Z5426 u22 22) u23 23),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u128 Z2469 128),Z6006,(R u128 Z2469 128),(R u128 Z2469 128)⟩,⟨Z3521,Z6899,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3868,(R Z7250 u108 108),(R u1 Z90 1)⟩,⟨(R Z1195 u88 88),Z5136,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1975,(R Z5546 u23 23),Z1975,Z1975⟩,⟨Z2734,Z6284,Z2734,Z2734⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R (R Z4272 u20 20) u32 32),Z7592,(R (R Z351 u72 72) u103 103)⟩,⟨Z1407,Z5237,Z1407,Z1407⟩,⟨Z2182,(R Z5662 u32 32),Z2182,Z2182⟩,⟨(R u124 Z2983 124),Z6580,(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u12 Z575 12),(R Z4526 u32 32),(R Z7801 u108 108),(R u12 Z575 12)⟩,⟨(R u93 Z1591 93),(R Z5342 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2329,Z5806,Z2329,Z2329⟩,⟨(R u128 Z3293 128),Z6768,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z927,Z4707,Z927,Z927⟩,⟨Z1830,(R Z5447 u22 22),Z1830,Z1830⟩,⟨(R u113 Z2514 113),Z6052,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3644,(R Z7009 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3970,Z7312,(R u65 Z128 65)⟩,⟨Z1318,Z5163,Z1318,Z1318⟩,⟨(R u56 Z2036 56),(R Z5572 u23 23),(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨Z2787,Z6392,Z2787,Z2787⟩⟩,⟨⟨(R u65 Z446 65),(R Z4349 u22 22),(R Z7705 u108 108),(R u65 Z446 65)⟩,⟨(R u124 Z1452 124),(R Z5263 u32 32),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨Z2209,Z5700,Z2209,Z2209⟩,⟨(R Z3023 u60 60),Z6616,(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z671,(R Z4559 u103 103),Z7834,Z671⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5371 u20 20) u32 32),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u109 Z2361 109),Z5855,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3333,Z6839,Z3333,Z3333⟩⟩,⟨⟨Z972,(R Z5076 u20 20),Z972,Z972⟩,⟨Z1851,(R (R Z5473 u22 22) u103 103),Z1851,Z1851⟩,⟨(R u49 Z2531 49),Z6108,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3703,Z7060,Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3760,(R Z7145 u108 108),(R u65 Z29 65)⟩,⟨(R Z1038 u88 88),(R Z5101 u22 22),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1931,(R (R Z5510 u23 23) u32 32),Z1931,Z1931⟩,⟨(R u49 Z2590 49),Z6172,(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z247,Z4184,Z7383,Z247⟩,⟨Z1355,(R Z5199 u20 20),Z1355,Z1355⟩,⟨Z2083,(R Z5607 u32 32),Z2083,Z2083⟩,⟨(R u56 (R u24 Z2850 24) 56),(R Z6508 u108 108),(R u56 (R u24 Z2850 24) 56),(R u56 (R u24 Z2850 24) 56)⟩⟩,⟨⟨(R Z507 u76 76),(R Z4428 u32 32),Z7744,(R Z507 u76 76)⟩,⟨(R u93 Z1494 93),Z5298,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u12 Z2249 12),(R (R Z5731 u32 32) u103 103),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u124 Z3093 124),Z6692,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u80 Z806 80),Z4620,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1763,(R Z5403 u20 20),Z1763,Z1763⟩,⟨(R u109 Z2420 109),Z5986,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3465,(R Z6867 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3829,Z7205,(R u65 Z62 65)⟩,⟨Z1140,Z5120,Z1140,Z1140⟩,⟨Z1961,(R Z5530 u23 23),Z1961,Z1961⟩,⟨(R u124 Z2663 124),Z6228,(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4224 u103 103),Z7540,(R Z299 u72 72)⟩,⟨Z1391,(R Z5222 u23 23),Z1391,Z1391⟩,⟨Z2153,Z5641,Z2153,Z2153⟩,⟨Z2953,Z6550,Z2953,Z2953⟩⟩,⟨⟨Z557,Z4487,Z7774,Z557⟩,⟨(R u93 Z1534 93),(R (R Z5325 u20 20) u22 22),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2316 109),Z5773,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u128 Z3195 128),Z6745,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4668,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1818,(R Z5433 u22 22),Z1818,Z1818⟩,⟨(R u128 (R u80 Z2477 80) 128),Z6014,(R u128 (R u80 Z2477 80) 128),(R u128 (R u80 Z2477 80) 128)⟩,⟨Z3572,(R Z6910 u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3876,Z7266,(R u1 Z100 1)⟩,⟨(R Z1199 u88 88),(R (R Z5140 u32 32) u103 103),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1987,(R Z5553 u23 23),Z1987,Z1987⟩,⟨Z2769,Z6360,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z357 8),(R Z4288 u20 20),Z7608,(R u8 Z357 8)⟩,⟨Z1411,Z5245,Z1411,Z1411⟩,⟨(R Z2186 u108 108),Z5671,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u124 Z2987 124),Z6588,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u12 Z585 12),(R Z4531 u32 32),Z7806,(R u12 Z585 12)⟩,⟨(R u93 Z1595 93),(R Z5351 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2333 45),(R Z5818 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u128 Z3300 128),(R Z6772 u108 108),(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨Z933,(R Z5057 u20 20),Z933,Z933⟩,⟨Z1834,(R Z5453 u22 22),Z1834,Z1834⟩,⟨(R u113 Z2518 113),Z6068,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3651,Z7013,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u12 (R u8 Z159 8) 12),(R Z4136 u23 23),Z7345,(R u12 (R u8 Z159 8) 12)⟩,⟨Z1327,(R Z5170 u103 103),Z1327,Z1327⟩,⟨(R u56 (R u8 Z2040 8) 56),(R Z5580 u23 23),(R u56 (R u8 Z2040 8) 56),(R u56 (R u8 Z2040 8) 56)⟩,⟨(R u56 Z2793 56),Z6412,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z459,(R Z4364 u22 22),(R Z7713 u108 108),Z459⟩,⟨(R u29 Z1468 29),Z5270,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2229,(R (R Z5709 u32 32) u103 103),Z2229,Z2229⟩,⟨(R u124 Z3030 124),(R Z6632 u108 108),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u80 Z708 80),Z4567,(R u80 Z708 80),(R u80 Z708 80)⟩,⟨Z1730,(R Z5375 u20 20),Z1730,Z1730⟩,⟨(R u109 Z2365 109),Z5878,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3385,Z6843,Z3385,Z3385⟩⟩,⟨⟨Z984,(R Z5081 u20 20),Z984,Z984⟩,⟨Z1860,(R Z5479 u22 22),Z1860,Z1860⟩,⟨(R u113 Z2552 113),Z6120,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3716,Z7084,Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3724,Z7089,(R u1 Z18 1)⟩,⟨Z1018,(R (R Z5088 u22 22) u23 23),Z1018,Z1018⟩,⟨(R Z1868 u108 108),(R Z5488 u22 22),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2557 113),Z6134,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z190 u72 72),(R Z4147 u32 32),(R Z7355 u108 108),(R Z190 u72 72)⟩,⟨Z1336,Z5178,Z1336,Z1336⟩,⟨(R u56 Z2047 56),Z5592,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R (R Z2834 u103 103) u120 120),(R Z6424 u108 108),(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u12 Z475 12),(R Z4384 u23 23),Z7725,(R u12 Z475 12)⟩,⟨(R u29 Z1483 29),Z5279,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2235,(R Z5716 u32 32),Z2235,Z2235⟩,⟨(R u124 Z3035 124),(R Z6644 u108 108),(R u124 Z3035 124),(R u124 Z3035 124)⟩⟩,⟨⟨Z722,Z4584,Z722,Z722⟩,⟨Z1750,(R Z5383 u20 20),Z1750,Z1750⟩,⟨(R u45 Z2385 45),Z5954,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3434,Z6853,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z35,Z3765,(R Z7152 u108 108),Z35⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z5106 u23 23),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1945,(R Z5515 u23 23),Z1945,Z1945⟩,⟨(R u113 Z2605 113),Z6196,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z282,(R Z4200 u23 23),(R Z7494 u108 108),Z282⟩,⟨Z1360,(R Z5209 u22 22),Z1360,Z1360⟩,⟨(R u109 Z2116 109),Z5619,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R (R u56 Z2861 56) u64 64),Z6524,(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R u12 Z513 12),Z4451,(R Z7751 u108 108),(R u12 Z513 12)⟩,⟨(R u93 Z1499 93),Z5312,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u12 Z2260 12),(R Z5738 u32 32),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6718,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),(R Z4631 u103 103),(R u80 (R (R Z825 u72 72) u76 76) 80),(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨Z1788,(R (R Z5418 u22 22) u23 23),Z1788,Z1788⟩,⟨Z2446,Z5996,Z2446,Z2446⟩,⟨Z3495,Z6876,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3850,Z7240,(R u65 Z67 65)⟩,⟨Z1146,(R Z5127 u32 32),Z1146,Z1146⟩,⟨Z1967,(R (R Z5535 u23 23) u32 32),Z1967,Z1967⟩,⟨(R Z2677 u120 120),Z6260,(R Z2677 u120 120),(R Z2677 u120 120)⟩⟩,⟨⟨(R Z326 u23 23),Z4247,(R Z7549 u108 108),(R Z326 u23 23)⟩,⟨Z1400,(R Z5228 u23 23),Z1400,Z1400⟩,⟨Z2161,(R Z5653 u32 32),Z2161,Z2161⟩,⟨(R Z2969 u60 60),Z6564,(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4514 u32 32),Z7782,(R Z562 u76 76)⟩,⟨(R u29 Z1566 29),(R (R Z5331 u20 20) u23 23),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2321 109),(R Z5791 u103 103),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3234 u64 64),Z6755,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z920,Z4687,Z920,Z920⟩,⟨Z1823,(R Z5438 u22 22),Z1823,Z1823⟩,⟨(R u113 Z2507 113),Z6024,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3613,Z6950,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3881,(R Z7272 u108 108),(R u65 Z115 65)⟩,⟨(R u93 Z1286 93),(R Z5147 u32 32),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2001,(R (R Z5560 u23 23) u103 103),Z2001,Z2001⟩,⟨Z2780,Z6370,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z366 8),(R (R Z4316 u22 22) u23 23),Z7689,(R u8 Z366 8)⟩,⟨Z1440,Z5253,Z1440,Z1440⟩,⟨Z2194,(R Z5682 u103 103),Z2194,Z2194⟩,⟨Z2997,(R Z6603 u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),(R Z4546 u32 32),Z7813,(R (R u12 Z591 12) u16 16)⟩,⟨Z1659,(R Z5362 u20 20),Z1659,Z1659⟩,⟨(R u45 Z2338 45),(R Z5827 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u128 (R Z3314 u120 120) 128),Z6813,(R u128 (R Z3314 u120 120) 128),(R u128 (R Z3314 u120 120) 128)⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z5063,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1840,(R (R Z5458 u22 22) u32 32),Z1840,Z1840⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3671,Z7039,Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3737,(R Z7121 u108 108),(R u65 Z22 65)⟩,⟨Z1025,(R Z5092 u22 22),Z1025,Z1025⟩,⟨(R u45 Z1873 45),(R Z5494 u22 22),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2577 49),(R Z6142 u108 108),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z194,(R Z4159 u103 103),Z7364,Z194⟩,⟨Z1345,Z5186,Z1345,Z1345⟩,⟨Z2067,(R Z5598 u32 32),Z2067,Z2067⟩,⟨(R (R Z2838 u103 103) u120 120),Z6434,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨Z492,(R Z4403 u23 23),Z7736,Z492⟩,⟨(R u93 Z1487 93),(R Z5286 u103 103),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2239 u108 108),(R Z5720 u32 32),(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R u124 Z3080 124),Z6660,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4592 u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1754,(R (R Z5391 u20 20) u103 103),Z1754,Z1754⟩,⟨(R u45 Z2395 45),Z5964,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3455,Z6859,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3773,Z7165,(R u1 Z39 1)⟩,⟨(R u93 Z1082 93),(R Z5110 u23 23),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1950,(R (R Z5521 u23 23) u32 32),Z1950,Z1950⟩,⟨(R u113 Z2615 113),(R Z6207 u108 108),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z292,(R Z4210 u32 32),Z7517,Z292⟩,⟨Z1380,(R Z5213 u22 22),Z1380,Z1380⟩,⟨Z2133,(R Z5627 u103 103),Z2133,Z2133⟩,⟨(R u113 Z2927 113),Z6538,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u12 Z522 12),Z4467,Z7760,(R u12 Z522 12)⟩,⟨(R u93 Z1527 93),(R (R (R Z5316 u20 20) u22 22) u32 32),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2299 45),(R Z5746 u32 32),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6725,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4647 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1800,(R (R (R Z5423 u22 22) u23 23) u103 103),Z1800,Z1800⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6002 u108 108),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3503,Z6890,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3857,Z7244,(R u65 Z71 65)⟩,⟨Z1190,Z5131,Z1190,Z1190⟩,⟨Z1972,(R (R Z5541 u23 23) u32 32),Z1972,Z1972⟩,⟨(R u113 Z2714 113),Z6274,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z4258 u20 20) u23 23),Z7588,(R (R Z348 u72 72) u103 103)⟩,⟨Z1404,(R Z5234 u23 23),Z1404,Z1404⟩,⟨Z2179,(R Z5657 u32 32),Z2179,Z2179⟩,⟨(R u124 Z2975 124),(R Z6574 u108 108),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u12 Z569 12),(R (R Z4522 u32 32) u103 103),(R Z7798 u108 108),(R u12 Z569 12)⟩,⟨(R u93 Z1582 93),(R (R Z5339 u20 20) u23 23),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u109 Z2325 109),Z5797,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3254,Z6759,Z3254,Z3254⟩⟩,⟨⟨Z924,Z4702,Z924,Z924⟩,⟨Z1827,(R Z5444 u22 22),Z1827,Z1827⟩,⟨(R u113 Z2511 113),Z6036,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3639,Z6987,Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,Z7285,(R u65 Z125 65)⟩,⟨(R u93 Z1299 93),Z5158,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2032,(R Z5567 u23 23),Z2032,Z2032⟩,⟨(R Z2784 u120 120),Z6382,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4332 u22 22),(R Z7698 u108 108),(R u65 Z434 65)⟩,⟨(R u124 Z1446 124),(R (R Z5260 u32 32) u103 103),(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨Z2203,Z5693,Z2203,Z2203⟩,⟨Z3018,Z6610,Z3018,Z3018⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4551 u32 32),(R Z7821 u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5366 u20 20) u32 32),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u109 Z2358 109),Z5845,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3327,Z6833,Z3327,Z3327⟩⟩,⟨⟨Z969,(R (R Z5073 u20 20) u22 22),Z969,Z969⟩,⟨Z1847,(R Z5466 u22 22),Z1847,Z1847⟩,⟨(R u49 Z2528 49),Z6102,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3680,Z7054,Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3756,Z7135,(R u65 Z26 65)⟩,⟨Z1035,(R Z5096 u22 22),Z1035,Z1035⟩,⟨(R u109 Z1917 109),(R Z5502 u22 22),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u49 Z2587 49),Z6154,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u65 Z227 65),Z4171,Z7374,(R u65 Z227 65)⟩,⟨Z1350,(R Z5195 u20 20),Z1350,Z1350⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),(R Z5602 u32 32),(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨(R u56 (R u24 Z2844 24) 56),Z6496,(R u56 (R u24 Z2844 24) 56),(R u56 (R u24 Z2844 24) 56)⟩⟩,⟨⟨Z504,(R Z4420 u23 23),(R Z7741 u108 108),Z504⟩,⟨(R u93 Z1491 93),Z5293,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2244,(R (R Z5726 u32 32) u103 103),Z2244,Z2244⟩,⟨(R u124 Z3087 124),Z6676,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨(R u80 Z758 80),Z4603,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1760,(R Z5398 u20 20),Z1760,Z1760⟩,⟨(R u109 Z2409 109),Z5976,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3462,(R Z6864 u108 108),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3799,Z7182,(R u1 Z43 1)⟩,⟨Z1128,(R Z5116 u32 32),Z1128,Z1128⟩,⟨Z1956,(R Z5525 u23 23),Z1956,Z1956⟩,⟨Z2628,Z6216,Z2628,Z2628⟩⟩,⟨⟨(R Z296 u72 72),Z4219,Z7531,(R Z296 u72 72)⟩,⟨Z1385,(R Z5217 u22 22),Z1385,Z1385⟩,⟨Z2150,Z5636,Z2150,Z2150⟩,⟨(R u113 Z2939 113),(R Z6544 u108 108),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z554,(R Z4472 u32 32),Z7771,Z554⟩,⟨(R u93 Z1531 93),(R (R Z5320 u20 20) u22 22),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),(R Z5763 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3181 u64 64),Z6737,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4655,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1814 u103 103),(R (R Z5429 u22 22) u23 23),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u80 Z2470 80),Z6008,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3563,Z6906,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3873,Z7257,(R u1 Z91 1)⟩,⟨(R Z1196 u88 88),Z5137,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1976,(R Z5549 u23 23),Z1976,Z1976⟩,⟨(R u56 Z2736 56),Z6286,(R u56 Z2736 56),(R u56 Z2736 56)⟩⟩,⟨⟨(R Z352 u103 103),(R Z4276 u20 20),(R Z7598 u108 108),(R Z352 u103 103)⟩,⟨Z1408,Z5238,Z1408,Z1408⟩,⟨(R Z2183 u108 108),Z5665,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u124 Z2984 124),Z6582,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4527 u32 32),Z7803,(R u12 Z579 12)⟩,⟨(R u93 Z1592 93),(R Z5345 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2330 45),Z5809,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u128 Z3294 128),Z6769,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z928,Z4708,Z928,Z928⟩,⟨Z1831,(R Z5448 u22 22),Z1831,Z1831⟩,⟨(R u113 Z2515 113),Z6058,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3645,Z7010,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4123,Z7318,(R u65 Z129 65)⟩,⟨Z1321,Z5164,Z1321,Z1321⟩,⟨(R u8 Z2037 8),(R Z5575 u23 23),(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u56 Z2789 56),Z6396,(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4350 u22 22),Z7706,(R u65 Z447 65)⟩,⟨(R u124 Z1454 124),(R Z5266 u32 32),(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨Z2210,Z5701,Z2210,Z2210⟩,⟨(R u124 Z3026 124),Z6620,(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4560 u103 103),Z7835,(R Z693 u16 16)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5372 u20 20) u32 32),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u109 Z2362 109),Z5856,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3335,Z6840,Z3335,Z3335⟩⟩,⟨⟨Z979,(R (R Z5077 u20 20) u32 32),Z979,Z979⟩,⟨Z1854,(R Z5474 u22 22),Z1854,Z1854⟩,⟨(R u49 Z2532 49),Z6114,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3708,(R Z7061 u108 108),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3761,Z7147,(R u65 Z30 65)⟩,⟨Z1039,(R Z5102 u23 23),Z1039,Z1039⟩,⟨Z1936,(R Z5511 u23 23),Z1936,Z1936⟩,⟨(R u49 Z2591 49),Z6180,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u8 Z249 8),Z4187,Z7386,(R u8 Z249 8)⟩,⟨Z1356,(R Z5202 u20 20),Z1356,Z1356⟩,⟨(R u45 Z2084 45),Z5611,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u56 Z2852 56),Z6512,(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R Z508 u76 76),Z4435,Z7745,(R Z508 u76 76)⟩,⟨(R u93 Z1495 93),Z5301,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u12 Z2251 12),(R Z5732 u32 32),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u128 (R u124 Z3096 124) 128),Z6704,(R u128 (R u124 Z3096 124) 128),(R u128 (R u124 Z3096 124) 128)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4623 u103 103),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1765,(R Z5407 u20 20),Z1765,Z1765⟩,⟨(R u109 Z2421 109),Z5988,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3467,Z6869,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,Z7207,(R u65 Z63 65)⟩,⟨(R Z1142 u88 88),Z5121,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,(R Z5531 u23 23),Z1962,Z1962⟩,⟨Z2664,Z6240,Z2664,Z2664⟩⟩,⟨⟨Z300,Z4227,Z7541,Z300⟩,⟨Z1392,(R Z5223 u23 23),Z1392,Z1392⟩,⟨Z2156,Z5642,Z2156,Z2156⟩,⟨Z2963,Z6552,Z2963,Z2963⟩⟩,⟨⟨Z558,Z4495,(R Z7776 u108 108),Z558⟩,⟨(R u93 Z1535 93),(R (R Z5326 u20 20) u22 22),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2317 109),Z5774,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3209,Z6746,Z3209,Z3209⟩⟩,⟨⟨Z883,Z4671,Z883,Z883⟩,⟨Z1819,(R Z5434 u22 22),Z1819,Z1819⟩,⟨(R u128 (R u80 Z2481 80) 128),Z6016,(R u128 (R u80 Z2481 80) 128),(R u128 (R u80 Z2481 80) 128)⟩,⟨Z3575,Z6912,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3877,Z7267,(R u1 Z101 1)⟩,⟨Z1200,(R Z5141 u32 32),Z1200,Z1200⟩,⟨Z1990,(R Z5554 u23 23),Z1990,Z1990⟩,⟨Z2770,Z6362,Z2770,Z2770⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),(R Z4292 u20 20),Z7610,(R u24 (R u8 Z359 8) 24)⟩,⟨Z1412,Z5246,Z1412,Z1412⟩,⟨Z2187,(R Z5672 u103 103),Z2187,Z2187⟩,⟨(R u124 Z2988 124),Z6592,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4532 u32 32),Z7808,(R (R u12 Z586 12) u16 16)⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5352 u20 20) u32 32),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u45 Z2334 45),(R Z5821 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u128 (R u124 Z3302 124) 128),Z6773,(R u128 (R u124 Z3302 124) 128),(R u128 (R u124 Z3302 124) 128)⟩⟩,⟨⟨Z934,(R Z5058 u22 22),Z934,Z934⟩,⟨Z1835,(R (R Z5454 u22 22) u32 32),Z1835,Z1835⟩,⟨(R u113 Z2519 113),Z6070,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3653,Z7014,Z3653,Z3653⟩⟩⟩,⟨⟨⟨Z177,Z4139,(R Z7346 u108 108),Z177⟩,⟨Z1328,(R Z5171 u103 103),Z1328,Z1328⟩,⟨(R u8 Z2043 8),(R Z5586 u23 23),(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u56 Z2795 56),Z6414,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨(R u12 Z460 12),(R Z4376 u23 23),(R Z7716 u108 108),(R u12 Z460 12)⟩,⟨(R u29 Z1471 29),Z5272,(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨Z2230,(R Z5710 u32 32),Z2230,Z2230⟩,⟨(R u124 Z3031 124),(R Z6633 u108 108),(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u80 Z710 80),Z4568,(R u80 Z710 80),(R u80 Z710 80)⟩,⟨Z1733,(R Z5376 u20 20),Z1733,Z1733⟩,⟨Z2381,Z5886,Z2381,Z2381⟩,⟨Z3395,Z6848,Z3395,Z3395⟩⟩,⟨⟨Z985,(R Z5082 u20 20),Z985,Z985⟩,⟨Z1863,(R Z5480 u22 22),Z1863,Z1863⟩,⟨(R u113 Z2553 113),Z6126,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3718,Z7085,Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3726,Z7092,(R u65 Z19 65)⟩,⟨Z1019,(R Z5089 u22 22),Z1019,Z1019⟩,⟨(R Z1869 u108 108),(R Z5489 u22 22),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2558 113),Z6136,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4148 u32 32),Z7357,(R Z191 u76 76)⟩,⟨Z1341,Z5181,Z1341,Z1341⟩,⟨(R u8 Z2048 8),Z5593,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R Z2835 u120 120),Z6428,(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z476,(R (R Z4392 u23 23) u103 103),Z7733,Z476⟩,⟨(R u93 Z1484 93),Z5280,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R Z2236 u108 108),(R (R Z5717 u32 32) u103 103),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3044,(R Z6648 u108 108),Z3044,Z3044⟩⟩,⟨⟨Z724,Z4587,Z724,Z724⟩,⟨Z1751,(R Z5385 u20 20),Z1751,Z1751⟩,⟨(R u45 Z2386 45),Z5956,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3451,(R Z6856 u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3767,(R Z7153 u108 108),(R u1 Z36 1)⟩,⟨(R u93 Z1070 93),(R (R Z5107 u23 23) u103 103),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1946,(R Z5516 u23 23),Z1946,Z1946⟩,⟨(R u113 Z2612 113),Z6200,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z283,Z4203,Z7513,Z283⟩,⟨Z1368,(R Z5210 u22 22),Z1368,Z1368⟩,⟨(R u109 Z2121 109),Z5620,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2893,Z6528,Z2893,Z2893⟩⟩,⟨⟨(R u12 Z518 12),Z4452,(R Z7752 u108 108),(R u12 Z518 12)⟩,⟨(R u29 Z1506 29),(R (R (R Z5313 u20 20) u22 22) u23 23),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R Z2263 u60 60),(R Z5741 u32 32),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6720,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),(R Z4632 u103 103),(R u80 (R Z826 u76 76) 80),(R u80 (R Z826 u76 76) 80)⟩,⟨Z1789,(R (R Z5419 u22 22) u23 23),Z1789,Z1789⟩,⟨(R Z2456 u64 64),Z5998,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3496,Z6884,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3852,(R Z7241 u108 108),(R u65 Z68 65)⟩,⟨(R Z1147 u88 88),Z5128,(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1968,(R (R Z5536 u23 23) u32 32),Z1968,Z1968⟩,⟨(R u49 Z2682 49),Z6264,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z340,Z4251,(R Z7550 u108 108),Z340⟩,⟨Z1401,(R Z5229 u23 23),Z1401,Z1401⟩,⟨Z2170,(R Z5654 u32 32),Z2170,Z2170⟩,⟨(R Z2970 u60 60),Z6570,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z563 u76 76),(R Z4515 u32 32),Z7785,(R Z563 u76 76)⟩,⟨(R u29 Z1569 29),(R (R Z5333 u20 20) u23 23),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u109 Z2322 109),(R Z5794 u103 103),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3235 u64 64),Z6756,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z921,Z4688,Z921,Z921⟩,⟨Z1824,(R Z5441 u22 22),Z1824,Z1824⟩,⟨(R u113 Z2508 113),Z6030,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3620,Z6951,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3882,(R Z7273 u108 108),(R u65 Z116 65)⟩,⟨(R u93 Z1287 93),(R Z5149 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2002,(R (R Z5561 u23 23) u103 103),Z2002,Z2002⟩,⟨(R Z2781 u120 120),Z6372,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),(R (R Z4326 u22 22) u32 32),(R Z7690 u108 108),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1441,Z5256,Z1441,Z1441⟩,⟨Z2197,(R Z5685 u103 103),Z2197,Z2197⟩,⟨Z2999,(R Z6604 u108 108),Z2999,Z2999⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4547 u32 32),(R Z7818 u108 108),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5363 u20 20) u32 32),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u45 Z2339 45),(R Z5830 u103 103),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,Z6830,Z3318,Z3318⟩⟩,⟨⟨(R Z960 u20 20),Z5064,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1843,(R (R Z5459 u22 22) u32 32),Z1843,Z1843⟩,⟨(R u49 Z2525 49),Z6082,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3672,Z7042,Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3738,Z7129,(R u65 Z23 65)⟩,⟨Z1029,(R Z5093 u22 22),Z1029,Z1029⟩,⟨Z1894,(R Z5497 u22 22),Z1894,Z1894⟩,⟨(R u49 Z2578 49),Z6146,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4160 u103 103),(R Z7370 u108 108),(R u1 Z207 1)⟩,⟨Z1347,Z5192,Z1347,Z1347⟩,⟨(R (R Z2077 u103 103) u120 120),(R Z5599 u32 32),(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,⟨(R Z2839 u103 103),Z6436,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z495,(R Z4404 u23 23),Z7737,Z495⟩,⟨(R u93 Z1488 93),(R Z5287 u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R Z2240 u108 108),(R Z5723 u32 32),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u124 Z3082 124),Z6664,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨Z750,Z4596,Z750,Z750⟩,⟨Z1755,(R (R Z5392 u20 20) u103 103),Z1755,Z1755⟩,⟨(R u45 Z2396 45),Z5966,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3456,Z6860,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3774,Z7177,(R u1 Z40 1)⟩,⟨(R u93 Z1083 93),(R Z5113 u23 23),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1951,(R Z5522 u23 23),Z1951,Z1951⟩,⟨(R u113 Z2616 113),(R Z6208 u108 108),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z293,(R Z4211 u32 32),Z7522,Z293⟩,⟨Z1381,(R (R Z5214 u22 22) u103 103),Z1381,Z1381⟩,⟨Z2136,(R Z5630 u103 103),Z2136,Z2136⟩,⟨(R u113 Z2928 113),Z6540,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z531,Z4468,Z7761,Z531⟩,⟨(R u93 Z1528 93),(R (R Z5317 u20 20) u22 22),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2302 45),(R Z5752 u32 32),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3158,Z6729,Z3158,Z3158⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4648 u103 103),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1811,(R (R Z5424 u22 22) u23 23),Z1811,Z1811⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6003 u108 108),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3505,Z6893,Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z88,Z3861,Z7248,Z88⟩,⟨Z1191,Z5132,Z1191,Z1191⟩,⟨Z1973,(R (R Z5543 u23 23) u103 103),Z1973,Z1973⟩,⟨(R u113 Z2719 113),Z6276,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R (R Z4260 u20 20) u23 23),Z7589,(R (R Z349 u72 72) u103 103)⟩,⟨Z1405,Z5235,Z1405,Z1405⟩,⟨Z2180,(R Z5658 u32 32),Z2180,Z2180⟩,⟨(R u124 Z2976 124),(R Z6576 u108 108),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u12 Z573 12),(R (R Z4523 u32 32) u103 103),(R Z7799 u108 108),(R u12 Z573 12)⟩,⟨(R u93 Z1583 93),(R Z5340 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u109 Z2326 109),Z5800,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3263,Z6761,Z3263,Z3263⟩⟩,⟨⟨Z925,Z4703,Z925,Z925⟩,⟨Z1828,(R Z5445 u22 22),Z1828,Z1828⟩,⟨(R u113 Z2512 113),Z6038,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3641,Z6993,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3942 u103 103),Z7307,(R u65 Z126 65)⟩,⟨Z1304,Z5159,Z1304,Z1304⟩,⟨(R u56 Z2033 56),(R Z5570 u23 23),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2785,Z6384,Z2785,Z2785⟩⟩,⟨⟨(R u65 Z440 65),(R Z4336 u22 22),Z7700,(R u65 Z440 65)⟩,⟨(R u124 Z1448 124),(R Z5261 u32 32),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2204,Z5696,Z2204,Z2204⟩,⟨(R Z3020 u60 60),Z6612,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4552 u32 32),(R Z7823 u108 108),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5367 u20 20) u32 32),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u109 Z2359 109),Z5846,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3328,Z6834,Z3328,Z3328⟩⟩,⟨⟨Z970,(R (R Z5074 u20 20) u23 23),Z970,Z970⟩,⟨Z1848,(R Z5468 u22 22),Z1848,Z1848⟩,⟨(R u49 Z2529 49),Z6104,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3682,Z7057,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3758,(R Z7138 u108 108),(R u65 Z27 65)⟩,⟨(R Z1036 u88 88),(R Z5097 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z1920 u103 103),(R Z5508 u22 22),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2588 49),Z6156,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4172,Z7375,(R u65 Z233 65)⟩,⟨Z1353,(R Z5196 u20 20),Z1353,Z1353⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),(R Z5603 u32 32),(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨(R u56 Z2846 56),Z6500,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z505,(R Z4426 u32 32),Z7742,Z505⟩,⟨(R u93 Z1492 93),Z5296,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u12 Z2246 12),(R (R Z5727 u32 32) u103 103),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u128 (R u124 Z3089 124) 128),Z6678,(R u128 (R u124 Z3089 124) 128),(R u128 (R u124 Z3089 124) 128)⟩⟩,⟨⟨(R u80 Z759 80),Z4604,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨Z1761,(R Z5401 u20 20),Z1761,Z1761⟩,⟨(R u109 Z2411 109),Z5978,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3463,(R Z6865 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3800,Z7185,(R u1 Z44 1)⟩,⟨Z1138,Z5118,Z1138,Z1138⟩,⟨Z1957,(R Z5526 u23 23),Z1957,Z1957⟩,⟨(R (R Z2652 u20 20) u60 60),Z6220,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z297 u72 72),Z4220,(R Z7532 u108 108),(R Z297 u72 72)⟩,⟨Z1386,(R Z5220 u22 22),Z1386,Z1386⟩,⟨Z2151,Z5637,Z2151,Z2151⟩,⟨Z2942,Z6546,Z2942,Z2942⟩⟩,⟨⟨Z555,Z4475,Z7772,Z555⟩,⟨(R u93 Z1532 93),(R (R Z5321 u20 20) u22 22),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),(R Z5767 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3182 u64 64),Z6740,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4656,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1815,(R (R Z5430 u22 22) u23 23),Z1815,Z1815⟩,⟨(R u128 (R u80 Z2471 80) 128),Z6010,(R u128 (R u80 Z2471 80) 128),(R u128 (R u80 Z2471 80) 128)⟩,⟨Z3564,Z6907,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3874,(R Z7258 u108 108),(R u1 Z92 1)⟩,⟨(R Z1197 u88 88),(R Z5138 u32 32),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1983,(R Z5550 u23 23),Z1983,Z1983⟩,⟨(R u56 Z2748 56),Z6288,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨(R u8 Z354 8),(R Z4277 u20 20),(R Z7605 u108 108),(R u8 Z354 8)⟩,⟨Z1409,Z5241,Z1409,Z1409⟩,⟨(R Z2184 u108 108),Z5667,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u124 Z2985 124),Z6584,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u12 Z580 12),(R Z4528 u32 32),Z7804,(R u12 Z580 12)⟩,⟨(R u93 Z1593 93),(R Z5347 u20 20),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2331 45),Z5810,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u128 (R u124 Z3296 124) 128),Z6770,(R u128 (R u124 Z3296 124) 128),(R u128 (R u124 Z3296 124) 128)⟩⟩,⟨⟨Z929,Z4731,Z929,Z929⟩,⟨Z1832,(R Z5449 u22 22),Z1832,Z1832⟩,⟨(R u113 Z2516 113),Z6060,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3647,Z7011,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4132 u22 22),Z7324,(R u65 Z130 65)⟩,⟨Z1322,(R Z5166 u103 103),Z1322,Z1322⟩,⟨(R u56 Z2038 56),(R Z5576 u23 23),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u56 Z2790 56),Z6408,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4351 u22 22),Z7707,(R u65 Z452 65)⟩,⟨(R u124 Z1457 124),(R Z5267 u32 32),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨Z2211,Z5707,Z2211,Z2211⟩,⟨(R u124 Z3028 124),Z6624,(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R Z694 u16 16),Z4563,Z7846,(R Z694 u16 16)⟩,⟨Z1712,(R Z5373 u20 20),Z1712,Z1712⟩,⟨(R u109 Z2363 109),Z5862,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3337,(R Z6841 u108 108),Z3337,Z3337⟩⟩,⟨⟨Z980,(R Z5078 u20 20),Z980,Z980⟩,⟨Z1856,(R Z5475 u22 22),Z1856,Z1856⟩,⟨(R u113 Z2549 113),Z6116,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3710,Z7066,Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3762,Z7148,(R u65 Z31 65)⟩,⟨(R Z1040 u88 88),(R Z5103 u23 23),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1937,(R Z5512 u23 23),Z1937,Z1937⟩,⟨(R u113 Z2602 113),Z6184,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u8 Z258 8),Z4188,Z7390,(R u8 Z258 8)⟩,⟨Z1357,(R Z5203 u20 20),Z1357,Z1357⟩,⟨Z2107,Z5612,Z2107,Z2107⟩,⟨(R u56 (R u24 Z2853 24) 56),Z6514,(R u56 (R u24 Z2853 24) 56),(R u56 (R u24 Z2853 24) 56)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4439 u103 103),Z7746,(R Z509 u76 76)⟩,⟨(R u93 Z1496 93),Z5302,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2253,(R Z5733 u32 32),Z2253,Z2253⟩,⟨(R u124 (R Z3102 u108 108) 124),Z6713,(R u124 (R Z3102 u108 108) 124),(R u124 (R Z3102 u108 108) 124)⟩⟩,⟨⟨(R u80 Z813 80),(R Z4624 u103 103),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨Z1770,(R Z5410 u20 20),Z1770,Z1770⟩,⟨(R u109 Z2424 109),Z5990,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3488,Z6870,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3843,(R Z7208 u108 108),(R u65 Z64 65)⟩,⟨(R Z1143 u88 88),Z5122,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1963,(R (R Z5532 u23 23) u32 32),Z1963,Z1963⟩,⟨(R u124 Z2668 124),Z6244,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u8 Z302 8),Z4231,Z7542,(R u8 Z302 8)⟩,⟨Z1394,(R (R Z5224 u23 23) u32 32),Z1394,Z1394⟩,⟨Z2157,Z5645,Z2157,Z2157⟩,⟨Z2964,Z6554,Z2964,Z2964⟩⟩,⟨⟨(R Z559 u76 76),Z4507,(R Z7777 u108 108),(R Z559 u76 76)⟩,⟨(R u93 Z1536 93),(R (R Z5327 u20 20) u23 23),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2318 109),Z5781,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3211,Z6748,Z3211,Z3211⟩⟩,⟨⟨(R (R Z905 u20 20) u22 22),Z4672,(R (R Z905 u20 20) u22 22),(R (R Z905 u20 20) u22 22)⟩,⟨Z1820,(R (R Z5435 u22 22) u103 103),Z1820,Z1820⟩,⟨(R u49 Z2492 49),Z6018,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3585,Z6921,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3878,Z7268,(R u1 Z102 1)⟩,⟨Z1254,(R Z5142 u32 32),Z1254,Z1254⟩,⟨Z1996,(R Z5557 u23 23),Z1996,Z1996⟩,⟨Z2777,Z6364,Z2777,Z2777⟩⟩,⟨⟨(R u8 Z360 8),(R Z4295 u20 20),Z7618,(R u8 Z360 8)⟩,⟨Z1413,(R Z5247 u32 32),Z1413,Z1413⟩,⟨(R Z2188 u108 108),Z5675,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2989,Z6596,Z2989,Z2989⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),(R Z4534 u32 32),Z7809,(R (R u12 Z587 12) u16 16)⟩,⟨(R u80 Z1644 80),(R Z5353 u20 20),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u45 Z2335 45),(R Z5822 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u128 (R u124 Z3303 124) 128),Z6774,(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z936,(R Z5059 u23 23),Z936,Z936⟩,⟨Z1836,(R (R Z5455 u22 22) u32 32),Z1836,Z1836⟩,⟨(R u113 Z2521 113),(R Z6074 u108 108),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3656,(R Z7017 u108 108),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z183,Z4143,Z7348,Z183⟩,⟨Z1330,Z5173,Z1330,Z1330⟩,⟨(R u56 Z2044 56),(R Z5587 u32 32),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z2801,Z6416,Z2801,Z2801⟩⟩,⟨⟨Z465,(R (R Z4378 u23 23) u32 32),Z7718,Z465⟩,⟨(R u29 Z1473 29),Z5275,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2231,(R Z5711 u32 32),Z2231,Z2231⟩,⟨(R u124 Z3032 124),(R Z6634 u108 108),(R u124 Z3032 124),(R u124 Z3032 124)⟩⟩,⟨⟨(R u80 Z711 80),Z4571,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨Z1735,(R Z5377 u20 20),Z1735,Z1735⟩,⟨Z2382,Z5890,Z2382,Z2382⟩,⟨Z3399,(R Z6849 u108 108),Z3399,Z3399⟩⟩,⟨⟨Z986,(R Z5083 u20 20),Z986,Z986⟩,⟨(R Z1865 u108 108),(R (R Z5483 u22 22) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2554 113),Z6128,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3719,Z7086,Z3719,Z3719⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37164 ok37164)
