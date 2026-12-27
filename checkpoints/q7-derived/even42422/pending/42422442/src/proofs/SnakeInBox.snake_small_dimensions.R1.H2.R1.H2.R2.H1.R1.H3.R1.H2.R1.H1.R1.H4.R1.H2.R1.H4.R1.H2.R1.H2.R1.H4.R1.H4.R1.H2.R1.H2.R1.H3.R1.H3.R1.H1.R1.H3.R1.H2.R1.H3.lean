import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s36454 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2072701) (lf 7305739392490930634764) (lf 57349)) (node (lf 7181000715) (lf 2031651) (lf 1044936275599589432) (lf 7181000715)) (node (lf 127008023044231) (lf 117659958689846) (lf 127008023044231) (lf 127008023044231)) (node (lf 15101305041) (lf 9298167931624653324364) (lf 15101305041) (lf 15101305041))) (node (node (lf 9597722763) (lf 3490077) (lf 1071953477867782192) (lf 9597722763)) (node (lf 62125695688749) (lf 918841537910636588) (lf 62125695688749) (lf 62125695688749)) (node (lf 990906280989769868) (lf 1116992773615435804) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16040911015) (lf 108862054187078) (lf 16040911015) (lf 16040911015))) (node (node (lf 99516339626117) (lf 3342663) (lf 7969885233938512265236) (lf 99516339626117)) (node (lf 65424767508503) (lf 918844288233209928) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 8855446048566051340318) (lf 134704738771155) (lf 134704738771155)) (node (lf 8855504637150434525356) (lf 1044943973456347206) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 123158188507292) (lf 3482023) (lf 9002803831672416895012) (lf 123158188507292)) (node (lf 4094074925) (lf 109961632350236) (lf 4094074925) (lf 4094074925)) (node (lf 778333) (lf 9298167915131978907694) (lf 778333) (lf 778333)) (node (lf 13724936101522781798484) (lf 1071931485487398920) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 1204363) (lf 8389533793) (lf 9003056020057410568204) (lf 1204363)) (node (lf 90673421184014633310388236) (lf 878307490923020316) (lf 1062963868517138500) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 116561655005256) (lf 57729259986953) (lf 57729259986953)) (node (lf 1876163) (lf 9298240000213807661152) (lf 1876163) (lf 1876163))) (node (node (lf 95118293049483) (lf 3260711) (lf 134149948997700) (lf 95118293049483)) (node (lf 16174686381) (lf 1008913530592428078) (lf 16174686381) (lf 16174686381)) (node (lf 12322920488879339946054) (lf 9298122869240100470812) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 136905372803301) (lf 747682760361295894) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 100615985488019) (lf 3424597) (lf 7674593214670058078230) (lf 100615985488019)) (node (lf 135802505322647) (lf 136353132675139) (lf 135802505322647) (lf 135802505322647)) (node (lf 65426780905495) (lf 7896026213243641315372) (lf 65426780905495) (lf 65426780905495)) (node (lf 1080995317913796782) (lf 630578719186059272) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88255274414894044026257412) (lf 3441021) (lf 9076734923155465437220) (lf 88255274414894044026257412)) (node (lf 9298023808193998979228) (lf 10603839518) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1826971) (lf 8855446060660679245876) (lf 1826971) (lf 1826971)) (node (lf 139104664461493) (lf 8707908112678497615880) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1071939184216621078) (lf 9463472261)) (node (lf 8707655931444491223180) (lf 136352529350684) (lf 9002983994349209714758) (lf 8707655931444491223180)) (node (lf 128106595147913) (lf 16107044942) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 936833943771676680) (lf 7047258181) (lf 7047258181))) (node (node (lf 86871016292486) (lf 3522869) (lf 1062977064938602600) (lf 86871016292486)) (node (lf 33538930286629) (lf 100060793167926) (lf 33538930286629) (lf 33538930286629)) (node (lf 7583965257) (lf 6715425577628246376478) (lf 7583965257) (lf 7583965257)) (node (lf 15772246187) (lf 1062939682415673380) (lf 15772246187) (lf 15772246187))) (node (node (lf 1269907) (lf 3391835) (lf 9076590800270807924758) (lf 1269907)) (node (lf 136901614297269) (lf 136353670258772) (lf 136901614297269) (lf 136901614297269)) (node (lf 135804653068487) (lf 8265060173910305767468) (lf 135804653068487) (lf 135804653068487)) (node (lf 7584161841) (lf 6124985639985762959368) (lf 7584161841) (lf 7584161841))) (node (node (lf 15503581351) (lf 11677491246) (lf 1098969576328691750) (lf 15503581351)) (node (lf 1564847) (lf 123156845821996) (lf 1564847) (lf 1564847)) (node (lf 15101305045) (lf 918839882334961728) (lf 15101305045) (lf 15101305045)) (node (lf 136905775538391) (lf 6051198665889813790732) (lf 136905775538391) (lf 136905775538391)))) (node (node (node (lf 13355786375) (lf 3375377) (lf 91268995121190) (lf 13355786375)) (node (lf 131403519221927) (lf 954849988058832926) (lf 131403519221927) (lf 131403519221927)) (node (lf 1053954476615417994) (lf 138554572243056) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7449944167) (lf 936833944040112140) (lf 7449944167) (lf 7449944167))) (node (node (lf 10134659219) (lf 3440961) (lf 6494001592850987663380) (lf 10134659219)) (node (lf 101716973625493) (lf 954868679756505152) (lf 101716973625493) (lf 101716973625493)) (node (lf 14295916691) (lf 7896071241543333707806) (lf 14295916691) (lf 14295916691)) (node (lf 132507057873069) (lf 1107982275759226928) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 1302559) (lf 3424615) (lf 8560226081394077073430) (lf 1302559)) (node (lf 1564861) (lf 1135030259721961539) (lf 1564861) (lf 1564861)) (node (lf 1549291054346977352) (lf 7527136368864564609070) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 1085498367919390896) (lf 747672309497905160) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 15637815461) (lf 1335374) (lf 936845484885573680) (lf 15637815461)) (node (lf 1663171) (lf 100067638165556) (lf 1663171) (lf 1663171)) (node (lf 6376054815) (lf 1117024661869035584) (lf 6376054815) (lf 6376054815)) (node (lf 136905775554745) (lf 8707601870102859120652) (lf 136905775554745) (lf 136905775554745))))) (node (node (node (node (lf 286727) (lf 139104597410012) (lf 936825693676273676) (lf 286727)) (node (lf 11745452171) (lf 16912769148) (lf 8560226100085774745656) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 138550679928886) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 876645) (lf 1080981565829988430) (lf 876645) (lf 876645))) (node (node (lf 13624270987) (lf 3440927) (lf 936849887092932664) (lf 13624270987)) (node (lf 4362477613) (lf 1080971124496269356) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815628) (lf 1116998271173656604) (lf 1062970472298815628) (lf 1062970472298815628)) (node (lf 9076870068535266164902) (lf 118757658837080) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 810733704834072708) (lf 3457357) (lf 6125057705276382412822) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 1080973869248479299) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771093) (lf 1135043456143425566) (lf 134704738771093) (lf 134704738771093)) (node (lf 1957999) (lf 1044949473161969744) (lf 1957999) (lf 1957999))) (node (node (lf 303139) (lf 3277173) (lf 936838887815807012) (lf 303139)) (node (lf 8389107757) (lf 117658213859356) (lf 8389107757) (lf 8389107757)) (node (lf 778315) (lf 8855301945472603127860) (lf 778315) (lf 778315)) (node (lf 136905641320661) (lf 8560181037701221892104) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1597587) (lf 211114554949696) (lf 792714907807514644) (lf 1597587)) (node (lf 130304007577771) (lf 918841536836894748) (lf 1044953867785797700) (lf 130304007577771)) (node (lf 57730333745221) (lf 16644636744) (lf 57730333745221) (lf 57730333745221)) (node (lf 1892547) (lf 96767426125872) (lf 1892547) (lf 1892547))) (node (node (lf 112710479093893) (lf 3391789) (lf 1062958373240930374) (lf 112710479093893)) (node (lf 1466419) (lf 900827139937992756) (lf 1466419) (lf 1466419)) (node (lf 62127843434573) (lf 1117024659453116444) (lf 62127843434573) (lf 62127843434573)) (node (lf 15638241481) (lf 828747553654112278) (lf 15638241481) (lf 15638241481))) (node (node (lf 819742003734659206) (lf 3408215) (lf 8781397859094644441110) (lf 819742003734659206)) (node (lf 9076653869361651925142) (lf 116553870327875) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511405016791359471638) (lf 7379562415175108132908) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 7584211049) (lf 8707493781512778776584) (lf 7584211049) (lf 7584211049))) (node (node (lf 12148056197) (lf 3178881) (lf 792724798446108710) (lf 12148056197)) (node (lf 4362592287) (lf 131951999451166) (lf 4362592287) (lf 4362592287)) (node (lf 999920077649821850) (lf 1116998272918487094) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 9298276040563618513076) (lf 666610819571810316) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 11074117765) (lf 3514795) (lf 792723703900536868) (lf 11074117765)) (node (lf 1433647) (lf 774706001822973982) (lf 9002983999846767853648) (lf 1433647)) (node (lf 128107668906121) (lf 123159530176596) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315693605) (lf 1071941932593037320) (lf 7315693605) (lf 7315693605))) (node (node (lf 783713206178758790) (lf 3178809) (lf 6051207677487115059220) (lf 783713206178758790)) (node (lf 64325255864341) (lf 1080963977066709046) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178579145) (lf 7822230222052832739358) (lf 132505178579145) (lf 132505178579145)) (node (lf 68727060930605) (lf 936839992360697894) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10478164980977407000588) (lf 3539291) (lf 7969822184643240591382) (lf 10478164980977407000588)) (node (lf 12953526453) (lf 1135023662652096579) (lf 12953526453) (lf 12953526453)) (node (lf 8191327264458147414166) (lf 8855401020266358947884) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 132507192107241) (lf 8707529810309797806088) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11879637157) (lf 12214362166) (lf 8707755006783841157158) (lf 11879637157)) (node (lf 11806208975238779568176) (lf 98967723868206) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 14832804045) (lf 963875879145553984) (lf 14832804045) (lf 14832804045)) (node (lf 16712130743) (lf 7305577262904345001996) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 11208417415) (lf 3522833) (lf 1044926382545371174) (lf 11208417415)) (node (lf 131403384971407) (lf 1080950779504255006) (lf 131403384971407) (lf 131403384971407)) (node (lf 44535388872717) (lf 1116979579475705884) (lf 44535388872717) (lf 44535388872717)) (node (lf 7986864231) (lf 1071941932861472780) (lf 7986864231) (lf 7986864231))) (node (node (lf 14161207443) (lf 3547567) (lf 7674638249566820237332) (lf 14161207443)) (node (lf 6936804533563976614036) (lf 1008911880586788928) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8929188018558074372242) (lf 7896125284738862252062) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104396091621) (lf 1044936279022436408) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1288081174635470874) (lf 3260777) (lf 9076770944255903072278) (lf 1288081174635470874)) (node (lf 1564851) (lf 1135039058432458864) (lf 1564851) (lf 1564851)) (node (lf 136903762043093) (lf 1116998272381616174) (lf 136903762043093) (lf 136903762043093)) (node (lf 7986913395) (lf 9002758780282980319240) (lf 7986913395) (lf 7986913395))) (node (node (lf 12416589961) (lf 14227767363) (lf 7969885249331675054128) (lf 12416589961)) (node (lf 97926090784102505085681668) (lf 12080234548) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15101321375) (lf 1008916274136858696) (lf 15101321375) (lf 15101321375)) (node (lf 136905641238745) (lf 7305658327697637818380) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1138821) (lf 1139544861982818492) (lf 7969885229540465754124) (lf 1138821)) (node (lf 24741897609229) (lf 878288799225069596) (lf 972886377069330500) (lf 24741897609229)) (node (lf 48933166964805) (lf 116561118134336) (lf 48933166964805) (lf 48933166964805)) (node (lf 942183) (lf 1135030259721961550) (lf 942183) (lf 942183))) (node (node (lf 1946263563) (lf 3178789) (lf 1071957875914293304) (lf 1946263563)) (node (lf 11216124835161333678124) (lf 1135014320024813612) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028331806791) (lf 8265060165114212745244) (lf 61028331806791) (lf 61028331806791)) (node (lf 13282160193960349040712) (lf 135250333253750) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 7822230220957683957892) (lf 3408207) (lf 7305649325995941199894) (lf 7822230220957683957892)) (node (lf 135802505339063) (lf 1135017070347386952) (lf 135802505339063) (lf 135802505339063)) (node (lf 1098997070630109332) (lf 7895990184446622285868) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 13503521126143666995246) (lf 1062968269717995608) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 1368227) (lf 3277175) (lf 7969885242734605287460) (lf 1368227)) (node (lf 12953559197) (lf 138548935098396) (lf 12953559197) (lf 12953559197)) (node (lf 614427) (lf 8265060178308352278580) (lf 614427) (lf 614427)) (node (lf 134706483601589) (lf 8560226073697495678984) (lf 134706483601589) (lf 134706483601589)))) (node (node (node (lf 1409359877) (lf 3187075) (lf 792716007319142422) (lf 1409359877)) (node (lf 130304007577765) (lf 954870333855924252) (lf 1062977062656868420) (lf 130304007577765)) (node (lf 48933703852041) (lf 117661435084876) (lf 48933703852041) (lf 48933703852041)) (node (lf 1925283) (lf 698139315229851656) (lf 1925283) (lf 1925283))) (node (node (lf 918820095354028164) (lf 3408175) (lf 1044949472289554512) (lf 918820095354028164)) (node (lf 12282405043) (lf 963869282075697204) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192783) (lf 7822194193255813709854) (lf 62128917192783) (lf 62128917192783)) (node (lf 16712016073) (lf 792723704772952100) (lf 16712016073) (lf 16712016073))) (node (node (lf 963870386419851398) (lf 3539287) (lf 792716002353086486) (lf 963870386419851398)) (node (lf 1515577) (lf 131954482479182) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 8855301941074556616748) (lf 135804250415315) (lf 135804250415315)) (node (lf 7584210993) (lf 828740405889007624) (lf 7584210993) (lf 7584210993))) (node (node (lf 8412526040113556504708) (lf 10469531676) (lf 9076590809066900946982) (lf 8412526040113556504708)) (node (lf 12953575607) (lf 98967589650476) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 136351656296502) (lf 8389402717) (lf 8389402717)) (node (lf 9298276040562678857908) (lf 792711609138413580) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 2617319431) (lf 3211529) (lf 936838891976654884) (lf 2617319431)) (node (lf 11142328842871013457958) (lf 864780749256523806) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1044953874296258696) (lf 123159664394326) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15906709733) (lf 698139315498287116) (lf 15906709733) (lf 15906709733))) (node (node (lf 5436219401) (lf 3309881) (lf 675621312529612820) (lf 5436219401)) (node (lf 93091568025196665124454420) (lf 1135007172595253302) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 131955422757064) (lf 1116991674238009374) (lf 131955422757064) (lf 131955422757064)) (node (lf 110016824881924623630630988) (lf 96767425675312) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 10537312397) (lf 3440993) (lf 972859988790247446) (lf 10537312397)) (node (lf 1116998273120780468) (lf 136353803845699) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 9076798001593970114710) (lf 9298167914032467279916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 132507192074417) (lf 7674521149379438624776) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12416589991) (lf 12885450816) (lf 8707800042780114944038) (lf 12416589991)) (node (lf 12953559217) (lf 112161863598126) (lf 12953559217) (lf 12953559217)) (node (lf 14832738461) (lf 1135012667535769664) (lf 14832738461) (lf 14832738461)) (node (lf 16577880279) (lf 8707529812508821061644) (lf 16577880279) (lf 16577880279)))) (node (node (node (lf 1122313) (lf 3293461) (lf 1107976777328672806) (lf 1122313)) (node (lf 8781505959783715651750) (lf 1134993975838007326) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 100344237589254090412032012) (lf 8264916049926136627228) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 6912794663) (lf 82472902549526) (lf 6912794663) (lf 6912794663))) (node (node (lf 46732801122323) (lf 3260741) (lf 7305739396888977145876) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 1080969471201927232) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327403610181) (lf 963857187447881758) (lf 64327403610181) (lf 64327403610181)) (node (lf 139104396091565) (lf 114359611818052) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14966579343) (lf 3195245) (lf 6789194542823244169252) (lf 14966579343)) (node (lf 1466523) (lf 138555109113923) (lf 1466523) (lf 1466523)) (node (lf 136904298930389) (lf 963865983540903982) (lf 136904298930389) (lf 136904298930389)) (node (lf 16443662515) (lf 7969786148149640167432) (lf 16443662515) (lf 16443662515))) (node (node (lf 828759099600830600) (lf 15033172003) (lf 8560226095687728234544) (lf 828759099600830600)) (node (lf 1630279) (lf 131953475846196) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 8855446071655795523656) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933528) (lf 6789194529629104635916) (lf 1121531563521933528) (lf 1121531563521933528))))) (node (node (node (node (lf 1138823) (lf 16510730430) (lf 8707800028486463782924) (lf 1138823)) (node (lf 59926672416781) (lf 819740898585133084) (lf 1098987168514752580) (lf 59926672416781)) (node (lf 57729796874311) (lf 16644571200) (lf 57729796874311) (lf 57729796874311)) (node (lf 106994141370981130044981282) (lf 8855446079352376918102) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5167620109) (lf 3309861) (lf 114358739402820) (lf 5167620109)) (node (lf 12953460911) (lf 864786790463569966) (lf 12953460911) (lf 12953460911)) (node (lf 12322848423588720623686) (lf 136349911466012) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 136905372803303) (lf 85222083821588) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 47832447049751) (lf 3539279) (lf 8707601875600417259542) (lf 47832447049751)) (node (lf 100617327796375) (lf 963882476215304259) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 7822230229749414133804) (lf 65426915254343) (lf 65426915254343)) (node (lf 132507192058031) (lf 5460866824533992112136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 55528894341157) (lf 3187075) (lf 8560226089090658467876) (lf 55528894341157)) (node (lf 16980091061) (lf 100066161770526) (lf 16980091061) (lf 16980091061)) (node (lf 1810635) (lf 1008905279020580916) (lf 1810635) (lf 1810635)) (node (lf 136905641205973) (lf 8560262102494514708488) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630618117) (lf 3260675) (lf 936831195395260438) (lf 4630618117)) (node (lf 130304812884133) (lf 1080949679992627228) (lf 8781587036667273412678) (lf 130304812884133)) (node (lf 128107132035271) (lf 138552156323916) (lf 128107132035271) (lf 128107132035271)) (node (lf 8929278100447367282850) (lf 792718755695558664) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 918828892453707908) (lf 3244337) (lf 1107999867072856144) (lf 918828892453707908)) (node (lf 16308953267) (lf 1135006073083625524) (lf 16308953267) (lf 16308953267)) (node (lf 5436448841) (lf 7084333437505344225310) (lf 5436448841) (lf 5436448841)) (node (lf 15906726091) (lf 891802896575283236) (lf 15906726091) (lf 15906726091))) (node (node (lf 253979) (lf 3277145) (lf 8560081966206000955414) (lf 253979)) (node (lf 171528109367350) (lf 138551552344142) (lf 171528109367350) (lf 171528109367350)) (node (lf 135804250415255) (lf 8855337969871575646252) (lf 135804250415255) (lf 135804250415255)) (node (lf 62129722695729) (lf 972855593965125640) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10847144912192639614982) (lf 13087522846) (lf 936839987327434790) (lf 10847144912192639614982)) (node (lf 12819292335) (lf 112161729380396) (lf 12819292335) (lf 12819292335)) (node (lf 6241820701) (lf 1117024661197946934) (lf 6241820701) (lf 6241820701)) (node (lf 1684411689229664342) (lf 972855594233561100) (lf 1684411689229664342) (lf 1684411689229664342)))) (node (node (node (lf 4765048839) (lf 3358987) (lf 1098968478562287652) (lf 4765048839)) (node (lf 97318524510375) (lf 918821190502998046) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 131956428636256) (lf 5302231115) (lf 5302231115)) (node (lf 15906676901) (lf 792718755963994124) (lf 15906676901) (lf 15906676901))) (node (node (lf 149538950479880) (lf 3506491) (lf 8781325800401094754324) (lf 149538950479880)) (node (lf 134702322573461) (lf 918841539252813888) (lf 134702322573461) (lf 134702322573461)) (node (lf 5839167571) (lf 1116992773749653534) (lf 5839167571) (lf 5839167571)) (node (lf 110016824868412175078228012) (lf 1044931880975925296) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 14832345229) (lf 3539297) (lf 7969885235038023893014) (lf 14832345229)) (node (lf 516139) (lf 1080987068958376032) (lf 516139) (lf 516139)) (node (lf 53332287348809) (lf 7379517380278345973806) (lf 53332287348809) (lf 53332287348809)) (node (lf 132507057660081) (lf 7674584199774221926408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 15637880999) (lf 13423370312) (lf 8560118009296671146032) (lf 15637880999)) (node (lf 581699) (lf 123156980039726) (lf 581699) (lf 581699)) (node (lf 6510338135) (lf 9298122889031309770816) (lf 6510338135) (lf 6510338135)) (node (lf 16577650871) (lf 6125057699778824273932) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 13490004101) (lf 3375389) (lf 936845489046421552) (lf 13490004101)) (node (lf 8781505959233624260750) (lf 900814488306286627) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130305886871693) (lf 7896017197248293535772) (lf 130305886871693) (lf 130305886871693)) (node (lf 15638257863) (lf 91269868142630) (lf 15638257863) (lf 15638257863))) (node (node (lf 10182981059645083369476) (lf 3211591) (lf 936830091722784788) (lf 10182981059645083369476)) (node (lf 65424767508531) (lf 136352529645632) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632900) (lf 9298113863140357341214) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 130307497500845) (lf 130852286480452) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 15101075615) (lf 3244399) (lf 7969786163542802956324) (lf 15101075615)) (node (lf 4362575925) (lf 95667980976156) (lf 4362575925) (lf 4362575925)) (node (lf 1117015867454570708) (lf 8855401021365870575662) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 1108019665060905138) (lf 936823494653018120) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 1044936280432230536) (lf 16107044899) (lf 9003074054247129382960) (lf 1044936280432230536)) (node (lf 98531217821735768226848834) (lf 109963377180726) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15101321433) (lf 8265096220299510841420) (lf 15101321433) (lf 15101321433)) (node (lf 1121530463204868280) (lf 7969786150348663422988) (lf 1121530463204868280) (lf 1121530463204868280)))))) (node (node (node (node (node (lf 155653) (lf 8389566573) (lf 8560117989505461846028) (lf 155653)) (node (lf 11745468587) (lf 2031779) (lf 7674737348549831868472) (lf 11745468587)) (node (lf 1035945575462789314) (lf 123157516910646) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15101272273) (lf 1117024662674341964) (lf 15101272273) (lf 15101272273))) (node (node (lf 11476770955) (lf 3522845) (lf 1098975075632054320) (lf 11476770955)) (node (lf 4362477615) (lf 954857684640227372) (lf 4362477615) (lf 4362477615)) (node (lf 1062963875027697804) (lf 9297978754052024352796) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16577781959) (lf 114358739402779) (lf 16577781959) (lf 16577781959))) (node (node (lf 117108525670533) (lf 3375437) (lf 8560181044298291658772) (lf 117108525670533)) (node (lf 30239992635415) (lf 109956397858883) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 1117015863494180894) (lf 119311307530389) (lf 119311307530389)) (node (lf 9298240007368015970476) (lf 1062958374113345606) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 123158188507292) (lf 3359091) (lf 9076590807967389319204) (lf 123158188507292)) (node (lf 4094074909) (lf 112160655638556) (lf 4094074909) (lf 4094074909)) (node (lf 761931) (lf 1117024660661076014) (lf 761931) (lf 761931)) (node (lf 13724936101522781667380) (lf 1098953083654275080) (lf 13724936101522781667380) (lf 13724936101522781667380)))) (node (node (node (lf 1335435) (lf 8389533761) (lf 9003074034455920082956) (lf 1335435)) (node (lf 90673421238059478307651596) (lf 900805692213452828) (lf 1071971067906097220) (lf 90673421238059478307651596)) (node (lf 48933703852101) (lf 117661166649416) (lf 48933703852101) (lf 48933703852101)) (node (lf 1876131) (lf 1135043460572610656) (lf 1876131) (lf 1876131))) (node (node (lf 112710479093899) (lf 3309863) (lf 936857583674327110) (lf 112710479093899)) (node (lf 132504104607917) (lf 1080959575597277230) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 8855446047466539712540) (lf 1712209) (lf 1712209)) (node (lf 132506789388489) (lf 792716001010737174) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 118208171532435) (lf 3473749) (lf 7969741119849947774998) (lf 118208171532435)) (node (lf 135801968320663) (lf 136353133649996) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511432038939215151174) (lf 8264961094718503436332) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385))) (node (node (lf 12148121765) (lf 3506557) (lf 8560262117887677497380) (lf 12148121765)) (node (lf 1564735) (lf 116558836432926) (lf 1564735) (lf 1564735)) (node (lf 1728715) (lf 1117024661063729204) (lf 1728715) (lf 1728715)) (node (lf 139104664330421) (lf 8781713103371979554824) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 10000343173) (lf 3416479) (lf 1098960781980893206) (lf 10000343173)) (node (lf 8707709976289488486540) (lf 1134996726765027356) (lf 8560262142076933308496) (lf 8707709976289488486540)) (node (lf 128107668971721) (lf 2031694) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047258149) (lf 972862740790706184) (lf 7047258149) (lf 7047258149))) (node (node (lf 95667109314694) (lf 3359031) (lf 1071984264193359976) (lf 95667109314694)) (node (lf 33538930286613) (lf 954863182198366262) (lf 33538930286613) (lf 33538930286613)) (node (lf 7584096337) (lf 7084360459103108497438) (lf 7584096337) (lf 7584096337)) (node (lf 1071986469458493610) (lf 792724804284579878) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 3440987) (lf 828744799372115990) (lf 1269899)) (node (lf 12953526455) (lf 136353669611587) (lf 12953526455) (lf 12953526455)) (node (lf 122609976533143) (lf 1117004869317263404) (lf 122609976533143) (lf 122609976533143)) (node (lf 62129454063665) (lf 666607516205088776) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12282290311) (lf 13087653934) (lf 7674737338654227218470) (lf 12282290311)) (node (lf 1564831) (lf 131952938975276) (lf 1564831) (lf 1564831)) (node (lf 15101305037) (lf 7896125303430559924288) (lf 15101305037) (lf 15101305037)) (node (lf 136905775538359) (lf 6124985642184786214924) (lf 136905775538359) (lf 136905775538359)))) (node (node (node (lf 10134610055) (lf 3408145) (lf 891803995214495782) (lf 10134610055)) (node (lf 131403519221903) (lf 963857187447791646) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679437) (lf 16913465468) (lf 1679437) (lf 1679437)) (node (lf 7986815079) (lf 972862741059141644) (lf 7986815079) (lf 7986815079))) (node (node (lf 12013707411) (lf 3473729) (lf 7305658332095684329492) (lf 12013707411)) (node (lf 134702591025301) (lf 963875884313002048) (lf 134702591025301) (lf 134702591025301)) (node (lf 16309215443) (lf 8265006123018195828766) (lf 16309215443) (lf 16309215443)) (node (lf 139104127639757) (lf 101165472186424) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1288063580369010710) (lf 3178857) (lf 8707800033984021921814) (lf 1288063580369010710)) (node (lf 1548467) (lf 136355549306992) (lf 1548467) (lf 1548467)) (node (lf 1549291054346960968) (lf 7896071250339426730030) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 1085498367650955440) (lf 7305658325498614562824) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12416491657) (lf 639043) (lf 972874282441408560) (lf 12416491657)) (node (lf 1728707) (lf 105565196386356) (lf 1728707) (lf 1728707)) (node (lf 6375989279) (lf 1135043458425126976) (lf 6375989279) (lf 6375989279)) (node (lf 136905775456473) (lf 9002749775282748817420) (lf 136905775456473) (lf 136905775456473))))) (node (node (node (node (lf 548871) (lf 139104597409980) (lf 972854491232108556) (lf 548871)) (node (lf 15772016811) (lf 16912449603) (lf 8707800052675719594040) (lf 15772016811)) (node (lf 1035945575395639430) (lf 109964048269376) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 942181) (lf 136353803845710) (lf 942181) (lf 942181))) (node (node (lf 13624500363) (lf 3473695) (lf 972878684111962168) (lf 13624500363)) (node (lf 62126769446957) (lf 136350985904172) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523139655) (lf 8265042150715703230492) (lf 44535523139655) (lf 44535523139655)) (node (lf 1908841) (lf 127553751859304) (lf 1908841) (lf 1908841))) (node (node (lf 954848892909928580) (lf 3490125) (lf 6493992586751244533782) (lf 954848892909928580)) (node (lf 93696104703966975552176150) (lf 1080973874818842696) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1098999269854716114) (lf 7084333445201925619756) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 62129856897103) (lf 1062963871671484496) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 319523) (lf 3162487) (lf 972867685371641892) (lf 319523)) (node (lf 8389107741) (lf 123155772080156) (lf 8389107741) (lf 8389107741)) (node (lf 1007711) (lf 1116998272784269364) (lf 1007711) (lf 1007711)) (node (lf 136905641320629) (lf 8707754990291166740488) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 7158066364012550996100) (lf 211114554818624) (lf 936830095883632660) (lf 7158066364012550996100)) (node (lf 95119232770189) (lf 85767142006812) (lf 1062968266563715140) (lf 95119232770189)) (node (lf 48933166948361) (lf 138551887888456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1892515) (lf 129752774959212) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835717) (lf 3457325) (lf 1071965572495687750) (lf 112711552835717)) (node (lf 3691421747) (lf 918833285130903604) (lf 3691421747) (lf 3691421747)) (node (lf 5436465229) (lf 1135043456009207836) (lf 5436465229) (lf 5436465229)) (node (lf 136905372803273) (lf 1062934734277804054) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 963857191810515078) (lf 3424599) (lf 9002758787979561713686) (lf 963857191810515078)) (node (lf 9076626847213796245654) (lf 117653516173379) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511432038939215052822) (lf 864785691690139692) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 62129856913489) (lf 675618018558132232) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 15369412773) (lf 3211649) (lf 7305703377987562766374) (lf 15369412773)) (node (lf 4228309039) (lf 16644292638) (lf 4228309039) (lf 4228309039)) (node (lf 1810525) (lf 963870381587415094) (lf 1810525) (lf 1810525)) (node (lf 9298276040563618382004) (lf 675618018826567692) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 11074183301) (lf 3547567) (lf 828752500919566372) (lf 11074183301)) (node (lf 26941189349415) (lf 783713201077731358) (lf 8707908152260916215888) (lf 26941189349415)) (node (lf 1044953874766045382) (lf 131955623329876) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 7852564549) (lf 1098963530357309448) (lf 7852564549) (lf 7852564549))) (node (node (lf 3288440841) (lf 3211577) (lf 6124994653782087483412) (lf 3288440841)) (node (lf 64324987297813) (lf 1080963973643788342) (lf 64324987297813) (lf 64324987297813)) (node (lf 132506252353741) (lf 7896017198347805163550) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722466349) (lf 1062940781927301158) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 10478164998020038606868) (lf 3318163) (lf 8560117995003019984918) (lf 10478164998020038606868)) (node (lf 136902151184565) (lf 1135023667417153620) (lf 136902151184565) (lf 136902151184565)) (node (lf 9076798002144061571222) (lf 1117010366875484204) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507192107217) (lf 8781316786604770230280) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12416508069) (lf 13087719478) (lf 8781541983078813581350) (lf 12416508069)) (node (lf 12953575609) (lf 100067235512366) (lf 12953575609) (lf 12953575609)) (node (lf 16980353237) (lf 1008911876090347584) (lf 16980353237) (lf 16980353237)) (node (lf 136905775440087) (lf 7674512144379207122956) (lf 136905775440087) (lf 136905775440087)))) (node (node (node (lf 13355901063) (lf 3195157) (lf 1062940781054885926) (lf 13355901063)) (node (lf 105015105872015) (lf 136350381883422) (lf 105015105872015) (lf 105015105872015)) (node (lf 59928820162573) (lf 7379472334386467536924) (lf 59928820162573) (lf 59928820162573)) (node (lf 7449927719) (lf 1098963530625744908) (lf 7449927719) (lf 7449927719))) (node (node (lf 14161436819) (lf 3178821) (lf 7969786154746709934100) (lf 14161436819)) (node (lf 9002857885867424759972) (lf 1008911876090257472) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1744981) (lf 8265060166213724373022) (lf 1744981) (lf 1744981)) (node (lf 132507057823949) (lf 1098979474550980664) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671546511) (lf 3309929) (lf 6494001601647080685604) (lf 10671546511)) (node (lf 1564843) (lf 1135039055815114819) (lf 1564843) (lf 1564843)) (node (lf 123709622509769) (lf 1117002670428192814) (lf 123709622509769) (lf 123709622509769)) (node (lf 111830139851395719213236274) (lf 792708305771692040) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 15637881009) (lf 14228676692) (lf 8560181059691454447664) (lf 15637881009)) (node (lf 97926681079912863791333380) (lf 116560312827956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827031) (lf 1080973869248528456) (lf 1827031) (lf 1827031)) (node (lf 136905641238713) (lf 7969741114352389636108) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1204357) (lf 16577847519) (lf 8560181039900245147660) (lf 1204357)) (node (lf 59926403964941) (lf 774708756574732316) (lf 1044943972181000260) (lf 59926403964941)) (node (lf 57729259987013) (lf 117660629778496) (lf 57729259987013) (lf 57729259987013)) (node (lf 843843) (lf 136355548889166) (lf 843843) (lf 843843))) (node (node (lf 5167489035) (lf 3195173) (lf 1098979473678565432) (lf 5167489035)) (node (lf 11879702701) (lf 810743594935025710) (lf 11879702701) (lf 11879702701)) (node (lf 61028197556295) (lf 8855355975473992138780) (lf 61028197556295) (lf 61028197556295)) (node (lf 1621353597059760200) (lf 698140415546802196) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 954862087519248516) (lf 3440975) (lf 7674584207470803320854) (lf 954862087519248516)) (node (lf 101717107859607) (lf 112155421147203) (lf 101717107859607) (lf 101717107859607)) (node (lf 1098999269653364884) (lf 8264925065921484406828) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16175194347) (lf 1062977065811017832) (lf 16175194347) (lf 16175194347))) (node (node (lf 1400995) (lf 3309943) (lf 8560181053094384680996) (lf 1400995)) (node (lf 16980123837) (lf 94568603549726) (lf 16980123837) (lf 16980123837)) (node (lf 104576584825608356753915930) (lf 8855355988668131672116) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 139104933028069) (lf 8707800026287440527368) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 2483101701) (lf 3195139) (lf 828744804338171926) (lf 2483101701)) (node (lf 103915728511117) (lf 963856087936163868) (lf 7969930297422576746566) (lf 103915728511117)) (node (lf 57729796874249) (lf 123158993305676) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 698140414741495816) (lf 1990851) (lf 1990851))) (node (node (lf 918828891447050372) (lf 3457327) (lf 1062963870799069264) (lf 918828891447050372)) (node (lf 12148170899) (lf 1008905279020490804) (lf 12148170899) (lf 12148170899)) (node (lf 6510223439) (lf 7895981169550786134046) (lf 6510223439) (lf 6510223439)) (node (lf 9150666052579048063176) (lf 792723702625468452) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 7896026205551422750854) (lf 3178841) (lf 7305703369191469744150) (lf 7896026205551422750854)) (node (lf 35737953558581) (lf 16643637315) (lf 35737953558581) (lf 35737953558581)) (node (lf 122610110881991) (lf 1116998272247398444) (lf 122610110881991) (lf 122610110881991)) (node (lf 62129856716849) (lf 78074452934664) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1368103) (lf 13087506460) (lf 828753595465138214) (lf 1368103)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 6510321693) (lf 1117010367546572854) (lf 6510321693) (lf 6510321693)) (node (lf 2023543) (lf 78074721370124) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4764803079) (lf 3260681) (lf 972867688995684388) (lf 4764803079)) (node (lf 11142328850567662002218) (lf 864777994370547742) (lf 11142328850567662002218) (lf 11142328850567662002218)) (node (lf 8560262142083443769480) (lf 131955757547606) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443580645) (lf 698140415009931276) (lf 16443580645) (lf 16443580645))) (node (node (lf 149536802701320) (lf 3359035) (lf 7674521155976508391444) (lf 149536802701320)) (node (lf 101716973740197) (lf 1135007169977540662) (lf 101716973740197) (lf 101716973740197)) (node (lf 131956429430988) (lf 9297969747952281223198) (lf 131956429430988) (lf 131956429430988)) (node (lf 110016824881924623630630956) (lf 891809493645049904) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 12684861589) (lf 3473761) (lf 1044917583901917206) (lf 12684861589)) (node (lf 516157) (lf 136353804738646) (lf 516157) (lf 516157)) (node (lf 1777753) (lf 1117024660526858284) (lf 1777753) (lf 1777753)) (node (lf 132507191877809) (lf 6125057697579801018376) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879637129) (lf 13087801408) (lf 8560262118987189125158) (lf 11879637129)) (node (lf 12953526449) (lf 11677581358) (lf 12953526449) (lf 12953526449)) (node (lf 16980353181) (lf 1117009268706017344) (lf 16980353181) (lf 16980353181)) (node (lf 16577880247) (lf 6124994649384040972300) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4899020807) (lf 3162391) (lf 828759097989333040) (lf 4899020807)) (node (lf 8781442908838841073806) (lf 810742495423397932) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100344827939109294114947084) (lf 1116987276057215004) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108203214782563847118569510) (lf 90169483231259) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 46732801187861) (lf 3293509) (lf 8560117993903508357140) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 1080971125838446656) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972254741) (lf 1008893184392675358) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507057627309) (lf 118757658394692) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 8191210140077751713934) (lf 3244397) (lf 792723698934480932) (lf 8191210140077751713934)) (node (lf 1400987) (lf 138555109695612) (lf 1400987) (lf 1400987)) (node (lf 136903762026697) (lf 1008901980485697582) (lf 136903762026697) (lf 136903762026697)) (node (lf 16577880275) (lf 8560081958509419560968) (lf 16577880275) (lf 16577880275))) (node (node (lf 1044936280432230564) (lf 15033720928) (lf 9002947953457562779696) (lf 1044936280432230564)) (node (lf 47834058006599) (lf 16644472884) (lf 47834058006599) (lf 47834058006599)) (node (lf 6510288977) (lf 963882476215320652) (lf 6510288977) (lf 6510288977)) (node (lf 1121531563521933496) (lf 792710504794947596) (lf 1121531563521933496) (lf 1121531563521933496))))) (node (node (node (node (lf 1204359) (lf 16510599358) (lf 8560262104693537964044) (lf 1204359)) (node (lf 59926403915789) (lf 878301993364799516) (lf 1107994367903711300) (lf 59926403915789)) (node (lf 44535120453641) (lf 138551351017536) (lf 44535120453641) (lf 44535120453641)) (node (lf 1892581) (lf 1117015867252277334) (lf 1892581) (lf 1892581))) (node (node (lf 5167751181) (lf 3326245) (lf 118756785979460) (lf 5167751181)) (node (lf 16174686383) (lf 900827139535339566) (lf 16174686383) (lf 16174686383)) (node (lf 12322920481182758551622) (lf 8265096193911231774748) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16175145191) (lf 936833944576983060) (lf 16175145191) (lf 16175145191))) (node (node (lf 10256632915856606773254) (lf 3244369) (lf 6494001593950499291158) (lf 10256632915856606773254)) (node (lf 135801968418983) (lf 1008918473160097859) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 7896017206044386557996) (lf 48934106488855) (lf 48934106488855)) (node (lf 16175194287) (lf 5534653800828964536328) (lf 16175194287) (lf 16175194287))) (node (node (lf 10773348927599370608674) (lf 3219847) (lf 8707800041680603316260) (lf 10773348927599370608674)) (node (lf 12684992669) (lf 105563719991326) (lf 12684992669) (lf 12684992669)) (node (lf 1810587) (lf 1080962874132250676) (lf 1810587) (lf 1810587)) (node (lf 136905641205941) (lf 8707836055084459556872) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 2483200005) (lf 3285391) (lf 972859992414289942) (lf 2483200005)) (node (lf 130303739076749) (lf 1080971123422527516) (lf 9002947965552190685254) (lf 130303739076749)) (node (lf 114912455614601) (lf 14227767374) (lf 114912455614601) (lf 114912455614601)) (node (lf 1876069) (lf 828747552714588168) (lf 1876069) (lf 1876069))) (node (node (lf 96217938911371) (lf 3375413) (lf 1044953870336065624) (lf 96217938911371)) (node (lf 16308920467) (lf 864791194952532022) (lf 16308920467) (lf 16308920467)) (node (lf 62128917192781) (lf 7527055295275178770462) (lf 62128917192781) (lf 62128917192781)) (node (lf 15906726059) (lf 936838887815544859) (lf 15906726059) (lf 15906726059))) (node (node (lf 221195) (lf 3293529) (lf 8707655918795945803798) (lf 221195)) (node (lf 171528109367348) (lf 963886874261880899) (lf 171528109367348) (lf 171528109367348)) (node (lf 135804116164807) (lf 1117002670293975084) (lf 135804116164807) (lf 135804116164807)) (node (lf 7584194641) (lf 1062927586512699400) (lf 7584194641) (lf 7584194641))) (node (node (lf 88859811120685952352403462) (lf 11544059948) (lf 972868784883269670) (lf 88859811120685952352403462)) (node (lf 12819292319) (lf 11543363628) (lf 12819292319) (lf 12819292319)) (node (lf 8389369933) (lf 1135043457754038326) (lf 8389369933) (lf 8389369933)) (node (lf 1684411689229664310) (lf 1044913188271620108) (lf 1684411689229664310) (lf 1684411689229664310)))) (node (node (node (lf 9597689991) (lf 3457291) (lf 1107975677817045028) (lf 9597689991)) (node (lf 131403519221931) (lf 918841536971112478) (lf 131403519221931) (lf 131403519221931)) (node (lf 7181295691) (lf 16644833376) (lf 7181295691) (lf 7181295691)) (node (lf 16443547813) (lf 828747552983023628) (lf 16443547813) (lf 16443547813))) (node (node (lf 1225023082331209736) (lf 3350935) (lf 9076473705580984451092) (lf 1225023082331209736)) (node (lf 103916265447589) (lf 105564055650368) (lf 103916265447589) (lf 103916265447589)) (node (lf 5839151123) (lf 9297978755151535980574) (lf 5839151123) (lf 5839151123)) (node (lf 110016824881924623227781164) (lf 1062946279485440048) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 14832607389) (lf 3162467) (lf 8560181045397803286550) (lf 14832607389)) (node (lf 516123) (lf 136354475565152) (lf 516123) (lf 516123)) (node (lf 53332287332425) (lf 8264961095818015064110) (lf 53332287332425) (lf 53332287332425)) (node (lf 132506789224625) (lf 7969732104954111623176) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 15637733513) (lf 13691543628) (lf 8707691961886615994416) (lf 15637733513)) (node (lf 614467) (lf 131953073193006) (lf 614467) (lf 614467)) (node (lf 6510338127) (lf 8855446067257749012544) (lf 6510338127) (lf 6510338127)) (node (lf 9150697582724241866934) (lf 6493992581253686394892) (lf 9150697582724241866934) (lf 9150697582724241866934)))) (node (node (node (lf 109960357789828) (lf 3391773) (lf 972874286065451056) (lf 109960357789828)) (node (lf 1450033) (lf 900814494413422636) (lf 1450033) (lf 1450033)) (node (lf 121510062301325) (lf 8264952078723155656732) (lf 121510062301325) (lf 121510062301325)) (node (lf 15638257831) (lf 96767426281520) (lf 15638257831) (lf 15638257831))) (node (node (lf 99516339626131) (lf 3227975) (lf 972858889278619668) (lf 99516339626131)) (node (lf 65425170178103) (lf 1135012670153392192) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762089264516544363790356) (lf 8855401012569777553438) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104127393965) (lf 936857584546742342) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 15101075613) (lf 3285391) (lf 8560081973902582349860) (lf 15101075613)) (node (lf 4362575917) (lf 98966515908636) (lf 4362575917) (lf 4362575917)) (node (lf 1117012018962530504) (lf 1117010367009701934) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 2007157) (lf 972852292208853000) (lf 2007157) (lf 2007157))) (node (node (lf 1044936280432214152) (lf 16107462768) (lf 891813885987291192) (lf 1044936280432214152)) (node (lf 98531217785703672605851654) (lf 112162400469046) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15101321425) (lf 1117010369022967884) (lf 15101321425) (lf 15101321425)) (node (lf 1024123) (lf 8560081960708442816524) (lf 1024123) (lf 1024123)))))) (node (node (node (node (node (lf 90119) (lf 114852565098911132447113276) (lf 8707691942095406694412) (lf 90119)) (node (lf 11611234443) (lf 2031683) (lf 7969885253729721565240) (lf 11611234443)) (node (lf 963880284776317062) (lf 131953610063926) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1013431976714764496) (lf 1135043459230433356) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 13624254603) (lf 3359007) (lf 1107982274886811696) (lf 13624254603)) (node (lf 62126769446959) (lf 963864884029186092) (lf 62126769446959) (lf 62126769446959)) (node (lf 8707854109071898132620) (lf 7896071240443822080028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16577781927) (lf 114359612325968) (lf 16577781927) (lf 16577781927))) (node (node (lf 117110136348821) (lf 3391821) (lf 8707800032884510294036) (lf 117110136348821)) (node (lf 65424633159703) (lf 109964249645128) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007239381) (lf 9298167906335885885470) (lf 134705007239381) (lf 134705007239381)) (node (lf 9298226494919463764140) (lf 1071965573368102982) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 15033958558) (lf 3391859) (lf 7674674287159932289060) (lf 15033958558)) (node (lf 8389107765) (lf 10469621788) (lf 8389107765) (lf 8389107765)) (node (lf 1007709) (lf 1135043457217167406) (lf 1007709) (lf 1007709)) (node (lf 13724936101521842143284) (lf 7674737322161552801800) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 1597579) (lf 8389402689) (lf 738671712278970388) (lf 1597579)) (node (lf 90673421238059478307602444) (lf 900827138327379996) (lf 1098992666072973380) (lf 90673421238059478307602444)) (node (lf 57729796874309) (lf 123158724870216) (lf 57729796874309) (lf 57729796874309)) (node (lf 1925351) (lf 1135043461646352496) (lf 1925351) (lf 1925351))) (node (node (lf 112711552835723) (lf 3326247) (lf 972886380693356614) (lf 112711552835723)) (node (lf 16174817457) (lf 1135002771931029550) (lf 16174817457) (lf 16174817457)) (node (lf 44535523156041) (lf 1117015863359963164) (lf 44535523156041) (lf 44535523156041)) (node (lf 16175145189) (lf 792718756635082774) (lf 16175145189) (lf 16175145189))) (node (node (lf 118208171532423) (lf 3539285) (lf 8560036930209727168534) (lf 118208171532423)) (node (lf 7010591510958326464662) (lf 1135019264605519939) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103366625961301253300994070) (lf 8855256905078282829868) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7584211053) (lf 7969624018563054534664) (lf 7584211053) (lf 7584211053))) (node (node (lf 11611185285) (lf 3539325) (lf 8781695104366632828964) (lf 11611185285)) (node (lf 4362592311) (lf 117658348077086) (lf 4362592311) (lf 4362592311)) (node (lf 1728667) (lf 1135043457619820596) (lf 1728667) (lf 1728667)) (node (lf 134705544077493) (lf 9003074032256896827400) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 11074084997) (lf 3449251) (lf 1107967981235650582) (lf 11074084997)) (node (lf 8707709974640019669132) (lf 1134992876326379548) (lf 8707836094666878156880) (lf 8707709974640019669132)) (node (lf 119311039013001) (lf 16912449614) (lf 119311039013001) (lf 119311039013001)) (node (lf 7852630117) (lf 1044920334828765192) (lf 7852630117) (lf 7852630117))) (node (node (lf 95668115988618) (lf 3424567) (lf 1099005861957632104) (lf 95668115988618)) (node (lf 31339638464533) (lf 963870381587324982) (lf 31339638464533) (lf 31339638464533)) (node (lf 101553901350691461298487368) (lf 7527082316872943042590) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1941613) (lf 828753601303609382) (lf 1941613) (lf 1941613))) (node (node (lf 1286173) (lf 3473755) (lf 7305739397988488773654) (lf 1286173)) (node (lf 136902151184567) (lf 136353670520916) (lf 136902151184567) (lf 136902151184567)) (node (lf 135804116066455) (lf 963864884029276204) (lf 135804116066455) (lf 135804116066455)) (node (lf 7583965233) (lf 7305577260705321746440) (lf 7583965233) (lf 7583965233))) (node (node (lf 15503646887) (lf 12080930868) (lf 7969885243834116915238) (lf 15503646887)) (node (lf 1581121) (lf 16644407340) (lf 1581121) (lf 1581121)) (node (lf 16980386013) (lf 8265060184905422045248) (lf 16980386013) (lf 16980386013)) (node (lf 16712130791) (lf 6493920523659648335884) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 936839991488282662) (lf 11208351879)) (node (lf 96218744414351) (lf 1008895937332641822) (lf 96218744414351) (lf 96218744414351)) (node (lf 42336231399437) (lf 6641539521041959993372) (lf 42336231399437) (lf 42336231399437)) (node (lf 7047274567) (lf 1044920335097200652) (lf 7047274567) (lf 7047274567))) (node (node (lf 14161191059) (lf 3506497) (lf 6789194534027151147028) (lf 14161191059)) (node (lf 134702859460773) (lf 963875879145463872) (lf 134702859460773) (lf 134702859460773)) (node (lf 14430134419) (lf 1116998271307874334) (lf 14430134419) (lf 14430134419)) (node (lf 139104127639725) (lf 936849887965347896) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1288081172555055126) (lf 3211625) (lf 9076734915458884042774) (lf 1288081172555055126)) (node (lf 1548459) (lf 136355548889155) (lf 1548459) (lf 1548459)) (node (lf 123709622509781) (lf 8265006131814288850990) (lf 123709622509781) (lf 123709622509781)) (node (lf 1085497268139327664) (lf 7674593206973476683784) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 15637880997) (lf 1597518) (lf 1044931877553078320) (lf 15637880997)) (node (lf 46734412161093) (lf 109963242962996) (lf 46734412161093) (lf 46734412161093)) (node (lf 15101321431) (lf 1117004871196311624) (lf 15101321431) (lf 15101321431)) (node (lf 136905775456441) (lf 6494001588452941152268) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139104597278908) (lf 1044912086343778316) (lf 77978150488493595035746308)) (node (lf 8633859947400709554314) (lf 16913031292) (lf 8560262128882793775160) (lf 8633859947400709554314)) (node (lf 1646665) (lf 112163071557696) (lf 1646665) (lf 1646665)) (node (lf 827459) (lf 1080987063388209230) (lf 827459) (lf 827459))) (node (node (lf 7453250302387237781643) (lf 3490079) (lf 1044936278150021176) (lf 7453250302387237781643)) (node (lf 7583703085) (lf 136352529481772) (lf 7583703085) (lf 7583703085)) (node (lf 61028331806795) (lf 7822338307344378200092) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282160193960349040712) (lf 129752775114860) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 954862087519248530) (lf 3539277) (lf 6789140491931134230550) (lf 954862087519248530)) (node (lf 93696104730988573316399126) (lf 136352864206915) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 990910679573217428) (lf 7379481350381815316524) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 62129856700463) (lf 1071971070926241872) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 352291) (lf 3228023) (lf 1044925280483311652) (lf 352291)) (node (lf 12953559221) (lf 131951865233436) (lf 12953559221) (lf 12953559221)) (node (lf 778267) (lf 8855337974269622157364) (lf 778267) (lf 778267)) (node (lf 139104664576213) (lf 9002902895471056437256) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 1089541) (lf 211113749512256) (lf 738672811790598166) (lf 1089541)) (node (lf 130303739125901) (lf 107212853329948) (lf 1071975465952673860) (lf 130303739125901)) (node (lf 57729259970569) (lf 13690847308) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 698134917183275016) (lf 1990891) (lf 1990891))) (node (node (lf 112711552966797) (lf 3506477) (lf 1107994369514717254) (lf 112711552966797)) (node (lf 3691405331) (lf 98961281540148) (lf 3691405331) (lf 3691405331)) (node (lf 53331750412361) (lf 6641602572536254922782) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712081641) (lf 747687708499165220) (lf 16712081641) (lf 16712081641))) (node (node (lf 963870386419851410) (lf 3473751) (lf 9076545764274534137878) (lf 963870386419851410)) (node (lf 9076653869361651826838) (lf 123151745400899) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038389123694614) (lf 7896071249239915102252) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 62129856913457) (lf 747675612596191240) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 99517413499013) (lf 3244417) (lf 7674638259462424887334) (lf 99517413499013)) (node (lf 4228309023) (lf 138549069316126) (lf 4228309023) (lf 4228309023)) (node (lf 6510321749) (lf 1008906378532208694) (lf 6510321749) (lf 6510321749)) (node (lf 9150688575524852891828) (lf 738668413609869324) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 1105927) (lf 3383707) (lf 90169483493412) (lf 1105927)) (node (lf 61026184060967) (lf 810734798842003486) (lf 9003074071839315427408) (lf 61026184060967)) (node (lf 972891882211819656) (lf 16644735060) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 7852564517) (lf 1107970729612066824) (lf 7852564517) (lf 7852564517))) (node (node (lf 5435924489) (lf 3227961) (lf 6493929535256949604372) (lf 5435924489)) (node (lf 93091568025198314593337380) (lf 136351656992822) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132506252353737) (lf 8264952079822667284510) (lf 132506252353737) (lf 132506252353737)) (node (lf 68726792429613) (lf 828759092217905179) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10478164998020038606860) (lf 3375457) (lf 891795194289618966) (lf 10478164998020038606860)) (node (lf 16711622837) (lf 1008923970718318659) (lf 16711622837) (lf 16711622837)) (node (lf 9076770979996205891734) (lf 8855446056262632734764) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 132507192107185) (lf 6124994647185017716744) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 11208532105) (lf 12885426211) (lf 9002902911963730853926) (lf 11208532105)) (node (lf 12953575601) (lf 105564793733166) (lf 12953575601) (lf 12953575601)) (node (lf 14832803997) (lf 1080969471202017344) (lf 14832803997) (lf 14832803997)) (node (lf 136905775440055) (lf 7969660049559096819724) (lf 136905775440055) (lf 136905775440055)))) (node (node (node (lf 13356032135) (lf 3227925) (lf 1071947980309643302) (lf 13356032135)) (node (lf 131403384938639) (lf 136350045593630) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551661581) (lf 7527046286976412385308) (lf 59928551661581) (lf 59928551661581)) (node (lf 7986798663) (lf 85222084427796) (lf 7986798663) (lf 7986798663))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 8707655917696434176020) (lf 7748434236364146507923)) (node (lf 9002857885867424759956) (lf 1008913531800387648) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48933972369477) (lf 8855355976573503766558) (lf 48933972369477) (lf 48933972369477)) (node (lf 132507057823917) (lf 1107986673805738040) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14966579351) (lf 3342697) (lf 7305658340891777351716) (lf 14966579351)) (node (lf 1564827) (lf 1135039060579942512) (lf 1564827) (lf 1564827)) (node (lf 136904298930391) (lf 7896125293534955274286) (lf 136904298930391) (lf 136904298930391)) (node (lf 16577896691) (lf 7305703361494888349704) (lf 16577896691) (lf 16577896691))) (node (node (lf 15637815433) (lf 14362001475) (lf 9076689893756261417008) (lf 15637815433)) (node (lf 97926681115941660810297348) (lf 117659824472116) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967038111) (lf 8855392028460266979400) (lf 14967038111) (lf 14967038111)) (node (lf 136905641107641) (lf 8560036924712169029644) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1335429) (lf 16577847487) (lf 8707754992490189996044) (lf 1335429)) (node (lf 26941055082509) (lf 878296495806578716) (lf 1062958370958917700) (lf 26941055082509)) (node (lf 40136939708425) (lf 123158187999296) (lf 40136939708425) (lf 40136939708425)) (node (lf 876611) (lf 138555109113934) (lf 876611) (lf 876611))) (node (node (lf 5167489029) (lf 3227941) (lf 1107986672933322808) (lf 5167489029)) (node (lf 106114751783085) (lf 819750800632234030) (lf 106114751783085) (lf 106114751783085)) (node (lf 61029271330887) (lf 1117004868243521564) (lf 61029271330887) (lf 61029271330887)) (node (lf 1621357445551800392) (lf 747682760227078164) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1237015) (lf 3457359) (lf 7969732112650693017622) (lf 1237015)) (node (lf 135802102669479) (lf 112163272900684) (lf 135802102669479) (lf 135802102669479)) (node (lf 1098999269854716052) (lf 8855220876281263800364) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 132507192090799) (lf 1071986464089030764) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1466531) (lf 3342711) (lf 9002902910864219226148) (lf 1466531)) (node (lf 12685058221) (lf 95668115193886) (lf 12685058221) (lf 12685058221)) (node (lf 1827037) (lf 954862082686828596) (lf 1827037) (lf 1827037)) (node (lf 139104933028053) (lf 8781587002582412951560) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 4630585349) (lf 3219847) (lf 82472902098966) (lf 4630585349)) (node (lf 130304007577741) (lf 1008892084880957468) (lf 8560226107782356140102) (lf 130304007577741)) (node (lf 57730333745161) (lf 131955086458956) (lf 57730333745161) (lf 57730333745161)) (node (lf 1990819) (lf 738675560167014408) (lf 1990819) (lf 1990819))) (node (node (lf 918828892453707914) (lf 3506479) (lf 1071971070053826640) (lf 918828892453707914)) (node (lf 16308936883) (lf 1080962874132160564) (lf 16308936883) (lf 16308936883)) (node (lf 7583965263) (lf 8264916051025648255006) (lf 7583965263) (lf 7583965263)) (node (lf 7449976939) (lf 828752501791981604) (lf 7449976939) (lf 7449976939))) (node (node (lf 1269787) (lf 3211609) (lf 7674638250666331865110) (lf 1269787)) (node (lf 1405158271937331252) (lf 16644595790) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804250415303) (lf 7527172396562072010796) (lf 135804250415303) (lf 135804250415303)) (node (lf 7584194665) (lf 891790800672309256) (lf 7584194665) (lf 7584194665))) (node (node (lf 30239724199943) (lf 10940039198) (lf 7305739406784581795878) (lf 30239724199943)) (node (lf 12953575583) (lf 105564659515436) (lf 12953575583) (lf 12953575583)) (node (lf 6241820749) (lf 8855446061760190873654) (lf 6241820749) (lf 6241820749)) (node (lf 65428660084791) (lf 891790800940744716) (lf 65428660084791) (lf 65428660084791)))) (node (node (node (lf 2617434119) (lf 3293449) (lf 1044925283033743396) (lf 2617434119)) (node (lf 11142328850567662002214) (lf 900806791725080606) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 1044953874766045320) (lf 16644751446) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 15638241445) (lf 738675560435449868) (lf 15638241445) (lf 15638241445))) (node (node (lf 149538950184968) (lf 3391803) (lf 7969669061156398088212) (lf 149538950184968)) (node (lf 134702591025331) (lf 900827140743299136) (lf 134702591025331) (lf 134702591025331)) (node (lf 131956429430984) (lf 7896026205547059920926) (lf 131956429430984) (lf 131956429430984)) (node (lf 110016382146554406048989228) (lf 936845489918836784) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 14832345237) (lf 3490145) (lf 1107967979624628246) (lf 14832345237)) (node (lf 499755) (lf 1135024762163740739) (lf 499755) (lf 499755)) (node (lf 53332287348821) (lf 1135043457082949676) (lf 53332287348821) (lf 53332287348821)) (node (lf 132507057856721) (lf 6493992579054663139336) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 15637815463) (lf 13423108168) (lf 9002983976757023670310) (lf 15637815463)) (node (lf 869299194305118384) (lf 116559910174766) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 9298167940976408625308) (lf 8855401031261475225664) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 16577781975) (lf 6493929530858903093260) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1188989884648439812) (lf 3277079) (lf 96766553260080) (lf 1188989884648439812)) (node (lf 8781505959783715651726) (lf 864785697394393132) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130306155323595) (lf 7895990175650529263644) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040927463) (lf 90170356514852) (lf 16040927463) (lf 16040927463))) (node (node (lf 10182836931262867980292) (lf 3342661) (lf 9002839851673342902292) (lf 10182836931262867980292)) (node (lf 1499191) (lf 136352328081472) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 136350045683742) (lf 51132995510293) (lf 51132995510293)) (node (lf 139104127590605) (lf 127553751547972) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 12953313437) (lf 3309933) (lf 7305703376888051138596) (lf 12953313437)) (node (lf 855787295240175770) (lf 86871887822876) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 136904298930377) (lf 136351119425582) (lf 136904298930377) (lf 136904298930377)) (node (lf 16577880243) (lf 7305739390291907379208) (lf 16577880243) (lf 16577880243))) (node (node (lf 1044931881714614408) (lf 15033172035) (lf 8560262124484747264048) (lf 1044931881714614408)) (node (lf 56630687899719) (lf 138550545711156) (lf 56630687899719) (lf 56630687899719)) (node (lf 12986944728738600517712) (lf 1008918473160114252) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1121531563521802424) (lf 7305703363693911605260) (lf 1121531563521802424) (lf 1121531563521802424))))) (node (node (node (node (lf 1335431) (lf 15973728446) (lf 8707836057283482812428) (lf 1335431)) (node (lf 90671650296583557193433100) (lf 864780749122306076) (lf 972891874627551300) (lf 90671650296583557193433100)) (node (lf 57730333745223) (lf 112163608428616) (lf 57730333745223) (lf 57730333745223)) (node (lf 1925349) (lf 1117024663345430614) (lf 1925349) (lf 1925349))) (node (node (lf 42334217805837) (lf 3162407) (lf 127552879132740) (lf 42334217805837)) (node (lf 132504104607919) (lf 954858784151855150) (lf 132504104607919) (lf 132504104607919)) (node (lf 12322920488879407095882) (lf 9298113862040845713436) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 16712016103) (lf 1044920335634071572) (lf 16712016103) (lf 16712016103))) (node (node (lf 10256777031044682629126) (lf 3375445) (lf 747680006079299606) (lf 10256777031044682629126)) (node (lf 135801968418967) (lf 1080976068271767619) (lf 135801968418967) (lf 135801968418967)) (node (lf 65426915254295) (lf 8855247897879028072492) (lf 65426915254295) (lf 65426915254295)) (node (lf 16040943791) (lf 6124949611188743929864) (lf 16040943791) (lf 16040943791))) (node (node (lf 10773348923200854310916) (lf 3375485) (lf 8781587017975575740452) (lf 10773348923200854310916)) (node (lf 16980091053) (lf 109961766567966) (lf 16980091053) (lf 16980091053)) (node (lf 1827027) (lf 8855392017465150701620) (lf 1827027) (lf 1827027)) (node (lf 136905641074869) (lf 8781623031379431981064) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 4630683653) (lf 3293443) (lf 1044917586452348950) (lf 4630683653)) (node (lf 6936768500368374268044) (lf 136350381867036) (lf 8560262136579375169606) (lf 6936768500368374268044)) (node (lf 128107668906183) (lf 14362001486) (lf 128107668906183) (lf 128107668906183)) (node (lf 7315726437) (lf 85221278515208) (lf 7315726437) (lf 7315726437))) (node (node (lf 96217938911367) (lf 3391797) (lf 1062968268845580376) (lf 96217938911367)) (node (lf 8929043885775664726162) (lf 864791188510081078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6510223437) (lf 7895990176750040891422) (lf 6510223437) (lf 6510223437)) (node (lf 16040943819) (lf 936838892849070116) (lf 16040943819) (lf 16040943819))) (node (node (lf 1286299) (lf 3342681) (lf 8781442895090918227990) (lf 1286299)) (node (lf 106115288719541) (lf 1008922871206674499) (lf 106115288719541) (lf 106115288719541)) (node (lf 118211661586583) (lf 9298059827641410191404) (lf 118211661586583) (lf 118211661586583)) (node (lf 7584194609) (lf 1098956383531728904) (lf 7584194609) (lf 7584194609))) (node (node (lf 12282355879) (lf 13087637548) (lf 1044926379994939430) (lf 12282355879)) (node (lf 1564855) (lf 116559775957036) (lf 1564855) (lf 1564855)) (node (lf 6241755165) (lf 900825483825446976) (lf 6241755165) (lf 6241755165)) (node (lf 13798700558169410289718) (lf 1062927586781134860) (lf 13798700558169410289718) (lf 13798700558169410289718)))) (node (node (node (lf 10134560903) (lf 3195149) (lf 792724803412164646) (lf 10134560903)) (node (lf 105015240155303) (lf 86866653634590) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772262603) (lf 138553498501216) (lf 15772262603) (lf 15772262603)) (node (lf 1099008067021611172) (lf 85221546950668) (lf 1099008067021611172) (lf 1099008067021611172))) (node (node (lf 1204243) (lf 3375425) (lf 6493992585651732906004) (lf 1204243)) (node (lf 103916265447573) (lf 105558351306816) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430150867) (lf 7379562407478526738462) (lf 14430150867) (lf 14430150867)) (node (lf 139104396091627) (lf 1071953478740197424) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 121506572181645) (lf 3195235) (lf 8707754997987748134934) (lf 121506572181645)) (node (lf 1007679) (lf 136354475016259) (lf 1007679) (lf 1007679)) (node (lf 12691792317210438565960) (lf 1116992774823395374) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1085498367919587536) (lf 8781388844198808289288) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12416589989) (lf 13690830915) (lf 9076626843361478115376) (lf 12416589989)) (node (lf 680003) (lf 16644423726) (lf 680003) (lf 680003)) (node (lf 6510338079) (lf 1117015865775882304) (lf 6510338079) (lf 6510338079)) (node (lf 136905775554793) (lf 7674584201973245181964) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 1138699) (lf 3440925) (lf 1044931880103510064) (lf 1138699)) (node (lf 35737416622125) (lf 900827139401121836) (lf 35737416622125) (lf 35737416622125)) (node (lf 130306155323533) (lf 7896026204447548293148) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577847527) (lf 101165472792632) (lf 16577847527) (lf 16577847527))) (node (node (lf 117108525670547) (lf 3260743) (lf 1044916484390289428) (lf 117108525670547)) (node (lf 31339772698647) (lf 1135012667535679552) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974726248130400632852) (lf 1117010365935960094) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 9298240007368016167116) (lf 972886381565771846) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 12886196380) (lf 3375473) (lf 8707655926492527198244) (lf 12886196380)) (node (lf 4362575901) (lf 100066027552796) (lf 4362575901) (lf 4362575901)) (node (lf 1117015867454570696) (lf 8855446057362144362542) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 68727329415221) (lf 1044909887320522760) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1400875) (lf 16107044931) (lf 936849882932084792) (lf 1400875)) (node (lf 98531217821732469624815622) (lf 12214452278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 123709890961617) (lf 8855446073854818779212) (lf 123709890961617) (lf 123709890961617)) (node (lf 1007731) (lf 8707655913298387664908) (lf 1007731) (lf 1007731)))))) (node (node (node (node (node (lf 155655) (lf 139104664527037) (lf 891789696731480076) (lf 155655)) (node (lf 15772000427) (lf 2031811) (lf 8560181064089500958776) (lf 15772000427)) (node (lf 1035937878814244998) (lf 16644489270) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 843877) (lf 1008923970718318670) (lf 843877) (lf 843877))) (node (node (lf 11476787339) (lf 3408159) (lf 891813890819145784) (lf 11476787339)) (node (lf 7583703087) (lf 1080958476085649452) (lf 7583703087) (lf 7583703087)) (node (lf 1062970472097464460) (lf 8265006121918684200988) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 15503777959) (lf 114358739755088) (lf 15503777959) (lf 15503777959))) (node (node (lf 117110136283269) (lf 3440973) (lf 8560262109091584475156) (lf 117110136283269)) (node (lf 93694038668630720082395158) (lf 954873085252239432) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510599237781) (lf 1117024659587334174) (lf 121510599237781) (lf 121510599237781)) (node (lf 9298240007367613317292) (lf 972891879123910736) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 15033958556) (lf 3473779) (lf 891802890871013412) (lf 15033958556)) (node (lf 4094009373) (lf 116558702215196) (lf 4094009373) (lf 4094009373)) (node (lf 778323) (lf 7896071253637961613364) (lf 778323) (lf 778323)) (node (lf 139104933028083) (lf 7969885227341442498568) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1335443) (lf 7584096321) (lf 747678911533727764) (lf 1335443)) (node (lf 97318390292621) (lf 918820090991370268) (lf 1107999865461932100) (lf 97318390292621)) (node (lf 44535120437257) (lf 131954818023496) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990887) (lf 10403037307) (lf 1990887) (lf 1990887))) (node (node (lf 95118293049477) (lf 3375405) (lf 1044943974731415622) (lf 95118293049477)) (node (lf 1080969475564880044) (lf 819754092724666420) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53331750412365) (lf 9298167905236374257692) (lf 53331750412365) (lf 53331750412365)) (node (lf 16712016101) (lf 792716006044074006) (lf 16712016101) (lf 16712016101))) (node (node (lf 118209782210711) (lf 3359063) (lf 8707610882799672016918) (lf 118209782210711)) (node (lf 9076653869361651925158) (lf 1135019269370642508) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151126) (lf 9297978762848117375020) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 62129856946225) (lf 8559919828922833928200) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 15369347237) (lf 3383707) (lf 6789194543922755797030) (lf 15369347237)) (node (lf 4362592303) (lf 123155906297886) (lf 4362592303) (lf 4362592303)) (node (lf 1663131) (lf 8265006136212335362102) (lf 1663131) (lf 1663131)) (node (lf 9298276040563618513108) (lf 9003083039456151584776) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 10000375941) (lf 3482023) (lf 747687707626749988) (lf 10000375941)) (node (lf 8707709976289488437388) (lf 1135014318951071772) (lf 8781623070961850581072) (lf 8707709976289488437388)) (node (lf 128107132035209) (lf 117661971955796) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693637) (lf 1062934733338279944) (lf 7315693637) (lf 7315693637))) (node (node (lf 95668115988614) (lf 3506487) (lf 1071986463216615532) (lf 95668115988614)) (node (lf 64325255864357) (lf 1008906378532118582) (lf 64325255864357) (lf 64325255864357)) (node (lf 123709085556937) (lf 810734799580200990) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727060930637) (lf 891803996086911014) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10478020865789331144716) (lf 3490139) (lf 7674674279463350894614) (lf 10478020865789331144716)) (node (lf 16711622839) (lf 1135023665269669972) (lf 16711622839) (lf 16711622839)) (node (lf 9076798002144061571270) (lf 136350985207852) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 111225344864161882050265136) (lf 7674512142180183867400) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 8486322024707295297670) (lf 12215148598) (lf 8560181054193896308774) (lf 8486322024707295297670)) (node (lf 4362543153) (lf 138550008840236) (lf 4362543153) (lf 4362543153)) (node (lf 15101304989) (lf 1117004870659440704) (lf 15101304989) (lf 15101304989)) (node (lf 16712130775) (lf 666609715228344332) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 13355835527) (lf 3490065) (lf 972868788507312166) (lf 13355835527)) (node (lf 131403384971431) (lf 1008893184392585246) (lf 131403384971431) (lf 131403384971431)) (node (lf 59928820162629) (lf 7895918118056491204636) (lf 59928820162629) (lf 59928820162629)) (node (lf 7047274535) (lf 1062934733606715404) (lf 7047274535) (lf 7047274535))) (node (node (lf 12013723795) (lf 3522881) (lf 7305703368091958116372) (lf 12013723795)) (node (lf 134702322458773) (lf 963877535526600768) (lf 134702322458773) (lf 134702322458773)) (node (lf 16309182611) (lf 7822338308443889827870) (lf 16309182611) (lf 16309182611)) (node (lf 130307900154029) (lf 972878684984377400) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551960982613777399830) (lf 3228009) (lf 8560262110191096102934) (lf 10551960982613777399830)) (node (lf 1548443) (lf 136355549569136) (lf 1548443) (lf 1548443)) (node (lf 119311441764553) (lf 8855301942174068244526) (lf 119311441764553) (lf 119311441764553)) (node (lf 1990771) (lf 7969741112153366380552) (lf 1990771) (lf 1990771))) (node (node (lf 15637717129) (lf 14228414548) (lf 7674737344151785357360) (lf 15637717129)) (node (lf 97926681115943860034904130) (lf 112162266251316) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1843423) (lf 963880277192065096) (lf 1843423) (lf 1843423)) (node (lf 136905775325369) (lf 747674508521160716) (lf 136905775325369) (lf 136905775325369))))) (node (node (node (node (lf 1106053) (lf 139104060407996) (lf 1062926485121695756) (lf 1106053)) (node (lf 1417261) (lf 711654507528044572) (lf 936857579513495620) (lf 1417261)) (node (lf 44535120453701) (lf 12885540928) (lf 44535120453701) (lf 44535120453701)) (node (lf 827427) (lf 136354475016270) (lf 827427) (lf 827427))) (node (node (lf 1155085) (lf 3522847) (lf 1062950676659535928) (lf 1155085)) (node (lf 7583834161) (lf 1135001675037114412) (lf 7583834161) (lf 7583834161)) (node (lf 52232238784583) (lf 7896125283639350624284) (lf 52232238784583) (lf 52232238784583)) (node (lf 1621357445551800420) (lf 130852286742638) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 954862087049461892) (lf 3359055) (lf 738672806824542230) (lf 954862087049461892)) (node (lf 135802102669491) (lf 136352865214536) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406036) (lf 7527055302971760164908) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 61030076637231) (lf 1044953871208480856) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 1351843) (lf 3252619) (lf 7674737337554715590692) (lf 1351843)) (node (lf 12953559213) (lf 16644276252) (lf 12953559213) (lf 12953559213)) (node (lf 680011) (lf 7822338320538517733428) (lf 680011) (lf 680011)) (node (lf 139104664576181) (lf 7969930263337716285448) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 872488965) (lf 3162371) (lf 747680011045355542) (lf 872488965)) (node (lf 97318390243469) (lf 954852741669879836) (lf 1098997064119550020) (lf 97318390243469)) (node (lf 57730333810761) (lf 116561923440716) (lf 57730333810761) (lf 57730333810761)) (node (lf 1925315) (lf 85221681725448) (lf 1925315) (lf 1925315))) (node (node (lf 774704907278172292) (lf 3359023) (lf 972891878251495504) (lf 774704907278172292)) (node (lf 7717969971) (lf 954862082686738484) (lf 7717969971) (lf 7717969971)) (node (lf 5436465225) (lf 7084324430306089467934) (lf 5436465225) (lf 5436465225)) (node (lf 16175145161) (lf 792723697592205339) (lf 16175145161) (lf 16175145161))) (node (node (lf 963870385950048390) (lf 3490135) (lf 6789194535126662774806) (lf 963870385950048390)) (node (lf 9076653868811560468630) (lf 131948912164931) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441748167) (lf 8265006130714777223212) (lf 119311441748167) (lf 119311441748167)) (node (lf 7584211025) (lf 792711608869978120) (lf 7584211025) (lf 7584211025))) (node (node (lf 125906229502117) (lf 10940022812) (lf 7969786164642314584102) (lf 125906229502117)) (node (lf 4228243487) (lf 95669054717996) (lf 4228243487) (lf 4228243487)) (node (lf 6510321741) (lf 1080963973643878454) (lf 6510321741) (lf 6510321741)) (node (lf 9298262528114529304756) (lf 747675612864626700) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1543577607) (lf 3178761) (lf 891802895702868004) (lf 1543577607)) (node (lf 11142112670088899674150) (lf 819741998096760862) (lf 8707908156658962727000) (lf 11142112670088899674150)) (node (lf 1044949476249747592) (lf 138552693194836) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 6778560549) (lf 85221681758220) (lf 6778560549) (lf 6778560549))) (node (node (lf 5436219405) (lf 3277113) (lf 6789077440436839301140) (lf 5436219405)) (node (lf 93091568025198314593337364) (lf 136351656206390) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 123159329734856) (lf 8855247890182446678046) (lf 123159329734856) (lf 123159329734856)) (node (lf 68726792233005) (lf 828759096714264624) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 85837127663780156267462668) (lf 3408225) (lf 936831191234412566) (lf 85837127663780156267462668)) (node (lf 16711688377) (lf 1080981565829988419) (lf 16711688377) (lf 16711688377)) (node (lf 9076798002144061472918) (lf 1117015864433705004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 132507192074449) (lf 7305586267904576503816) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 15637733541) (lf 12886237248) (lf 7969930279830390702118) (lf 15637733541)) (node (lf 12953559225) (lf 109962840309806) (lf 12953559225) (lf 12953559225)) (node (lf 16980353229) (lf 136352327385152) (lf 16980353229) (lf 16980353229)) (node (lf 136905775308983) (lf 8559955859918876213260) (lf 136905775308983) (lf 136905775308983)))) (node (node (node (lf 7305658333200028598407) (lf 3277077) (lf 1098969578073915430) (lf 7305658333200028598407)) (node (lf 7010555477762724118670) (lf 136352529367070) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 100344827939109294114947140) (lf 7895981168451274506268) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7986798631) (lf 85222218645526) (lf 7986798631) (lf 7986798631))) (node (node (lf 1220629) (lf 3227973) (lf 828743699860488212) (lf 1220629)) (node (lf 9002839869819446395028) (lf 1080969474624847936) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 46734814781461) (lf 1117004868377739294) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104396091597) (lf 108862053597252) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 12819095695) (lf 3178861) (lf 7674593222366639472676) (lf 12819095695)) (node (lf 1466539) (lf 138555109433468) (lf 1466539) (lf 1466539)) (node (lf 123709622493385) (lf 8265060175009817395246) (lf 123709622493385) (lf 123709622493385)) (node (lf 16443662547) (lf 7674638242969750470664) (lf 16443662547) (lf 16443662547))) (node (node (lf 15637880969) (lf 14362894422) (lf 7969930285327948841008) (lf 15637880969)) (node (lf 97926681115943859833552900) (lf 123157382692916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1826975) (lf 8265105225299742343240) (lf 1826975) (lf 1826975)) (node (lf 136904835801273) (lf 8707610877302113878028) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1597573) (lf 16510730462) (lf 7969930265536739541004) (lf 1597573)) (node (lf 59926672416805) (lf 783712101566103580) (lf 1071965570347876420) (lf 59926672416805)) (node (lf 48933703852103) (lf 131954281152576) (lf 48933703852103) (lf 48933703852103)) (node (lf 942147) (lf 1117024663211212884) (lf 942147) (lf 942147))) (node (node (lf 3020136461) (lf 3260709) (lf 108861181182020) (lf 3020136461)) (node (lf 132503030849709) (lf 819750794189783086) (lf 132503030849709) (lf 132503030849709)) (node (lf 100949364644900102929465414) (lf 963856087936253980) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1621357445551784008) (lf 828747553519894548) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 47832446984211) (lf 3490127) (lf 8560027923010472411158) (lf 47832446984211)) (node (lf 135802102669463) (lf 954875276826345539) (lf 135802102669463) (lf 135802102669463)) (node (lf 1761367) (lf 7527082324569524437036) (lf 1761367) (lf 1761367)) (node (lf 16175194343) (lf 639588122027458568) (lf 16175194343) (lf 16175194343))) (node (node (lf 1351717) (lf 3449251) (lf 7969930278730879074340) (lf 1351717)) (node (lf 12685058205) (lf 98966650126366) (lf 12685058205) (lf 12685058205)) (node (lf 1810643) (lf 963869282075787316) (lf 1810643) (lf 1810643)) (node (lf 139104933028021) (lf 9002947931467330224136) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 891795199121473558) (lf 2483134469)) (node (lf 103915460010125) (lf 1008913529384468508) (lf 8707800060372300988486) (lf 103915460010125)) (node (lf 119311039013063) (lf 16644669516) (lf 119311039013063) (lf 119311039013063)) (node (lf 1597603) (lf 747682759421771784) (lf 1597603) (lf 1597603))) (node (node (lf 7527046286980775231620) (lf 3522863) (lf 1098992667818098768) (lf 7527046286980775231620)) (node (lf 12282388627) (lf 136351522775092) (lf 12282388627) (lf 12282388627)) (node (lf 62127843418185) (lf 1116987276191432734) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040960235) (lf 90170355908644) (lf 16040960235) (lf 16040960235))) (node (node (lf 237595) (lf 3227993) (lf 7969786155846221561878) (lf 237595)) (node (lf 171527639580724) (lf 138546787237955) (lf 171527639580724) (lf 171527639580724)) (node (lf 119311441649815) (lf 900814488709169196) (lf 119311441649815) (lf 119311441649815)) (node (lf 62129722695761) (lf 936826796946096136) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10847144907794593103878) (lf 10603749406) (lf 891803990382641190) (lf 10847144907794593103878)) (node (lf 1581247) (lf 109962706092076) (lf 1581247) (lf 1581247)) (node (lf 8389369941) (lf 9298167919530025418806) (lf 8389369941) (lf 8389369941)) (node (lf 65427854778423) (lf 936826797214531596) (lf 65427854778423) (lf 65427854778423)))) (node (node (node (lf 4764917767) (lf 3326217) (lf 1071946880798015524) (lf 4764917767)) (node (lf 11142328850567594852390) (lf 900827138461597726) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1663051) (lf 138552827412566) (lf 1663051) (lf 1663051)) (node (lf 16443613413) (lf 747682759690207244) (lf 16443613413) (lf 16443613413))) (node (node (lf 149538950479884) (lf 3473723) (lf 8559964871516177481748) (lf 149538950479884)) (node (lf 99517816152213) (lf 918839882200670272) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 8264961087021922041886) (lf 1728595) (lf 1728595)) (node (lf 110016824881924623630434348) (lf 972874286937866288) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 12684861581) (lf 3514795) (lf 7674737329858134196246) (lf 12684861581)) (node (lf 516147) (lf 1080987066810892384) (lf 516147) (lf 516147)) (node (lf 48934106603593) (lf 8264952088618760306734) (lf 48934106603593) (lf 48934106603593)) (node (lf 132507057856689) (lf 7305649318299359805448) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 12416508041) (lf 13422362691) (lf 7674674293757002055728) (lf 12416508041)) (node (lf 565315) (lf 117659421818926) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 1117010368217661504) (lf 1826911) (lf 1826911)) (node (lf 16577781943) (lf 8559964867118130970636) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13490004103) (lf 3326231) (lf 891809492772634672) (lf 13490004103)) (node (lf 8781505959783715618958) (lf 864785690951942188) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912724082829) (lf 1116988375568859164) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577798375) (lf 90169483943972) (lf 16577798375) (lf 16577798375))) (node (node (lf 10182981046450943836164) (lf 3162439) (lf 891794094777991188) (lf 10182981046450943836164)) (node (lf 31339772796967) (lf 136352327295040) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 1117009266424315934) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104127590573) (lf 129752774836292) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 15100797085) (lf 3162479) (lf 7674638258362913259556) (lf 15100797085)) (node (lf 1548349) (lf 94568469331996) (lf 1548349) (lf 1548349)) (node (lf 1008925627905638600) (lf 8265096203806836424750) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16309182643) (lf 891787497708224520) (lf 16309182643) (lf 16309182643))) (node (node (lf 1044936279761125512) (lf 15033983072) (lf 9076770958549554233392) (lf 1044936279761125512)) (node (lf 47833655336967) (lf 105565330604086) (lf 47833655336967) (lf 47833655336967)) (node (lf 123710025179345) (lf 136353132691532) (lf 123710025179345) (lf 123710025179345)) (node (lf 1121531562716496056) (lf 7674638245168773726220) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1597575) (lf 135255903944894) (lf 8707908114877520871436) (lf 1597575)) (node (lf 90673421238059478307651620) (lf 864776894858919964) (lf 1044949469739221060) (lf 90673421238059478307651620)) (node (lf 48933166964745) (lf 13422411848) (lf 48933166964745) (lf 48933166964745)) (node (lf 1990885) (lf 1117024664016519264) (lf 1990885) (lf 1990885))) (node (node (lf 81000834017453136196747268) (lf 3211559) (lf 129751902421060) (lf 81000834017453136196747268)) (node (lf 12953460909) (lf 1008901980485607470) (lf 12953460909) (lf 12953460909)) (node (lf 12322920488879407095878) (lf 1117010365801742364) (lf 12322920488879407095878) (lf 12322920488879407095878)) (node (lf 15638257865) (lf 738675561106538518) (lf 15638257865) (lf 15638257865))) (node (node (lf 10256777044238822162438) (lf 3391829) (lf 7305658333195195957270) (lf 10256777044238822162438)) (node (lf 105015642742935) (lf 1080976073842098252) (lf 105015642742935) (lf 105015642742935)) (node (lf 65427317907527) (lf 9297969755648862617644) (lf 65427317907527) (lf 65427317907527)) (node (lf 16040911023) (lf 6493884492663606050824) (lf 16040911023) (lf 16040911023))) (node (node (lf 10773348927598900822020) (lf 3416479) (lf 9002947946860493013028) (lf 10773348927598900822020)) (node (lf 16980091037) (lf 112160789856286) (lf 16980091037) (lf 16980091037)) (node (lf 1827019) (lf 1117009267900710964) (lf 1827019) (lf 1827019)) (node (lf 139104664461525) (lf 9002983960264349253640) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 1062931984961863702) (lf 4630814725)) (node (lf 8707709976289488486564) (lf 136349911375900) (lf 8707836089169320017990) (lf 8707709976289488486564)) (node (lf 119310502125705) (lf 15033172046) (lf 119310502125705) (lf 119310502125705)) (node (lf 7852597349) (lf 891797947497889800) (lf 7852597349) (lf 7852597349))) (node (node (lf 783713206178758790) (lf 3424565) (lf 1098997065864609880) (lf 783713206178758790)) (node (lf 1482805) (lf 918834384642531382) (lf 1482805) (lf 1482805)) (node (lf 7583965261) (lf 8264925058224903012382) (lf 7583965261) (lf 7583965261)) (node (lf 16040943787) (lf 936838890701586468) (lf 16040943787) (lf 16040943787))) (node (node (lf 1302683) (lf 3359067) (lf 9002803823975835500566) (lf 1302683)) (node (lf 12416639157) (lf 1080980466318344259) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164759) (lf 7896125292435443646508) (lf 135804116164759) (lf 135804116164759)) (node (lf 7584161873) (lf 6051198663690790535176) (lf 7584161873) (lf 7584161873))) (node (node (lf 11745419399) (lf 11678277678) (lf 1062940778772856870) (lf 11745419399)) (node (lf 12819226783) (lf 117659287601196) (lf 12819226783) (lf 12819226783)) (node (lf 8389369885) (lf 8855337980866691924032) (lf 8389369885) (lf 8389369885)) (node (lf 16712130803) (lf 1098956383800164364) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11208302727) (lf 3244301) (lf 828753600431194150) (lf 11208302727)) (node (lf 97318524477583) (lf 107212987547678) (lf 97318524477583) (lf 97318524477583)) (node (lf 13758980235) (lf 16644964464) (lf 13758980235) (lf 13758980235)) (node (lf 1892455) (lf 891797947766325260) (lf 1892455) (lf 1892455))) (node (node (lf 1543675923) (lf 3408193) (lf 7674584206371291693076) (lf 1543675923)) (node (lf 134702859493557) (lf 107215269249088) (lf 134702859493557) (lf 134702859493557)) (node (lf 16309199059) (lf 7527136360068471586846) (lf 16309199059) (lf 16309199059)) (node (lf 132507057873101) (lf 1098975076504469552) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 8117414155484147122316) (lf 3309923) (lf 8781541974282720559126) (lf 8117414155484147122316)) (node (lf 94905178124558540946620442) (lf 136354475827296) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1549287205854937160) (lf 7379562416274619760686) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 1085498367919587504) (lf 9002749773083725561864) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 11879620745) (lf 13691805772) (lf 891809487940780080) (lf 11879620745)) (node (lf 1630403) (lf 138550143057966) (lf 1630403) (lf 1630403)) (node (lf 6376054863) (lf 9298167925027583557696) (lf 6376054863) (lf 6376054863)) (node (lf 136905775554777) (lf 8560027917512914272268) (lf 136905775554777) (lf 136905775554777)))) (node (node (node (lf 9814001136677395988491) (lf 3473693) (lf 1062946278613024816) (lf 9814001136677395988491)) (node (lf 3288719405) (lf 918828892922937388) (lf 3288719405) (lf 3288719405)) (node (lf 1062970472298815690) (lf 8264961085922410414108) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 16040911047) (lf 10403037252) (lf 16040911047) (lf 16040911047))) (node (node (lf 117110136283283) (lf 3293511) (lf 7674737328758622568468) (lf 117110136283283)) (node (lf 65424767508519) (lf 1135014321366990912) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726246480931749908) (lf 9298122870339612098590) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9298240007368016167084) (lf 1044943975603830854) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 15033680028) (lf 3457393) (lf 8781442902787499622436) (lf 15033680028)) (node (lf 8389140541) (lf 105563585773596) (lf 8389140541) (lf 8389140541)) (node (lf 1117015867454554312) (lf 1117015864567922734) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 68727329169461) (lf 1062924286098440200) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3154485291) (lf 16107724912) (lf 972878680487919672) (lf 3154485291)) (node (lf 118210990497927) (lf 116560447045686) (lf 118210990497927) (lf 118210990497927)) (node (lf 15101305049) (lf 1117015866581188684) (lf 15101305049) (lf 15101305049)) (node (lf 1007723) (lf 9002803818478277361676) (lf 1007723) (lf 1007723)))))))
set_option maxRecDepth 524288 in
private def p36454 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x22044268849124e25e44d182fb19f12636232858f0b12160c1d683a507460d741ac835301960334039804f00a6002c0028001131a0bec67f849f0e1220742f585ef174a155429683e9124e23b4477884d106a20dc453899d1196217c402833b013e0b1c10f4cff86ba0d4c039804f00a6243c489884d108a26744958cf9900a14b427892b4931b066422d84650b1e16242c1835d06b20d5c1a980cb019a01cc027805100a6002c002800112f22134453899d100a13c432583e9256a23bc41b885f013e087c95f877d8efa49743db88c78616231c296497987560d5c027805100a6230c487830b093e002c00086690e2225dc4bc8831106e23ac4c683eb07d2182c2aa87b88ce703342c4846508b606644c283ab074a0d5c1a980730ce62306414884b80a6002c00089a9135626b44188835106e25dc47688cd07d60fa419d86070c9e13cc16887111182212c24f4985874a01cc005800109e20fa44768835135620a24b0c845125519ce362819908ca0e94039800b000220a44d58673106a13cc47683e88f031c2440c467388ca0d5c0658073009e01440058001135226ac41888351316217447692c707d60fa442686070c16155446187b9061506662f8845b08ca163c2c4858308ae0eb41d283a306b60d641a980cb019a01cc047804f00a6002c00280012586213443c88a71042066465882fb0f0219cc27883e9256a23b4477852d106a20dc49588cb10be211419d809f12260b1c24f8725043d1e062a98073009e014c0a580ef09e64ad4296892b108a244c24f8709103a16542ce85ef090e143467346738f021c8c1d1835d06ae013c0288053009a206c40e87090cfa127c4888913108621144c2892b12c21dac296892f09a633e439a86470ce6497267cd23722c60f7c650c545081524be24392bb0ba232ac3e38ca0918f24bc4ab88c69963013c0288053075a29be30887818b2a17bc2438b9e8c230e8c1ab881b103a1ecc384830b093e23144cb89128333160c961884d1042229c43c8073019616242c7846508b60d6c1ac835706a6013c028800b000a0004362819909e2192c1f492b511de23c441b883b10be26243c087850c221ed467f892f1092231c18582c9058e052c10f809e83334b0c426882112fa22ec43c8073019a032c2c4858f08ca154c1d683a507460d741ad835706a6013c029800b000e000495b82fb033203bc27983e9256a23c4296883b125621bc42280f712264a9424f8709103a16542ce85ef0a1a33e467386fb1961066619885f10aa6116c232858f0b12160c06580cd00e6013c029807100160014000814b14de155429683e9125224ac47688ef1086211441a8837130a244c465885f0ed6127c19d809f0e160b440cc925c94df11946ec8b9f174a17ac40d881d0f8e1f443ea86b71a1229bc53586f50c713766362872308ca115c047800b000a00042f7881d0e121adc3a3868b0c820fac477883710be027c1078dd909a61c0422a86570ff237926ecc5ef103a1adc40d867d027e49fc9628de30f8e3762962c6f50b9e4a142d484810ee6135431c84510a762b8a93fc13f24fe1bfc32b87f902ea32aa93fc6f50b9e0e4c94285a9253249fc40652b7819a032c2328879114e22ec362897d06ae0d4c0398053001600240038001256e0fa447788f111e620dc41d883f10be21bc44c92c5258f22ec453887908ca160c1ad835906ae0d4c002800102960b3c04f92bf043d4ade36284650b060d6c1ac835706a6002c002800109e615540a582cf257e087c04f885f106e23bc1f586410e8e1c2495b52c581f203dc16692a50c9e0672961c0cd0b12013c02880531186243c493849f0e12208465e4cff80e6013c02984f10c964ad492e87b50a5932f62c78589075a0eac1d283a306ae206440e87b30bd617bc296830b19c233fc65e833107264b0614c83d4a57f002c00480010c9e0fac0cf92bd91e6252c44c52bb8b9e121a95cc299071e4a5295bc3a306b20d4c3628821043e20742f585ef19fe32cc37d8ce8a56b002c00083e90abe4ace476899b12694ac61ad835706a60b440a592af917e265c43e525d8016002400083eb0c32497447552ad869e1ac43fb52ab8016000432083eb0d264aa6476899b12c94a9e09f814301814a9604b925901ae16042c1886910961262951c6b70dfd4a864d388baa53f080c138529d8cee1aca94dc2030df2069c11f497f908e25fa94cc193032a0dd294bc58310d21274425c84b12314a561018242a52722744cc88ea9a730a3c1448d38a523117c2d4528f86ca09c2939c3a524e54a36423886501ad4a2e46f887b933e21ea433c84910cd4a261ca82030526068c943847d047d4a1e0d18395047922f64cf88bca50b0f841f185a8a50711dc2d45281871216fc92c527f8ede18e293ec3df0cfe01ac203527b8d92088a93cc203072a0dd293bc1370b7e052a930c58124c149d61ca81a3048935661d383a51ab149ce1558308a4e32244937c999113903160628019018d239e42588e6916f212c45b495b9062256c30c48b3930222ca457c9a7115d49b6070802a8a1f1374287526b835207da934c05b0181499e46e9265934e2212446c9571119498e1b18326a4c3160c24e525f872a08fa92ec99912b5496e4248880a4b304dc04b814d24af035c92ac87b133e218a929c45d08fd494636183730b51) (ReplayFast.packedGroup 6 0x2e7c0cc8b9c918305e40bd8b7490bf001442f8c3e91772e2c0ba8ba690bf01cc232800507560e9404788bb1182115c6e08dbd1a56217c6e6882111863742477c3df119b1a1c20548c191822f4a463d07902d644d2460c457177630b460f838f053e217c94a88bf98821bec4108c44917700141d28c0f012e0014436c3ad10972e8441bc175170919ce3398299172a05d45bc467387aa0e441c98b908617064434381c6800b11942c4858308ae0d4c06580cd00e6023c027805100a622ec1858005254a212c2f383ab074a0e8c1ae835b06a6013c0288053103a18443848331093e243c426887912fa26740a5883710da1c6c60685c30332121c6df86c50ce521b66b081991abd20de41b8bb903322eda42fc6f31bb1212e1d28c15075a0e8c4258331117e1842425cbc1106f0e3c415c29f07a919ce00580010e8e201432082c907d60cec10fc8ed1336232a0ccc5c3098e120204fc38f07a9001618588bb033211942c483ad07560e941d180cb019a01cc027805100a6002c00280010ce630cc2f3881d0c221c2424f890f109a25f4425882b043e027c42f883711de0fac32086470e8d087e364821e90971c6c6b08179197520ae649817719d919ce18588bb08ca16242c183ad07460d741a980cd00e6014c0058005000219cc04f885f106e23bc1f586470c9620144ce884d121e230424f4673811e01cc22b830b033216241d180cb019a013c02880530ce6179c2e1881d0c22121c38486c5093e212410f4673811e01cc1d6845711760c2c0cc85890746032c066804f00a2014c45f881d0c221c2424f890f109a087c36286c91095087e4ce88a70b060d741ac83530ce6087c1638804861722ec232835301960334039808f00a60c2c95285890b06231c1d2804f00a2014c61985e70c2220ac4d589ad106a20dc47688cd10d9231e22b85890b060e94027805100a620ac4d589ad118e20d441b85e711da2334308886d90da0cea463c3ad07560e94027805100a626ac4d68835106e23b4466886d067618442ca85ef090232fc66692891969230e37d92ba90db002c00083eb07d2192c32780f3256119ce48e88a708ca163c2c1835906a6002c003800500024afc10f809f10be20dc43688ef01ea0fac1f4864b09f90c2e027858f0b12014c0cc80cd1186127c48988451256149445d8465075a0e941d186730616179c40d88c70f8e32540bb8cee918f323c0bb8ce88ce7014c02780cd0b12163c0cc88c3093e244c422892b0a4a023c22b88bb074619cc3628487125e165440d48c391760eb41d188c18e1220742f388bf8bde2e9a45dc589019a014c2c181990bea2534426890f093e1c24027858f124e14941d683a31309217633092aa9097120c24385d1191613246514849934e243a385c97b10dd1b664c78972861732446e2817519d50b462e184808333066422d84650b120eac1d2835706a6033403987b7061613c4168884b10590b4618582fb00e611940cc87b709e213cc22d858f0b12160c1d280cd0016002400280010db20b4432386c907d623b447788f3106a20dc41f88cb10be226419d809f033a4ac2168c0730f6e13c4279835d06ae0d4c0278053100a33fc4ce89a1093e2134422870b124e260c45f852d0ed60b4236cc35306ae0e9422d819906160bec36c884885a3158492e893b0c9e20fc16888d106751b6603984650f6e13c4279858f0b12013c029800b0002191c1f588ed11de20d441b88cb126a25cc19d85610db214b410d8cf890930c2c17d807308ca06643db84f30b1e16242c183a506b60d4c02780530ce6052c43c884d124e14b42b0882b126e1df64c789ac8ce711941d2835906a6032c0668073009e0144029800b000a0004339884d114e20ac4d5883510ba23b404f83eb0c9e087a339c58919790c2e1ab85890b1e119422d81990efa192c323858307460d741a980cd009e01440298673100a0c2c4ce467388ca066403986730f6f002c000856325660fa23c0c99b11d91df6039804f00a2014c005800107d623b441a89350efa1582339c199074a19cc41a89ab10551df646387b70f6a4972339c4f309e211942c483a306ae032c0668073009e0144029800b0002217447683eb0c8e4b1c185c84d1186243c185849f0f661e020ccc6730332116c232858f0b12160c22b835301960334039808f00a622ec9528cb1131a23041ad83530efa21240a5498d8016000432386d507d625cc4c788ee917729bc17d819908ca163c2c483ad074a0e8c1ab8353019a01cc0058005000223044c6864707d623b447788f1106a20dc41d88cb10be21bc19d809f0436200c45d527f929a37964d389269177013c0298007000222ec95a80f70a5a33e616892a1124d22ee279855505a222ec426890f093e1c244c2ccf91039230622d858907560e941ab835300e626144604cbd9186243c4938cbd0e12127a537c67308ca162422b83ad019a023c027805100a629ba6ecc4c9090533e62f585ef1749268e43d894e92f3211c48a48a9933e22a2440c84d121e127a339c6c50332116c232858f0b12160c1ad8353019a01cc33988490efa052c4c6477d86ba0d4c02780530016001c00084f307d24ad4478883b10de03e43be82fb059214b44028927134e26723bec35d06ae0d4c027805100a625e4426899d100a192c3be484986ba0d4c027805310f2)) (q (ReplayFast.packedGroup 6 0x322c02584eb09e244fc173865b0362043c089839b196b038c1ba4cb189e6322a657c0cb019a01cc0288053009a25cc83b905d07be1a1c1ad840b0a8a421483c8ca1801600240008437087241ec83e86410cc6243c04d869312ca20d444988ed033a0fb482484eb09e613c4814908301c2012c173810e92e705ac4b9489b8cc21904004800110ba1a4c04d896d033a2106420889a811b050c0464c9384ba09641ba4c8b80160004320866114dd30763208a6f8d264aa41f649ad8abe4ad449a899b013221ac07b49ab8abe4acc1f64985a06e097c88f48c392f624e245dc7710579211e04480c0908b0b246cf484387be101241bd03904be44821adc3df080d0d4e89983df11750c361ef8836813f0a6c26a4005813e05141a9808f00e603340658005130a02640bf8299026e0ecc124804f00a60134421898302c622244458845108e231448a835b17723074616838f040608f42f1849f0e1209c413a81cf061a21748f8435b85320ecc4618bb7183e080c2f1849f0e1209c413a81c106b5260e9538e7a910b0084099467387660f5205dc0bb1109027e4c28353000a0bd406580cd011e013c0288053009a0a64339846308ca260c09e839102f60ecc4d58203047a4a544d682030766134c04f874b039609c24c1c29907662dd45bb813902c60e3c1018889250e21145bd88c50556260c18349ada26a21b41ba49ab97262f045dd813902c617744d0467386a6032c06680730ce5268624c898d92f2222a04fc3b3013d26161a980cb019a01cc04b809b0ce525ce060802102510c3617a804f00a2014c02680c104ca0084094913308720c32461c199098e230a339c04d00a6014402782f505320ecc339813d072225cc818907720ba04c443685eb0a8a0dd4133881e92e70ecc027805100a601340608021004a04a4899911b0d0e09b420589278bd62072186d13906ea243c186467387662e0c0bf8b810bce131c40e907904da46b21adc3b305ea0304010802504da20742f5840b026644ca186c2a906190d4e1ad829902f2032c0668073011e0d4c04c8673176e3074612838f252a1bcc37d8c27104230aa339c299009e0144029804d0ce640c483c907720ba0f7c21c868720fa243c6509084921f198c9554673809e0144029816b226a44cc88d843904da44e442e913c86b7032c04b8353853204fc1d9804f00a2014c02685ef06a60d6c0b943538bde05d44d9816b20ee4174343840b0a8a206a002c0cb019a01cc027805100a601340028353075a0eac1d283a30ce62e6a463c25f206922fe0e386810d0a207a45dd133223620de34384068ce719cc5e685ef106e05ac84b906107be1a1c1308972906f04fc0b9825f223913b60c881c686a70d4c1d683ab09da2e541a984ed075a0eac1d188bb028a20dc0bf48bb85320bd44608b9302fe0e3c101813d06ea44c4436c0e7025113b61d5886d09da19ca436c2990ce741d40b5913086a7023c04b809b075a0eac17a8353172a19cc09e8391173e0a642e8815f2262212e07081288ce70eb45ba4353875a230445d8673109500161d683ab074a032c0668073009e01341a9800510da023c42f8099117e337465c8caf19be131c1498199118741e422f80c0917f2f346058bb5181a131c14988c690db025c42fcb9b02ee2dfa002c00506a60e94607400586a60eb41d28b9b06a60eac1d2800517990d6e88d826d103903f648780bb934e2532002c13f01760d4c00283a507460bd4066808f00a617bc60a8187176a273c1ad839b04060a4c6088375250e17340af80fd057a1dd440d40bb86a600141d683ab074a032c0668073011e025c04d8b9b179a04fc0278053009a002c003800110be274c60a8187181a273c1ad8c1107d223c441d886f01ee02ec81888bf205102ee0b580bb109a433242fc5ef027e0e8c027805100a6013400580070002274c60a8187181a273c1ad8c1107d223c441d886f01ee217c0b9886d204e22fe07081030056082422f808c90db098440e485f82d602ec12f90cb109b040c07e802a86a70eb41d580cb019a01cc0268353106f20dc421c08f02f223045c98b9501320e3c14a929511862e7c22f8475018241e241bc09711810d4e1a9883710da05140bf483786a60eac5e9835300a6014402780cd124e023c41b809905322eec61f8c2d071e4a5437988be86a7014c028804f00e60334002835289db0a7c5d7435b86ba0d6c2ed85ad0932243c488884d108625344a085f509da164a1a9c927011e217c0a2809906a605fa308c5c90a190d4e1d583a306a62ebc5ec85ef071e176c14f898486a70e8c1ae835b06a617bc14c8611184a30cc5e0838f04064a5494d92870d8a1bec3738bef18ba16fc4c6890f109a21e44ce814b100a03bc079877b1892316c2b985c90a2926364f989f70932126c2ef870918a2207c3e887d50c7118461d185db103a184438d833107aa0e4c1c78bc710422f0a42fc3ad075622ec42f85db07560e8c0ba85ef16ee2de41c78295130b18444c1c33107a9249e1d68097124e212a4b9c40b126f151440f492f87be102a493c3ad075622ec339885f972a0a641d68b7507220e8c1ea834f175519ce1d583a302ea17bc5bc881d0ce61c6c5c646738bb60eb41d583a30c220cc44108672800b0eb41d28073011e115c232800510be249c6e081991b79249e04788c382f2) (q (ReplayFast.packedGroup 6 0x471c026802100a2014c831816b0256004419883b91d8e0a640f08185183a45b430185fb238a16a4855853f09ba438c19382b1021d4a96467893906720f140c285f10c0615848e250ab80a2014c10f91b69d43056c028805313163a84831498b82b6032c029804d0322262c83b92a52156098434081d5038e429c19190ad0cc64ac2952c15b0196014c4c59077254a075485386612563014c065907703aa429c0028073001200040e481d1209e421c321869312ca25a441a883b1126233c0ce8339041e086c1e282a70eb242a2952c1bd02b6032c029898b20ee00140398c0717f21ac40e490a7209e226c84b498b809a262a950c6610e521a5294ac25f018d46b60438265017d262e66f81bd12e520c61c8817e8f6f232446788311076262c4b485438f7a182c349415b81960334028804d02b61edc8d690650a8643860b590618256333601080c08a873b2429e854302d6337c42385a9053230760c285c702f924de005800118391ede0ad80510f6e0134666898520d2032c82e83df00e6102c830861b0c4a197c33f92ab20da118c236889b20d624dc8234ccd8f6e01440ad854520e214dc833851701964174039804d11e241a483086630c8233323dbc15b01960144026816b19be4a9c3db80c1108e008409585430a7a16a43008185053246bc026816b01820084095851719be056c065807300a218040c2817f02aa1744269829d21c226b48d450b985720dd24c2c3df087219e4204491585620c9a0adc915252a07240ea89850646056c06680730012000466f90b92162414433186430d26259441a8893033a026c9559098a52b06f44c248cb9a56232a4c2c91502b60334026830b04be42640ad8915009a2614185528987320e740d84dcd9332258a650c4eb107624e42af4915819a032c0ad907919be06f40ad80cb019a01346e6415b8d0e0f7c026815b0815087e327800b000213cc16283ed043e0cda12ec0e1025d056e2a285370a86056c066804f00a60134478825d06160c4c18f81270fee310c5d581390bc605944458981122a127c384881e84bb098412e881e82b7032c0ad90750196056c343807307be01341ad840b0a8a3284842415b8d0e0f7c065804d02d6337c42389830816099413585430a7a16a430089730632056c0bf525d92d247c64bd88ce8f6f0f7c3db49378eb208c438040058196013c0298005126e453417a804f00a24474463c04f009a0c2c4639130a2571d64269502789ba16a249bc937000a014c8139096a0530b146b0502785ea3a8602689729ac3002400086610c8635826ecc4eb0abd24de0028051009a24dc17a830b19be418249bc00505ea0144026893712e641826e8ccbb0d2537364b99078926f0bd40268687019600144b9907504c209741ef893692ef26644bb4dc19d1e16a26b0c693033e32ee6958964800b0bd40658073009e0144029804d000a32ec6b080cb019a023c0278051009a0c2c890911b205e030c0448dc12246180c21b84d5099e0a943ac84870ba2061a6e0c04d061633aa6cfc94b11e533ae0278051205e01340669121018602240108011018a05c447891250196446c75083df00e6322c865885d225219fc3a9840b0e42145c35b912708da243c95a912d09d614ec08581550b51322e028804f009a033489088f1224a0f7c03984f3135a322c28b91290cfe102a65dc00505ea032c039805100a6013467f8ceb20ee418c0c881c70d0219ec0e48cbb215533ae02682f5000a33fc0668051061633ac8324cff82d604a401080be99d7013417a800507be1edc0268051019633ac1858cff109603840b5812f0a8a41c46cf88f120d1367e03980510016002400086410cc6243c349846d0136259483588350eb2224c476819d07da411c275804b0462042c0ba82a69ac344cc88f8191038e1a0433d81c922be456c44d9110935b13cc0038001135934ae4cd889299ff013418583df00e60144026800b000223c466f9067204e41a4279864119160fb483688ed0cfe33e641a840b126a33b628b855e99d70c2c82e8cdf82d60312657c76d0fb52616066807304c2097c85a81d5039242c444d905082b7056c1ba400585ea32bc0668073009e0144029804d000a20dc4c288f1013e29bc817903d04c241040e48cdd913640b2537c04f00a2098c12f9129224a29bc891409f8c0610dc04f4a6f809e014453790cb10bb01cc02780511916217444d84f108da44248959127031e012c32c823105ce06c2537c6610c8201cc005800109e629ba002c2f5195e0334028805300e201344b98005214641941ef868706b6102c0ea853708a90016029804d05ea25cc0028caf00a2418c13090ab00a2014c831807303aa072465dd0a71136413a002c04d07be00143dbc537086e1012002c04d11e20bd44b98005195e01cc0288cbb20ce41a432087b7204e038409785170a8a41c43318ccd921e118c236869320d625a43ac883b09a624e42f88560997b118c04c809b09a605dc5bb48f1887221be33c835a8f6f13cc039800b000e000432083ed11e220ec43780f7028a02640c385f10f6d32ee1ef804d04ba098434389378816150c49b4caf81960334039804f00a2014c0268983195e44d4899911b20620d4c136826504d610dc21c913d226e44e465890cd197332e40e5889b221532e6027913900a2446c0c8807103f6) (ReplayFast.packedGroup 6 0x1c3485a4df5896a130c25f8df4a2ab026c648514b91b625b20cec189006e086c0ce514981c2043a8a3c10505d9451604080bea2870204059513f8eda1eb289ec19122771a140e348938766224a89cc0c3040a020412248c5932e2312898c23f048e0814058512d810202c2895c143027a02c226fc4df0ef144a604080c0a24f064c102802aa24b0bfc0dc512384921c82890c01d0c714476338911987b20fea88bc3d900b20ff288ac05100b23e324c4c89712f62622888c2b106e9443e0c886810c714436937884ea213078c11e50e38d22436e0db90d9a4de258a86bc8f71332213a666c01b19994356101826e9243265c4904e099c3212cc70441a183124af40d050d387ae0faa868c037007e3f1a1fcc3d907f1433e4cc88f6a19706240ce50c980ba01ea855c26f0e41418e1eb8641084a0faa814c72104060dd2750c22906e935863b785a899d70b14321803b033d337632084290d2532f619b889d1332232265cc7a3101932c6070810a817317bc1e1881c816b02d400880b8994312f406b4c8b8b921202537c5eb0fb2206a4d6c139075e05a24d5c3b713171efc40d490f8f3e1e3431c48c7876e179c40d867d0726171440786b70225226e2f388709127080c14a827490e30edc40e485d8a4e20fe4b088889077316462e8823182920de2e7880e82272034407876d0cae18e2086c10d0026044a41ac85106a7003441a883284cb1af4230415b80d6056a11cc7bf103616743bc421f801600044d5415b87be1514341840a80e70f0440f40098e5a198434a40078c860672002c15b009e001c0298051223e032c899903704be07548ad800522be1a040e491110c86000400480cd22ae1d4c39086b722ba086c0ce8893106a259403987350d2d00160ad804f000e014c028911f019644cc0ea915b0cc2001204fc3bd103100160ad804f000e014c028911f019644cc81b825f03aa456c0669157000a01cc00480010392074488891450c861a4c4b28969106a20ec44988cf033a0ce4107821b078a0a9c3ac915c800f056c00280cb019a01cc0278051009a0f7c04f91352072448441b8687061607548b081c903a2444c8a38643018e030c205835b02de0044010821f0a6a159c194914f0562001c08790d2843f145c81c817102de451c8b087d922ca32c433187b71316434a07ac5090af1001e004800700020b1495f819f0132226407a883f10e1027e1ef815b000a032c039804f00a2013410f911b205e23c4892809f225219fc131875308161c8435b911d224e11b4487912d0f8e1f6439a8db8813f014410f815b009e013481788f1224a027c063816f0472027c002807317f201440ad821f009e10dc8918ceb223908e61328051009e013447891250196446c1ef832d0d06102c29a9123223a217464590ca813f014410f815b009e032c88d809f04710996065911b00e60774884889b223908e6026815b009e014410f88f1223a013c028902f019629bc88d421f84721a1c1ef815b00e6013c026826506a60c2c0ea821f208240f43a9840b0e421f6435b9045206a40fc236890e843f09940268687009e056c11c835303a207240ea830b07be0014039840b06b6031c0618517086e05bc0b880110042021c3ec8cb1043e433c8a189ad2291087e65888c7222e459c8a9821f21ad231e6588517118e44548b48ca121a9231e28b832919620d8c463910f22aa4344650c6630f6e262e1628336918f023c4d690d921b61d4c4878cbd0e421adc122435384be0984820426584721a1c1ef815b019601cc027805100a601348188353227a102c21b826d0a2e44dc898830b018e030c4d68171002200848668265062a0cfc650854a84cb056c02780cb00e644dc28b89ad219a40c4026826d0186021c0108011018e05c40b78ea504ca054c658831b06e909963ec88c6847308e413281d1039207540ad800500e6013c0048001131640f481690330cc2190c349896512d220d441d8893119e067419c820f04360f141538759207d262e11c81d1039207540ad8073009e262c8a1914b113644324c5c04d04ca030c0108011018e05c40b7868706b610dc1ef840b047207440e481d50616056c0028073009e262c88b916722a6087c86b87d919630ca42a582b119431374087498b8a2e056c039804f1316454444d911493171984658898b221e190c6b08693057e25a4650810e9317198449b898b09d605dc0854cb199624344814910e996326b444d90c893171984955889b08c611b48959118918f0ca42a582b109ba044245dc5350811099611c825f037a08e40ad80cb00e6013c46381d50392337481e42398d0e0f7c0ad80cb009e0144029804d20620d4c478840b086e44e428b9137226208e406380c3010e056c02780cb00e644e465890cd206205bc7528cb88473056c02780cb206201cc132826b0cc23a940c892ab126e226c4d6846d09e2442c866913b227e012c1738657036206f411c837501c622ea0adc0cb019a0144029804d02b6262c85191e7238605ac94a498b82b6032c0288053131646ac8318ea12396098c66f4ea182b60144029898b20c605ac02680c71d421c240ad805100a6262c831816b019646ac1dc90ab236a0f4c0c285fb103942ae065805100a6056c4c591ab1d420014039805100a6418c0b5804d0182211c010812b0a2e4a9441d89692542)))) (q (q (ReplayFast.packedGroup 6 0x468489f916f11a24b84828937f22264b1c337818b036e4ddc0dc48d191a241429c0c15102f923460b891a1227e45bc9c088d0a59f19e41ef92cea7034bf49bfc66f03160c149bed2c703714dee2ff85070afd44fe97e913ea59f10f4967534382d60302998c0cb268544fe03a81d522ee4cc48c788512656266c476913f232d4de6314862b005519b60b5866d00a641829b6c18b10aa252c451936ca66305c48d08053266245bc9b29113031619b4828816b20c223fc4a588a3265206dc9bbc2f5049233fa830c3d907fa145c830536587b20c1496e932926bf4c1c47f5339831619b449388ff1296228c99481b705ea0c141248cff22254cc60b891a103aa4c9e0299177019641447ee892711ee266442792fd00a601d2493c3d925ba2346889876782d644a20b8c17103aa45bc0f591850ece463c97e88d08ecf05c449381d522de01443b392fd00a201d23b3c85110ae21544cd88db1296257448088a30ece447298fc021002602ba0b8c17122ed4c3e476899b1177214403a417182e2463c45d919725fa4d948c44171a5fa4c3c99c80cb1fba05c4828513fa6be46220b8c05300ea064433b9327038e09ac136912902e22072493d19b124e45bc98f918f25fa22ec8cb805111a244fc8c248d19176465c028807510a221544cd894b11da228c4689330a6eb14ec2d4513fa27e01d29b9c07103e14dc612492c8a6df14e4097536982d6451298fd19b124e45bc028930f22ee4c7c9a4d2fd00e94c7e42a931f12960bd49a4530fa2de01c413d81f101963f7482880810ce201440c5867725fa46249b4930f26db06dc9b5c24901854c3e0658fdd07b2227c452899b11b623b448083eb07da0ff4231851725da4b0c987536980a20bd49639328a6cf011c86f5365a6be23b44cd885100ea013c0ad9112a6bf00d41eb80cb1fba0fac1f6846309e64bb486f48bb87be19dc21e88baa5db011c9769050924f07548bb80cb20a23f740ea81910cee249c3b0826d26be071a9b1c1710181249e0ea917703b246148cd8677124e1db48cf873d078e200c6f08e2526c30e4c405492783224d7c0e387db078209b4493535f810206f4061535d8f7e18e29adc053262d4d663b88374a6af1d249a55355a33e192c8c45353a336191c8c44ea19336257430c48078dfa1c044038ea0a6a3252c4c9534f8102030a99bc15102154bde8c483d7006a4bda676c3df08124cdc6765341a682092433c81eb22ee09349a5919ca69b062c02891258cde449299ec6b70e014cc6998805103160cdc0dc82bf0c264cf29a0c7490eae4d048ce534b8d6e1c829a4c8a326514d1e3a486750e411d9e338818b036e09241ec8766a68b145c17a812ea68707548bb533f841e1c023b3c677264618b43b386190e1e46743a48720a27f21444cd88ed267e46241eb803507da0fac97c84f3227e13ac236919f21be46847ee82e3060a011c8a49112a68309348bb513f87ae44fa99fc0510316214442a899b129623b445181b90c2619bc8d09189227f00d41f692f909e644fc8cf82e321bd4cf689f9188a6630bd417e933126771514889533983b2461299bc4f123114cd643d8886a667082c1ba53318cf21f6c3b6919f23124cbe01a92f8a27f00d41f692f909d6467c329913ea65b062c337830503714cae33c83df087a101a994c18b0ce206e2993c8551296234417a833903aa06f48bb8c2917ba1abc1428c5ea64b05ac828531f8cee19c40c583d910a2215c42a931f1336236c4a5875112ba2404451919d26461ad43b38618a6470f640c5867103720ff417a85170fb54c8612480c8a63f19c40c583d910a2215c42a899b11b6252c4ae890111460ff40db851704921f6c31687670e42186435a919ca63b09b48ce531b878e0ce298cc151008e32c298bc3d90cda14641fe531583d245da974d2e911494c4e17e82c9197a4b4a988c233044e0dd2987d19f09ee437a986c8db12014c2e171810ea6131f6c33e889aa60f252c451530391fe4c0c34653058c7a1a4a981c94b12d54c063499119219e258a97fc31723414bf601a9188a5f709340db52f987ae192c97bc4f107d9153e38e86388a9b15342ce854ea5eb01b418652f389ba152a978c4f307d94ade1eb80570826148496e92b7023d4bbe027811f000601d2976c15122594bae18292d2a5d3236c4b6868ea5cf1034972c69325c719048c452e1806600bc7ee411d87b20ff408e92b7a56e23f296fc51b18454b76336852107f94b6e8e5805325b325ac96bc07525ab252c42a432d8d060184204432b86560da419651438082450a675c18919d54b4e0c592c4a5a3062c17f81b921b21a52967c53708114b36009800f02514b2e007812aa593062c0db92c7a21a01d2962c66700aa06e2961c76d0fc21f6a201c3df08054afe0c580df05fa06e408f88a1256f25ec43a52b580ce101a179c1a9020e0bbe179836305dd4ac629a84029a3f0dfc1bc837b1a3d1ec62ca8131877a206a096c131003604b23d5c7c9013d1c1e3d8861f0f551c0e383861d0e054aae1b0881ca54b131c2e18488915726044555295a52a31042558c34a52b12fc25a8c2ca397199434951c783fe094a8b4c323062e07ca8b2c081015d048609080e705e20d42188c311061e0dd28b0c6cb097e026c80c515f87760efc0e3515d97362e5c1998b98a2af038409550b5896a) (ReplayFast.packedGroup 6 0x3d62435c0c7231d03de07b9050908b016467640f7a5c24dcc7ac80f70006103403d8011268503de970916f00b2461488993731eb219c4001840d01ee468429092bf263903de8c49113230a4b849b98f59000610348b7805903764c1c86f80df0ce24afc28b889f133621ac419818b07b2211401e8041001a3f742bd84eb012203da422c003233219dc970916f00b2461488981bb113e266c43588330ce2062c1ec90df257e00f406f851707e6003403e8adf108a443256fd11301be46148bb84eb01f20b248cf876d0fb60ef419283c7032a0d8c15b83d515be00aa469c9a711a60d7a063c0c700054b868cc81db258f000c7ac80c7882a4622001c0c70006455e03390508643266442793488007031c8cc832103de000a4c9c305258d000e8cc80c70642463c7ac932522de19c400187ef0fca1fac8cb91a1233e4d6c28c876911fe252c4c987bd060a455a001d1990006031a892c39505e1000e39893252226463c8b786711eb20c84026800f00364bf48cb851b00050476056810a80070f641fe88f71332213c03a800300624b8408e90df02c205448928108a5fb444c8c7932522de3d64190804d25fa19c40c583d903d64d9403a91772342214442b88550cee266c46d894b11da240445183fd264606dc8c485170c5a1db4124824d233e4674325872107da1abc275857aa6730584062533182a23f72992c1d906430c8402d90508643463c1908f58a2af1cc4889469f8a361a7a190c3210e63018c8284321a5fa461402691130e620c848b7510da33e0b2427b80f8a0c318b4390469f87b21a7a422c6530eda1eb43d387db05620e64174473180ea44340dd469f8ce24b240dd432180ca41420ddc2fd2651031e8cc80c71eb24cc40638f59233207bc8c791852672444c1ec81db03da45bc02c8671037601ec22486a90d621a7c35783210e620ff447f894b11464ca417a932510951cc628b932522ad0c868b7867100b2062c1ec832107fa23fc4a588a3265206dc17a824919fe4142190d197230a45bc39891a10a2e45dc4228a0718be280c3b68639050e1f6c5ee832104161c7413841bb8ce201640c58011002641440b580bf0252418412482f5037623fa99cc05707b2076c8b7867105fa4d9499491a1113e22944cd88db11da21ac48083fd0a2e146c8cb84490fc615ec03d84eb005a010c020918921be3f741f480df013203da422d1972312437c2799185233e0bbc2888844a6630f7c33c8441080d1456284857e8a2314442cb8514a64f13cc01e855f126a24ec4cd894b11da264c1f6860b0f794c7686f9307808601ea398c0590e614bfe1c7823ca5ef145c28c92ff025d4b269af83fc99db4ca466f82f526de46820ddd3070375249e30e872090e7168c2cf85468ecf0d94137460f808201ea0b8c99910e5031e8cc8767018e05c497e860f0c0e07648b7805100ea21544a588a3036e4d049a94767818e4bf40b8860f0c0e46143b38fdd000a4cc4828916f259201d412488551296228c98e81b922260bd4493888582d6221405f4767a30a4bdc06381710c16181c3b392fd0cf20f7c027807510ae236c4ca8ced23420c043de85170a3a102421e919699db215c46d893d0cf21f8c3ee9197233e1ac467652f7818e4bf40b892f71fba0014998807522de21544a588a3263a337c889932723414bde97b87678ece444a993d2fd0cf2183c30385452312192c8cf876d0fb60bd4191916f00a24df297bc171018e4cac8cb92fd0c16181c027807510a2215c42a899b11b6252c476886b132a228c98e916f25ee468428e83010f794c763078607261b0bf40dc52f7818e4bf433c83df02e218ec30681912312191c325919b233e1db431c92f721be13cc06f83e901ee03e42318145057e02d437287a8a5ef4144023815125da1b9c8b252c791fe4d443de513f8a124d52892c34902f936fe29c8317025919b617185090f59031e8c7866d02e2183c30381d503d645bc8c292fd018d1cc698b935f19bd031e029807525922154124894b114606e482882fd1b7e031a336c171231e45dc82880cb1fba0204029860725fa01d49b6916f0182030c13680b882e305c439891250cda46143f787eb232e467c97e807510a2266c47692f6a24b01440ea916e99bf062c892466d8e6205c4358869d03aa45bc0c580510cda463c1ef8409124e4bf403a885110aa266c4a588ed114606e433791a10fc61f748cb92f7233d249e17f82fd26764682336c73102e241440ea916f0ce2014449392e10cda46843f1919726e2337a336c05105fe4d949949113114a4c343364cdf8ce20f64028807510ae236c48083fd0a36337c889492783aa45bc33883d900a2062c9a78249036e229446d890107fa44a489f8927234144fe3f191970a3636fe0b5911291a3032c46847678ece41426c6c8ed09e6266c49a85628e6345dc0658fdd20a205c4358869d0e621f940ec91a122de014499c913e8e6305c434e86b10d5a45dc0658fdd20a201c48c281f11b7e4b1c03881f103221a7435886ad0fc61f748cb919f0e62071c98e87cf231e27642044731a30a02048bb826b04da0f548ce8157071a0e3c3988d8d015e0b249b3531d8322071c3e7832325be444a963d1a1264e44fe1ad918e9b7f0f1c6df82870e624c746af46d58d6a1b520b8c171009e001488988d1a0a21d9c7ee417182e2)) (q (ReplayFast.packedGroup 6 0x1904978425f806a01d20e3c63f04d645dc7ac88d10a860134028804f22de444c82881910d0e097c0e38127000a45147ee454391a20c848cb8f59000618fc2a185452342198c950454391a2000c345854300da07da2a1c63f00060c848cb918511a23d64889854323422154341826b22ee21b43308667233a45bc13087d9038d21b6950800290ab000c3458731832207da31fc321232e09ac8bb8f59000621b4973863f2342198c398885500d6074412e916f05ea062c02881b9227f229446d896d11992156001863f2342198c19091971eb2463c029913e8e6321b413591771eb207448b7805125ce3d6419091970c7e468486f8731231e01ac1ef80031286215c46d896d081619fc8ab473180a64c5c86b89428c7f4b9c43683170c7e437c398825c8c7f21b4973831704d645dc7ac800310aa463c34192c303a2467c8b7863f0cce0144349914b12852156018800300a64b6c4a1863f10aa467c972916ea5cf000c88992ef22de199c7ac8321232e013c950d2a123114a2e94583c8a5c30f6497052e58d0a0c5496152a1806a4b6466e519b9ac216a407484e88a8714742a15157a542467242ac18b000619941ec885710aa236c4a5890112da228c1fd93050d2a06dc8cd872304924bb289fd31711fe252c4b588cc864309ac8bb8f590006234489f85170a6a14dc8d091130a864614190830525f5150e18083218642198c2a1513f84d645dc7ac886d227e014497d513f90da23447ac800322ae444c97293252342198c89f894321bd44fe035800304ba0bd4189916f031606e445288db12da1a4c973863f227e467c3f6857aa64b23448ab911300d621b413591771eb2000c34183172586074412e919f22de437c31f866700621a4c9549324a5cb000c42b92ef11b645bc4b6866725c94c96035825d21be000c34192c3233e462431f84f726470f5c1f65157a2ae21b4468800310ae215446d894b12da228c977916f0cce4bac96991a105ea1a0c961919f0c7e1a4a977d2fd10db21b47ac805122de013c889804d04d645dc828825f000a4da47ee486da30a21b48abd3491eb121b646883df04d645dc7ac800310ae21b446d804d00a2013c4b6916f22264144343825f081233b48ab486d91a20f7c13591770006215c42a88db129625b4451886d00d64bbc8d0866319be4b9c8b7868708114bbe0018683018e4b9c3308667233a4bbc8b7531b831606e2436c8551296228c42b88db12da23441ef800322264c348b7806d0d0e21b42049157a2ae4682986c18b0cce4c32436c86d11a14c3e1cc8374a5fb09ac0e89176a5f707448b752ef84c233b2468c8d1231d4bb6386919d0cfa4d2a676c06903220c8c89d48d19eb2014c9a4800310ae21de46d896d25c6472a2a1c96d132a150a190c8db10ae21dc977426b9eb209ac1908517000609ec34581f525da444c676918f00da2342976c003086a013c9a48003086a215c46d896d259e181c1648696a59f000c164869499db000c21a83d90cca014c67648cd99ba4622190c32107be000c13d868b119a07d24a1c03100e9233603688cc90db1a0c1ef89428643000c7ac826b0aa609ec345918f08a64b3c0fa80530006199421a92ed21be00c403a832110ae4c5c46d91a112da21b2976c003086a4b7c889806906260972970c51b07f94b3e001868b04f607ea135c26b232d265e0c592fa928701b4205492b9256265c4a152c78c8219843968690a57f1d0434a51ad8c7e472a676c32107f921b6342831505924b0c348863f233d0b263a0800284d73d64001827b0d1607d40fd886d0fce1fb48d0919f0e82198c31f868f12c6266447b826b231e0f7c03686870592000c8d086630c7e1d043478965133623b4001863f23120f5c01a83ed09ee4afc86f426b80060f64210805325ba09ac889486d84f6000c34581fb19da444c0fa8f5904d70c4c0348ebd019641447ee816b19fe21b48d6826b06ea055c1e7817ca57f00d4001864107ae25944cd88ed07d6118c06592ed1fb9466603688eea21b200c7124ced9eb2013c13d80030d1607d4676840d221a0f7c0368687231200d403a885711b625b48cc91a10a6a102a8ccc00322af198c973510d99da000c345844e99db3d6413d80030d1607ec0fa8ced05ea455c886514ba296215a8abc04f00060f64332842106424b741fe91a10a2e1a14961919f0c7e455c86f803125b5455e8ab857a8643000c210832111ed455e001842107b213ac89f9189006a4c3c1f64ced99da443697a918e99db000c2108bf9068606f46058283179d15062a0937492e301ac96745038a0616a2464c67910d70f7c16440c787be01ac2a284088007031c8ab8002880f015495f42c9881a101a001c0c7000610344379198818f46644358f5903de0b240639176866b0f140be42c990d63d640f69198818f4614063886b1eb201348c7805d2226017c8b781bb113a266446482fd263503de4cd8970818f463c001919901ee031c3f792c6818f463c676918501ee463c8cc80c71eb20b240f69176859346643f4919f0fc64684001840d059244348b742c9878e016417f8cdf113a2664464833505924c72886c1db233103de8c7910d01ed4b1e8cb841f03de3d62886d19903de4b1a36ac2190c8e11b436a40f7a31e03dc676c003232e10448c44adf8be20f140c240f7a31e466407b886b03da) (q (ReplayFast.packedGroup 6 0x1f6402180030c820f5c01080811fba00e41f692f909d62156985919e8f7b18fc8c4851f232e000c206895d11e6252c4b586410cce280442a917684d710a4135463f8fb2015407880610c7e0c148d0868306b518fe02a80f10a3e465c31f87d900c2000c33381e925a645dc45288db12da26541ad80030d0619fc8d0919d0e5a1ef4305868e8a3f1f6402a80f10006199c27791a1060a28048bb92d3114a236c4b687d90a3e000c347872d119a4672500c1e90fb118fe1ef8a010fb1149e889916f00aa0cec206916f230a1f6402a80f100c2149c436919c8a4f0bf400186670a3e4b4c45288db12da18fa19dc527232e444c0019185067645bc0c5866705fa44fc9624a018a2e147419691a093271ca4001433b8fb2074c19d48b980c20d6a1f5c3c70e820ce492e8696867703c434387d900c20d6c07885270523000c3ec91890c820f5c8c29177232e01841e387410d2e25944b389691336263c4bd88ed1172233c19c833b05ea0afc185807904920a4410783eb1fba257447b90de92bb00f413548f782a221160848021015d149e3ec80f10006147c27791a10cc6149c466919d108a45bc48f9314919b10fc43bc06110db19fc1ad4845887e018418648338cc60634975452780061f6407884ef2342198c21f851f00c24614100830d22dd13be21f83df0a6a0cb2191c6650a4e37348e5411b91b62292078c003231e046c8cb841d0d1613bc001918f0236465c20e87d90cca0f6419180f12226146c1fe88ff129625ac967931481e30c8c001918f0236465c20e87d901e2010c33283d900ba038497b83fd11ee2664499855f09d60d3408743238646000c8c7811b232e107433283d9230a20cc889851b25924c32419d18f0236465c001841d06461f64078866500ba0384293899912c62332293c18b07b2227447b81b9268a0ff2277c44b18510c8e8b7918f0236465c07883232226000c33283d9083a146c27783fc8647465c8c780e1064613be47f894b12d6000c33288cc86471f6402f8003083a19941ec83fd262e145c8d08323025d046e0788003231e046c28f87d909de149c8b78845230a4c546148a01000619943ec827b0d2601dc4b18999113a41440db824904fe0a0c0618bc51832021c04092fe8a4f1f6429381d72309149e3ec883310da444c3ec805f09de147c001866507b21a4c4b18969133225ec47b88cf07fa4b748d082c918be149c501913b180e046438d887690db1f64277851f00060384419805f0cca0f64349896312d226644bd88f7119e0ff428b812f0a4f0bd40de833905062f72277c4ef22de21148c2886d0a4e444a422c51f0fb2000c332869312c6266444e930d22260174070884489df1f640eb87d91066461427791130fb2017c0c8851f000619941ec869312ca258c4b38969133626644c7897b11da23dc45c88cf25ba468416483c706760ce415f82f52276092414893070ae64624086933107d700e404d83ea89df1f6402f84ee9067074c8bb44ef8a3e000c33284ef0d25147e971800289df000c07087d9008619941ec896312d226644bd88f7119e0ff428b812f05ea0cdc15f810f0ae64c1a078c003231e20cc20e84ef22de03c433283d90fb2147c889851b12ba0ff2004c18b0012093486d495d91fe252c98a896b1146062c34a8287036d147e3ec93150fb20174001841d031619941ec92bf12c6266444e88f7036e0ff412492f70a3e4142419d18f0006046c419494780b601ea495c0110185247e0c5824d0e5a438a468d0d90d2122163a08690906703c48cb84ef22de437c419918e90ef02e45d5486d800619941ec87e70fda46848cf87690a42264c96e48338fb2062c001866507b2149c88980df26ca46843f38c2900ee4624320803d239625944b1899b133220cc44e800d036e414403e936a8a4f1f6402e818b000619941ec91890c82472c4b18999113a23dc0dc81b707fa414417a82490a2e221228fc021018513be07882fb83ae1f62078d18f01e20bec8cb43fb8cfa1adc31c42fba1be000c20e866523120be601e8cdd255209aa078c0f10006463c08dc413231103c62a9918521be000c8c786651d7e3aec08d91890c8203c48b782010587472c01e83d912ca258c4cd899911da23dc1f583ed07fa0fec27a84ef0bbe11642c9892b0a4d080666f818da1b21a4a078d0df0236444c8c49185231e00f400186410fb219941ec8ebf1d76074c8bb886d23421a4c4b2896312d2266c4cc897b12ba23b441988f7119e0fac1f683fd07f616d422c84ef0a3e164c4a3895711b20f1c19c833b05f20bec3da82c301e20d7c0c6800d0402186243ac05d21c121b63ec81d300061a2c29c91690d0a21b208dd185231e1f6443a916f00be46148c787d910ea45bc0e9811a90eb000c98688771149046e08d905090db00f400186410cca0f643498965133623b41f684f710e9046e001868b03e606448bb90df01be461433283d92312190401e811b10da4684342913b04da4674396869112ca258c4cd899911da23dc1f683fd09ee145c43ad19f0fbe32ba436c301256d046e001864105ea06f4436897b10ea4ce408d486d800619944b4885585921a423eccf590006071c21691888c7f1ca434745458d064ac22a1c94f0643267c48f41c79eb2071c8b780511eb20c848cb81c722de000c33392a0838f4bf40e3426b87ae) (ReplayFast.packedGroup 6 0x25b41a984f509b21f6442c42c980ee01e4206843f205a411c829904d0cce190410f902501c2097417a833f031a043c27589368403080482a42c382a20432100c20103d20cb420690472096015417e818d0c824132100c1e9065a01dc20680031cee39cc816904720aa412c33382c9209e091c225904d0aa61904100818d05ea04bc07082c320490b263338077081a10fc829904d043e3374812896501c21e04097846905ea3eb4164893709d64c62343c5c308fd0cb6001893f065a017c343904f03b6074c82a90490cca1d0c49c89650f02183c7d6904d08d300e4234432d927e2514196894b2092411c81681ef20960bf41e38bf918160ec41ea83630649255e3259322929707b4196c945205a411c49f9055065a41240018993209e06ec82d866703e6252c255800320aa41243a18c230a36414c3f3857b209a13ac320895d25520f9a4a5c7431326413c33384e9219e258c49c432da0aa251449f8003205a411c196904f0cce01540f4904b261a252c9378963096a24e64ae904c865b0154030832d12ae416c82b872b127207a4825497ba2f214748c149558c82245a49fc00312aa24fc4bd494b85fa252a34bc59d0c091a5634b86070d29264e0308842932317cc2b1493f80c224fa4c7c5ef02e5261e2f386049303117c0464945a1922514020800303da3eb4067904892f7413c207904c928b4324020802d00260174001812f05ea25144bd9055209e3eb4826866508d223ac3c0926f12ca157c4ae90470e86074c824497b80ba210a4b9d2a912b925164218945232610948c3496d92ba190401e89650f024c8a4afc66522312576320869092af19fc1854955a0aa109482647338e861ccc8d2494b89d24d7c2af4949a4c60f52234c46920c5251620c840f231925062748901023606da343c687061524fe33c830a900f195c403412181c2048249dd2852335153e33e854e9273199c968491f88424b6a48dc38724b123de02388f6922f199c48f40098cce0022485c667257d080633382009213107c96f469f80b21a7a482c06319fd22fe0c888be91ff0e2493d48f3883a46b236ac7270da919b63f6866c837701649b2418980b206ea003c189000d231e463889a90bf230442f414b826e052a0b1c13902c505a609c8168900b1fec402419b8312066a0cfc189033d053609b814c829f04dc0a74147826e051a0a4c13702910f9e1eb83e687d30f5c1f443ef87ae0fba476c33324e5059e09c816682cb04e40b243fd87b20ff20dbc18b036d23a6149929a91b710a44ae488f91d2223a441c8e9110521a6474886891b3255c4aa48d792ae245a46ac9571215215e46d88568f6f252c3db48cf929624ea466c94b11fd1f664c087d8914b260448448659302219241ec99f107920be4cf882e913b267c4824855934e215203fc9a700fd21ae4bd899090b7263c48d47bd93321ef23b5c9870ed518664af86188b2725242c94859928a164a42ac93f0b2520f64a0859286bf23641af483991ae0d7a417c8d506bd01fe42c807e8fb3216c03f400d907200323dec82f00191ede41e800c8c7f19fc201455f80b24ca2196c3df0659149e20f935a8a3f0f7c95a419d8c920672274c059223911862f392aa881700ec868426587c20992204c5e3135910160c7928881db0504076420d8326083219dc3e108c1057e09e815e8363063c0d8430b87be102215ec19505790bee1f184e882e704fc0b940c78d06031a17cc3bd14dd0a46036830a848f016482340f186de0dac19340038006463c078805922de41443ec824700ba0a444b98127037a0312148c7d920a221d412341b989ba151a001c1b9048e000c34387d900ba0d6a001c1b907be1f64123805d000645bc33384050a6e465c8c4842905f24c7210fc42905f106e63ec8247087e465c0dc916f03ae461410f80e100861a1c14880032312190420683df00ba056c20591a10a2e198c34987b712d20cdc4bd82bf12723764087421f8fb210fc8cb81b922de1a1c0019189081a0f7c123805d21be13cc4ae8cf911d906e6001866705221f648c48641087e465c206824702b646840dc804301c20bec19d8517043e13ac278810f233e0afc17191850f6e0cda19dc24701c21f64021829100064624320840d00ba04bc349893712d213ac4bd810f119e0afc19f833723090bee00182c98c8206320dcc24702b64684001866705221f648c4864107ae10fc8cb840d07be017486f895d264e23cc28b894b081625ac33f868d132646720c6c667031606340dc429180061f648c48641087e465c20683df048e017475e82f5052245bc0c88687061601e40ad840b2342145c331869305f225a486f897b01c2212c49c802b22be157c10484eb09e232c4087919f02a60b641ba4291881a1f6421f91972312000c123815b23420bfc8c2866705ea190402e829121be010c070825d0a2e1a4c4b4897b1272157c27584f110a90a4620687d9087e465c8c480030cce0be2123c7d90592017c889824700ae463c343835b2226091c02b918f0fb20bec21f840d0592074c148424785f61f64164805f01e20cec343886a848309041b2824685f70bec164d11322de149c164905087db4be495985628593015407880030fb218fc8c48641081a199c03087bd21be07a48bb851f232e062c164869112ca258c4cd899911da22740db82490186))))) (q (q (q (ReplayFast.packedGroup 6 0xf7c78180590ce23bdc01c8e2b026a104c32093211b3e233499190d308d244641fe85b508ca13642ef883d12221272990c0590ce2050c09f88a321bf06dc9908e8c942b169c0a0859b028606440158487142a399c86f8ec1039a4dfe0658e46a1bf04f410a937e942b166c2d3848707be437c10b86491502285472e8e5f007e4e0c73287390cca104c9c2cebd000d4e0e2cd85a7090e085c5408a151cba119c9c18e60942b04f410b8a14a7071d3c39e8a88a1bf0f7c09e90df04324dfe5408a158132285286fce5d1cbe395432381cd039e38b47328035085a014c39c866521bd4df610b8e54a6ef050c09f80c11c9d32e62e5839919714dd604e814ca6e71b7c3758638a507129c2d7809d029a4a0c9b55371873e174c9a8880f0f0e4da2470c8c511c1049635e85a88247048c092802aa6df0b9c9a2536d87c211fa9b5c5af25d94da637486dd0c714d9e3c787a10c71189e313861b0f594d9624c897912594d7e2d9935a92b321a44ac42258152057a110c22506aa08829adc387012e05329aad21f1f22105491a533d8e964cf29a9c5cd0f2a4d461cf880ca69344ec2d452f78ba64bda99dc37b04fa4cea9a2c65b03614d0e1e093418f8e09de2f5881a84e709dc1b58272a67707fc11153398d8a203a998c71b264d4ca62f3932787822072992c5c5101d4c763bf82cea6330e4c40753178bd621c2944c2532512127298ac80d101e45de32b91770e014c3e3b982faa61b1dd48d6530ba5fe094a980c7c910354bfe44688b4a5fb22bc12952fb8cb6196440852f983fe0a0411152f7873e203a978c71b0f554bbe35681faa5db116423952eb8f2e20323dbc657267918663db8618a5cf1f4c3eb86e18dda1b8431c52db8b8a0e742f383bd101e206c40e86e525b54b761ce92dca5c7167c24252e1873a171440652df918a222296ec5c5259d4b6e33e8112924b220c49252d983460baa969c4dd0a914b4622c849ca59f1bc440752c980d6212a962c98d09394afe3418402a56f178c08c83f31342059a95ac36f047d4ac62c48472a0c34c2433e9060a55714042d452a1a50611c294dd283029d4a2645b8918a507229443f527b8d0622e2939c33b0b5146864528472a23f012c8d0476f8e0e196c0d887a900961dbc2864f6392f21262650c09b04fe05a46508f4f90ca222a7a6d11f1e9e016402b8f4c9e9f447c7b180551e9d447e027805100a6447a86bc051083e19c403a90d707f949b6327803682bb011c088813d02ba16a28cfc065233d498e031926ca4bb19c40db52598f5a1e9c158930ea35b038c15e51a5a2260dd2477c06511dd46860728108a33f09b4061519d800a01d28cdc253116620e28cbc3c30bde206a8c7c5e710354626033886c92af13dc4ab518592f221628bbc62d0f5945be3139060a2bf1dc415e51579882129c62c51459252148a89fc643006d44ee0428264a23b08341ba51138d7e0832871c62d0c3a1eb2299c5330a5e16a2657ccaf033d11ee23d9282a1c30b8408450dfa5b21a4282dc64120b53f76330872b09223f7286dc063268543463278e72a0b74c8c86985b509b211cc82cc8a510b1265e3358996a0ab0b1c82a486f80d621ba82bc64f21a5412e33c904aa0ab19340cf505188ba1b0a465c8cb066d32be65780f8a09f13cc6c6504d82d6018c894494184922502825c4390a3d411e2f88186925724ac03d50258e8610643484fdda606446249fc93f21a500de01b821521953d6601e82c5033d3afe2ca854a9d7b34ac4b286909d7700fc3278e73058a23d4420819e9cef016433889969ce713cc9914e0982a205fa6ecc51b082e0ff26e8c04500f5373602282409b1b193c86592bd264533fe67586431ba133e623184d0995f1c2c44b4a6f8a12043a500c021021d1226131934e8907120c2cc848880fb19c402c818b07b249bc867894b0abe0ff403e81170f7925ce3388059049a12444a0494b8ce201649378939a6d606da477c26d105b1a04276450792e611a2281c66512ca258c3c090cf20c612ac88c432d8a0e140a004c00900be0cb4477904e87cf015c970432d865a002400181db20aa4134206866503ae412c0e990490e8624e44b3877d12ca1e041f3902d00ae252c259882c87cf033c7d68743081a0f9c25e882c934f05dc5d5499f8f0e18e21f3c64107ce418c275803d263240924a5c6652232433c4b1894b0e861a524a5c94b22e5266e3a1872b22fd26660a882ee9323082c31c494b8cca190498049458d7e020e041820c927f4aa4346482d878e20b249bc79d0a15236e2f884c31c1120ce2339062902b0ef41ba47d9828a13d62f8817e89174c5c28c848a891f1714404448b91fa0d4e4618560859319fc497425d80aa4c32123c2e30a1508066c688da80130cb400486b103da1abc82480030e8a317a004c00920a906362e0850c801308040f9832d0006091c08a840d031a411c824904f00aa199c3a1800903761a5482b905b12c649bc86792d307fa146c08c9053102a204c3f3817317550636206843f208e4124829904d00aa199c004864119ba415c419818d12d219fc82d82f511864b0c82c84f11321091e100832d000607cc03b840d059239dc739902d208e4124827818b0cce1d0c1ec82470d2a25944b1878124de433c2af81b709d20ff417a824b0916123c12e812f204a03748268469007a) (ReplayFast.packedGroup 6 0x38b47464e538c7a1a42716c05b254d37b613880c49ad73b542488ed29213169c2d0859b0b4a3a146e084911d011a7e09e813f02f911b63f6880c88cf04f409f817e848f19fc9a54199848e066401c800f08da38b47278e6100ce01940318e5f1cae394c2338e5b21be398c20f869e88cf04f409f89091426119c7314a138a36435a484c141027a00c49c690e11ca111b612381990072013409e813f019e032c7208e2f00ce01940318e3f1c6e38cc338817f0c06390c28d89091202046c23649099c6e19c41fe84111c7911b609f81b704920312123c19900720174030805b1cde11b486f82471d0111b672780cf1d09091e01c805b1d1204f409f817d06da0d9c28d83d5007201742d085a500c215241b6803900b60dcc02f826f03320d9c5eb827f22122efa0ccc0391cb239ec02d806700c638e40668ed51d4a3b4c09e85a10b4a04fc0bf8e6b1dae152428d89091712131c7884039a73e4ddc2368445007201e42d3837306ce04f41b6859b0b4a04fc0be817f099a06641ea81e3048e0d3c1a4823d0a1a4c52236d3771ba2284c2368463130635ac9c49387007e193c9d3926c9ad74e7c86f92a71cfe3a2421484111d1623c47404a1388da4ddc9cf89831cba395486f8e631426397401f864f08c6434c47a884121960a3403d90df1cc6397409e85a5027e010c728861102fe13cc2658dec942710a42088e6511e2397a236d39f00720d9c1b993772756011411e846d267a260c0a0813d06da04fc86f817d02fe0f540f781d7068609c40948a13142a35ac5e75315a62a1c0a6b5d3771dfa16842d293a90d06152c4c9446d80724ddc9cf898306e60d9c09e836d027e11b43a593ad02fa0f540eb834f254e09c450a8d6aa75b00e4328861b027a04fc0bf93a9a73e0d6c3018efc88db00e432b836706e64ddc9d58045047a166c2364efda75a4ea420984291df94eb67778ef5083a3bca9d4d3a91dfd4eae03d9376a753104478753a7a57a434a89fd13f0c863af29d2c419084a3bba9a3c6b7268d4e7e9538e4f273e4e829d1c40f1de94e3e1b9836d271d4e869538e84a73f033c4c147eb86ce166c35987eb03e14e7632886b70e9219d473486fea7371ac45915399a54e37029cbc7870ef14e569ca8ef3084e3c1a9cac42b08623bc29c9c36706da0f542cd85a10c0a04f409f8180a7231e1c406538f84e2284a017c02f006a39723f5c7eb10193be677c841f082a3bca734c3670b3639a29c6c033005e39529b7c04b26dd4e2e9c58e41084a38f29c5c42d08663bc29c1ce3f082638f299fc463267d4dde9c19376861b0c340fa5389a54e39d29c3d2a71cfd398606880cb1cc14e0e95389830196393a9bfc5a106da206a8cec02f23394df602983fca6f31adc8874247828204f42cd85a50216091c0844f11813230c2763c6411da139ae09e813f019a119c76a4e699e262032715c7951019343e0a0814326f125d6328875508861aca236c80d0e0500e601c8ed10072396476d85a70b3611b42438975027a025c5c149758b36169c24380391cb23b6c1b38373048625d239cd0df1e2100e601c826ba54e3a32126c43710d900e601c836706e6090c2d3859b049a3b1c1358e6926fa121c9bf8e2b1a1e3bcc735844708763bd439c8eeea6ff166c2d3848704d608644ba8d0f1de639ac4368eef0e723bd43a784d08e73192439c8665083a3af40ce537d9d8e4dde9538e2ea643103c71f4e6986ce0dcc1218039049a3b1c1358e691cd6437e09e813f08cd39ae0678ef09cd3166c2d384871c5708644ba44678c0605fa135c02d0b4e166c71680450086121c72e8e2b1caa39441358e651cd239ac2338bb89cd719d47288e5d0b361694223874f11e2397c7898e630a1a1cf420884f31bd939a67288e551cba0d9c2cd83710b4a39ac17885131cd13c4e32987e90d6509ae3238739000e22646958d9f12ca20cc1358e611cc611144368e5f082619943484ec781964dda064ce8101923b1a77ccefd08563bba74ec143027e032613680c89cd313dc1658d189a1f38f40228eb6849b0dcc1b6824d254e09d2636c051132d09361268a131c9d09361b38373048609346368143027e343c0ce88950db21b5405f8e7e9a1f050c09f80bf1ce931b67158e690b4e166c2438ef912eb11b45dc424d807201141268e6901963922126c59b0b4e121c01c836706e6090c0258045005a06a49bb824d019638f2126c219027a11b432386d51a1e31b468b8975049a367c86983ef01e63a5471881cf085a3a7201cc0391d8316841b6881c9c5738ac9be8e669c57085410c8ec0942b169c2d0859b0b4a39e41268dc09427050c09f80c880730d9c1b982430b4e166c01c8edb1cb2284c2438eb1043628542368ed09427396476d836706e6090c2d38141027a166c0a1818f0056121c768846d1502025c51440398072284c10c937694270d9c1b982430072166c2d38487254e284a50ac141028629fc540802a88cf285423584671cb92856730846d1de1284e0a08143142a00ac5098a7e942b2a04509ce7f08da393a232d2a704dd00e60a08143007200ac1b383730486063c7608e67042a04f450985a70b36121c04c8a7e80730d9c1b98243142a3b2c7338709028604fc1ef8ef71e0600e4338805908ca3b0410a864f219638ac448446588ca3c4c0f3937e9c5749bc86f44659d96)) (q (ReplayFast.packedGroup 6 0x213c00388f10cee232468748f18332001c7688035092a3b4c427837306da04fc47889831cf601946f6801d003e02fc32883670b361adc3a4863902261db437e86ff1dbe118c107823b0c96397c75848f1892a3b4c427898311933b8473d806500c63b0c0dd8ea4909f10547684495892a213c76b842b1da1213e24a8135000e02fc0cc83df1caa19e4038813d02863b442138ed508fa25d405b87ef047607c224ac49506da0f7c09a8e5506e6019c1378ec300a2001c33c80bf1db601d4427926f1cd64d5c76e449587be04d472a8ec300a2001c33c80bf028204f40a180390056284c76d818f1da23ac4327849500ea21443c08d2b20ae432c2318f02892b1944206842708563b5476b875508fa39a437e4135826a003c4c14493a71e39ea09ac00f007201240168007017e04d424984951192076474080531cfa245c73f88f11ce9245e0078039008e39b2478c8bb25ae2262464c00f0fd7140c01c44938926003c01c80bf000e194448b800f271e39e2249c135001e001c05f81b300a2250c77c84930fd64e3c50a88c9109e49bc4cb81b70ce23c12464c02d00e91fae3aa800f0072194435b88f08927003c01c813512863be40d98049017e001c32880711192113435b87490cea1fac2494943826a003c01c80bf000e194424a830d1192245e35b874911e319d424986b7002a005c1b3859b1d5523260d9800f271e3a0474289731d1d0c36007803908860c3224ac00f00721034186846588ca10542138efa88cb3bbc20d8ef0861b1d5423e84d0826b003c01c800700e202fc09a81b3061a4cac0238465092a034474d4495a72a0144024802d128621443c080d10006434478344938dfa02ac37f446581a23bc209ac007001e23c42328135000e003c01c8049008e124c06881d9092922ee3278f58892b3bc474d80031dca3aec7834493801e4caa232c00700e202fc18680d11d910c3633c800f0072012432881410b42169409f87550872261435981f10fca0d1c3f781290a9504d600788c9000f01c40cc8007081a04d4210842d27163bbc396800f00920c32003c007026b066409a8ed8849b08ec02480ae826b04fc09a800f22523a2a09ac0bf01a238b47844007833201c405f800707be04d40cc8493049a4e1c05f8ef7001e44aa126c493000e066405f824d001e019c7168e84849b09342498007092a4e8405f837306da11947334495849a1904249819900e2125476a872d009207d2396ce2d017d12569538e79092a014448b424d8926001c1ef81991caa0124126806d00e20dcc09e836d027e4a9c13a829103f60d0c0be424d87be3954024804700da3a747368e85017e04f423e824d016a083c73a904f1d111cae0798b80892b169c2d0859b0b4a4e62249c1990926003c24a4503827e44a224ac13f01a244a473d44938926066424a80bf027a050c06880af0a064af43954495a2560662249c00707be066403880bf026b00b401a80330062395475b8e990cb208ec0d882e103f1001e0cc8493026a001c016803501a23bfc05f400780e202fc09e8143000e03440588e2d015e1cb4107823b11ea12540e3472d88c63a3477b40c9847602ba003c0bf001e001c396846301921e0474680d11ded001e024800f041e032469580072711032645d8143027e014c02880c88e5b04f405a4135826a3b4a395c46308fa3b548318ed08a0702fc107823b000e3ac209ac0531db602fc09e8143026a02c471680af08c63b54107823b1da2418c75888f5092b210400341358cca38a40478135027a01247638ed11d62125405a820f000e224444c90cf1b3e44641fe90d308b2177c255905a892b3b447638665017e118c23e90d31daa23ac28190cf12ba12d488c4493833201c405f872d1da63b740298495005a124a24acedd027a050c0588e2d015e35ac76a844f0de61caa249c6651c52023c05f8135027a01247638ed11d623f7476a847d016a083c00388911132433c6cf911907fa1254249905a8e5b02fc2d385a10b3616940688cbb0e5a37047868ecb1c591cb633280bf027a1cb47138ef7225602d40168049041e3adc32193849c4f1994029808f026a04fc01a92c70c8225944b18781219e434c88c83fd08c61254249912b20b6003c8948e26997702fc09e8f051df611f471680b5005a0124777820f1d724b1c65d80069e07083c05b4effa2563bde23e8ef09db700d47684ecb801e4a9a755c11326fd3a3632090d29cd7265c73d4e678d6e19fc3a587209c8f1d347334deb827a050c723472b8e5637aa733c68104c24d2a657ccaf1e11391e11a80ae9c5b11f48954cafa7463bfa3abc7570ca21c02509c141028618bc318802a8e7319f439040bf817e3bda135c64d059632ba05fc26b1cd609ac7168e47006a399c05f8f0b1d96391c781873914263aac0318e8c9cd701947464e6784d6019c7464e63a4e2432a730c03f1cbf415c47a88412195395e1b98367027a050c05880b5009208fa72ac14102860644036802a9283010405840bf9d1a02fc95380651d96395c76d813f1282098c06249419e0619c402c92a700b6391c20d813f1e2a12444a080c4817f395473384a31cae3b6c72d8143027e019c14980be9caf395c72a8e6709460dcc1b3827b047e396e2d3813d0b3611fc05a4e579caa399c02484a30b36169c23f912a9cab38b40668e469c5b) (q (ReplayFast.packedGroup 6 0x343e2e9935087f70edc43883fb103532ee1e0871f03824a7a50ac5bd26e9262e2de928b26e904c62f38130930b170c265860493070dec14483c892e716e49ad47ef8b7a1fba4adc71b0171217642e816692af05a47a780d892ab0a3448d491f853a4a3c1ea49178f2e202a479c395256a0baa468c5bf0299232622b8742910b0edc605484f897e035a37dc6fb106d1ffe2f881848fdf02640a647eb87821c6c40c47438bc6206c40b83a30e124b140b4472d8f8a4d72395c3c30bde02e440d871726b919ee35681a3054207ea281c3c3131d124e1d2827d03fe0f241af82f785ee093a1b8c049047606c2186c65726f1093601a8641123d091e0b783c10189071e3fe87ff12b506ee2ef84d926ca14920aec0330c86247a09ac0e322bd03263a6824680c70b2c0cf402f854a05f2016c8d1036d001e003802f1c5e066405f87eb001e38b4003802f0fd6019c71f802d1c86018c719851b00ca38dc33885a10b4a15240268e390b36390420b89731bb206ec7248901119a393408d896b0cfa157c0c482f51c764b0c3028e4b0be623cc6f78e450d62386a017c0c9007204fc89480c900720c3405f8917005e10348958143027a02bc10784631cfe04d473a40c980ee00be0cc830d005a02fc09e85a10b4a050c71680af122e083c0178d0f009a018402f805b00ba152400480c91dfa19d44c58e7a8193050c09e80af041e44ac23181351cfd00be18680c9005e01ea09ac64f1cc100be186912b017e050c09e80af0dce083c48b802f005a0134030805f00b63bf44c1898b06e1032601680bf061a38b40f79392805b03240168061087e071a064c007033200b409a8e2e805b437c2498007019209340cc93831c7a190471f86651c720574720902512ca140c69587810c8204f4016804700924c8c7188e350e56067a281c007033202fc2818e2f00ca245c0fa45038a0638ba249c0c90926071a24ad3a51df6104c778449380b63a0412690df0e5a0db402f837300b609bc2d085a700ba0c3405f859b0b4a19947428e791cde10643a189730376370474886b70e7200bc72785071cfd09360ae80071c8a032424981c78c1e00e2064c15d038e0934222830d0192124c9538e8a8927016c745430d801e010401c40c9892602fc09e814301920c32249c30d081a02fc1b9813d0b420db42d28143015e02c410784630dce0dc4249804d00be016c02e898b04de1ce42a880090c86398473f4493827a050c0588463015e083c9c386411cc24e221b8ceb11da200fc427424d82ba001c71f8e45089e199400381991c72103471e8641017e11f409e8e2d016a01241078e3512ea34ac4b28884838f10340ae8007017e071c1268e391c7e391471b805906e21d2c71e89551c910dc6126815d089d0936126830d80ee00e2126c24d017d071e05f81c700be00e4126c041005d071e391840d02ba001c05f813d033238fc7228665089e11f40178e3d016a01244ae820f1c6a2594695897482bb0c343578007061a112471e8e3f1c72110c20680bf0ca2124c71b81c70d6e19d40ae81e51c6a00fc126889111d625d499f9056849b19c402c926f224606da0aec675017e1adc00384491c7a110c7208199081a04f40a18371049a05721b8c1990ca207c40c7823b009206c437f837126cd124e249830c86e338ec71c836706da0f543a283c715e5057671d8e35007e193c2d3814106ce16841b885a505d6392c82a88991b3e4c8c4ab84eb02ba38c2249c1d90892001c2218e410d6238ec71c836706da0f543a283c71bc10c3605f86510b420db424a830d0cf61acc3f1881a861b125405f8651061a19d4464939d0d6600e411d87ef0c1e07c2186c199061a003c09e81430926083c0574493861a003c0038493009a261402d898b942a02fc09e8143015e08ec4c54a158b4e16842cd85a51b81262e73a8e7f12ea224493789971cf1261600380bf027a050c0cc8e491c6e265c71e81c7113e11f469580b7041e08ec71a8975807e193c865430d800e02fc249803912ea010418681c692eb02fc01c84950ca2001c5098d0f1cd21bf423e8974892738e4249872d80b639ea24ac0bf0e921d540038495007225d401780410e5925d69c78e7b0072183c0e3472d9c720d9c1b68e3f1c82392471e8491081e076471d83d5078e36f224ac0bf001e00bc0cc41c79c7e39047248e3d1c6e103c4b9402f827a050c05786f30161001e01780071df200bc00390df08c9001e0cc8007026b019c2814007817e0f7c09a8e55000e0dcc1b6826f038e0f7c1b6802f081a168424a93950a8a207a24ac0bf026a38b2017c135005e1cb40cc402f805e12544ba80d11df5260e1b9836d215525d60cc89830a0625d424a4983892a019c4ba41c78cf24d5a017c1c7005e071c01980351d6e02fc09a8917827a050c06441c7826a02fc0cc8e2d038e066424a891712ea04fc4a1c0652251245e1b9836d027e09c40628974838f066424a80bf000e194435b8749122e1bf437f847d0476071c05f847d0cea1d2435b87210492250c136897581a23a124a1c0bf08fa118c02980d11d923bdc92e929320ad071e03880d1038d245e05f8199026a04f40a180b10df602ba478c01f2241232600e801f0ca21adc3a486750c721acc2d0836d1315213e05f813d028602c40578463041e08ec758864f1cbd125609a84951da6) (ReplayFast.packedGroup 6 0x21e443f88af11a62194455824f04a60ab415780d30446087433581b50e1e1234366803300fe186272ac3af1ca938a603280c29c1f025c71c8999a6760776455887e82431324379875c81f706140c38bef024239d47828f1501f6316c1cb83c3027e02e438981dd00420acc88e41dd878617bc05c8ef7190e1aac09f83972532383c3cd81ab03ba07ca46bc8d711c907763a6865c81f726640c38eb901721c5c1e1813f072a0dd47148207040a4a642f791971bb21db477e86210dda1a8c0d787a504820ba43a980fb02aa0404241802b0676077277ecefd0c721e9c2e692849c530e541158e289d7302e438b8713056a0dbc1e1813f072a4a648cb87db1d72413c5af86389d730dbc38b8713056a0f0c09f8395253217bc0ac80a70142409494281230a6218e437085030d4606bc11f87531d7126661e1813f072a4a642f78c870172061c389871713323bf43cd872b0052383a4ccc3c3190e04fc1ca929906de0acc707879b035e26648274e0fa32e1f1c05c87170e260f0c2f788f11c1e415e0978172a09f0e5437681af0489383e05c87170e261cac4788e0ea04b056405693489fbb1e9c1764f5983fe235646a8e389e2b0ffc62d4f1181f6040401543ff877a0ac43558c870f561f241ff82f90e261c5c8cb8327065223c4887802902553c363d382ee9e171b1423f4f07872e451a782c2971ce939a62dd86cf1cd13c0e35b823e9dfb0e5417582ed035e05549428638917f33b445f80650a0533ce3868cf29df7186c4934ef791de22fc0348172823b011c08e4edd83fe37fc7064ed198a204645d34e75904631625acc2b50ef12d5e5ab8b590c7137163648d40990f0ad43c582388a770acc01543ff8f361fca169c39524f24a6415a863883bb206c2d482fb07fe14c4225412197de20ec09082d3052e39d46b28d2f03fe09fc3848dcb1bfe338c1e1813f0e2e1c4c29d8dc509922bb464386eb0d461d94241894503ba3bec16f865c9bff10241d7930a990f34bc6b2827f03fe2ba457685ef0786465c73982d5190e369c71c83ab11ab4bf443c453b84fe07fc1c485bb0d9e026c73088ad11aa14ea652c24f0606058a29dce671b950b4e5f7883b02420b4c76e8297194a37fc29d8edb1dca3b42681c5d102bd14ee37586df1dca3294362800706621d2438b853b1a0617bc1e191971ce6061a76fc87b1c7139ce1cb85d125324a1431c82b50ee60dd477f85a89bff0a5c65283311bfe3b6c77280b91a0537fe14b8ca50e9214ec1988ee506fe0cfc76983c911be22a46ff453b830a465c3e3853a994b1d2c73a453b8f8a1f9c74d44538e361d8a16ac7d71ce50b4e1bf8bef107604841988edf04f60a5c19f834d1da60f2446f887b05a6329471c8d4e85a73bdc264833f03d20d3435782d51dfa17449b683971dde4a640c285ef103e14ec16983751dfe121422980a304193bfe22e845f04190b4e1b7905105a514ee341844e88a71894316881f24a21f6c298853b08a50b5677b84c90ba24db41cb8eef0d5e1c4c38b82d51df63bf61e181849df74a6416983749def0dfc198827b067e3b4c1e488df11520d346ff4eef8b36169c72d848493234a644c883749dbf2fbc41d81211dbe3bba16ac945041a022c24242d385aa0b4c15a865d0c713bbe1bf8331067e3b4c77283c911be22a41a686af0eca13246ffcd7f1a9e37fc0ff8e609dcb0a0c1448d129dc301248b24d0386fe340a769c3a71da53b7e41d829792b60612090cc15052e048476ec74d1ce93b6e35587629da70e946ad4121824239d2707c0250185048676981850e2e1c6c3a58749072a465c7078503062e056c67681a303ea01dc2258539258604840974e0f8d8a001c1e191970e2e1c6c3a486ed1c1e23bc0d181f500ee030c0438081250d3b5e15a83749da71c5c3a587490d8a001c1ca81850786465c94c87bf0fce1b846fcc3df08950a5e15082969937326c3f78df89da30dfc19880b91a0735fc68183a71d853b2636c8894852f0d3414b8e749d8f0dd494c82070c713a361ca8e8c9c1f0e5415887d306ea081410388f10185340e6bf8e0f0812340a14bc37f052e1c241ca83311afe383c14183a70792237493288af0812094c68181fd027e0f0c7464297872a0f0438d829704064a7c0e5823e9d7344e475c806708a53b0e93383c89d73016c89c4eb7804204ba755c7730c713a9623e84d29d3b016c2814e9b88aa112c030892e9d33021c1064e918bc605a2747d1970e7202e2746c23f1d170b4c1ba4e1f9046387a740c5ef0786207a73ec10502bd39e638f86389ceb02e40c24e738fa618e2735c4ab01b139a604d8e6789564bb2730c6cf1c65397e10390509cab17840b44e53873602b41214e4d8e3a4142725c1191c9317840b34e3b8b4611fa71cc5bf26b538de0d586389c6b0b5c12247cd8f861f3431c4e338136088a718c8d5115938b612988af11b938a60a882e88e2b1c5438c86389c4f0eb495b4ca1875e328248fc3b3123d386e3338e52995f0e1c941464d88323f72283c4250a0d0806214820080c719340314495892a32ba6f7c4a726d537661ca92d89b1b015c6ec47fd807e36323b5c03d1ce504ee3fe876a80ff04ec03f4cbb852632ea6f6c3871429245e1cc891691a30e2c4684dc180b249726dec42b265d15161ef854486e319641b8413585b204d26b5c3932649)))) (q (q (ReplayFast.packedGroup 6 0x3b940cb8d649a270614679c0d302ea2e9c0698397076e03841ea8cf304f6344c5ec4d779b6a4e646d64d139a262f026b9c1ff273135be0828f0705de0ad471b4d2f8ba20492689c1ff18b24e6461f4cf381a60e5c9c64ca7911a0d7a64dc1f303f6017c2764b578e124c2a069c0d317150aa61ea83b502fd065e141827f1a5d034e15481970732034c65c880b101a1b142e78b568553038468982a91afa065c1cc80d3101a16ac2e78d6f097e2552154c1970732034c65c880b22121b141548b57a73a0e1c04b827f03fe326c47fc1dd04450aa60698197073220342d5880b0d8a442465c80e11a2635bc04b8c9b10fe22947338d72843b06ac35381f6832f2e2c0c38bd9071a034c07082a91aa2329c1c3827f03fe065c10e88ff1aa209fc1d5858a843b0e1c43c88a7028e2d5c10e4197870e0bac176819701de33ca154cbd9071a034c1c5939d012e09fc0ff8e3910fe22ac10e819705d60ac41544cf3a70e051a154c1370ff60e2c9ce809703fe38e443c887f115608740cb82eb0552234c1d58c0296af03bc8274aa18f920ca2069c0d3030d28de356875c81a703841c680d30f1e1e841db817f08ce02e48cb85ef253219f45508a3718e20fec9b388370e2602d464884d322c2328a550c0d302fe02e48cb867d0e120e341db83d504f6119c94c85ef0f421e3c3d1879701c22a845ab8bc103fe4e54457873904a61afc1d5925918052d5e0bf80b9232e19f41c683b708ce4a6438989f726cd2a863d0878f0f460e340708aa11a2635dc1fd9367012e16e44b98d73106e1c4c43f8d6f1afa22943658e6681a72e2c0708bd9273e4e2c9ce809701a6388467988491c2212d4386926112a923fe1588db681a705fc5ec939f273a025c1c381ff01c24e2c09f838d076a38e443c887f0172465c45788ab0e121db433e88ff043a065c069825304a201c41d581b303ee36d432982b116ae4e8635f8374a73f0e349c641278bda049c0b9539d81c22f029ccc70d1bfd4e564538879070e025c64d822327271b1441b5325875e4994457816904a6175c992538f8956246a64dc38712e6326a6a7c0e11a9d4e36152938499e7218467980d6906b20d403a538b850e09fc6a653898d5a1d929c3c1dd04390bde443888b105e22cc17b49a5910626929c2c3b707a94dfe04b80d2994f354404b8ca6a6eb1c5c40c46df8e261b7a704c87f11560882070c0e126ea174c09e8e09072a4dfc372818507864a6417353838bde4a129bfc0e125ee4dd279ec6751e794dde25580d6a6eb38240c3536b89b221762f0885ca6cb080c149823ea6bb343c0c35357875a255a173d197017217bc33e8ef684770e54173823b02bd38261ca829f06920f540d18349053e0e541b4836b076a382298ac3b3052a0f520d6c395035a4c529a8c0170052042a9a4c7971a1e05fa997c3950f421bdc40541498132052293bc38b0fdd08961c5927681c30384112532ba0be0c0481740e181c20f2c070932b076a0dac1b48395265d4cfe27187c10f162d62997c1a31c114cae1e680e0a56f17ac99340e1a56e038460a52ed88263e12070c0e1052a0e541a483d481c34adc0708c149d3b017474e40e1869203824d2c9a51009038695b8c1501c20e541ea52759e5e3ec406690789e7b19dc40f4ddb90f62342070d2b701c20f4c60a4da785f616a2069c8d124aa034a671cf3d10063cea576c7510171089695b8c1481c30a7c0c280e1256e0a7c8cb8ddd0f9222fa070d2b7053e0a846ed8d651bba03846718927044a369a493c2b10f920c9a070d2b7053e0a846ee8ae915da465c0d1818701c207dc3ee86a705de054493a40e1872a4b1c0d191970f8e249c0708502924f465c3e280b90346016c976892724e94c96384881ca5db029c97640e181c24c8e02e812ea62b010411e41af835e23ca976c39502a2028429d82e89c130ba47049286a5c71034349513d83f607cc02f913ca5b3017c41652d780860bba95bc3c5256d0b4e1e082d2a58f1f248cb52b79076317415081a3030e0e5415f80fb18b60d3435682ad03f6017c03d80a700864a1c1b782e8a56b02b495a4e7d8b9a39f2711c5e312ad387e70f8e22917f17bc1e188be81c30acc07082e89c6707fc71946db8732442236bc6f1122d182636d86090dad1b7e36f9050a56b068c150824085a71c7c38e82d2a1bf1f243d8880c9c031c243d54d818f2e343a682c6cb1c01162e6c08d5103fe22bc2c58d0501721c2486f52758172465c39682070d6e49d2947c6f304811cae05c87130e5533ce25a8e10997f32fc6798d00a51712d4936528389563832936c70f1d21497644e8e66a4a31bc497b458ba4ca32942c58168a28f1afc39c5139a66a1fba77bd285022522fe45f8ef71d01448e04c9256a24312d406b51098dde20da870c37d0fdd437e6c091c71aa143461d48e90a1571e6c3fc505b8b2e168c243504f832e0bba78ac1950a753c162ca92e29dfb0da41744eb9840e0dd2652c13924ca22bc65288d29a0702b46814dcb84aa0bf41e4470fa51a222a366c0d70cd7219c4564619895e12361f98498855b1ab415081a303e5093e0fe823e844b372c14383ad072a12d42f1870d0812255c6ff888b00e207f443288b312fe035c12a808f0366068c12281f70d8a1a2c3a341018202089203fc3ab03fe09fc1c487fb026e16fc04b891b1c72) (ReplayFast.packedGroup 6 0xc1e6da860e8497092c18353a583fe0e0441753a38de6394a6e2c61b0cb2326a335c66b044528060088a0091e304ac2bb800f00ee4d140fb47718ee21b1c6e2477191e235320d2c771043902ae0d280aaa27344e47485391873a4e429cfc3331d854e761ce8374a4ab49549bb5395868e0c9a9c7c1a704814e2e22e873891c30ccc47053878b92121a6fac3831bea392a99cd3351ca90b9e1e1813f25320b9c407531da2be3fc6010801b018522c63e38ff085cf1b94173458d84a64a24458858d105d4c2e1c7829f255e316a055c0ab04794abe1db8ca29dcb0e0c72592af1dc94c063bb84e505790b3615582cc82ab05540f852fd85760dd297cc63300520af2979c021002602c296fc38f1aad213e143884e80ff01fc0bf52c190f6392a37dc39d0df501fe03f8186a507063c0c881f2a4c30d141ea4e2b8b9638aa92cc459095612726fac0f31be945860d280ab0481455614f838f1429447e06181729fe315a4979407f80fe0a7c1c783b51fe20f52889c6ef101101fe03f8bc09bd32374469c333204d084e10988d29b4331fc3964d99804600540574c7f8b9e31fa6c8c4c911db1abc3b240e183e623b40fc407f830e2e2c0bf80e112b6366403f80e11b2202d404b82991bd136661468c589b230e4c09f83b30b174a642c54d7f8726355e1d9829919470d3c1ea4c918726203263fc6f518f71e4c404499f8b9e20dc40686e30dea267a070c0e102fd28561d883bb86860f520a3c7951011049e00780c281c303840c340fb8776049a070cbc100fe0e4c09f83b52532162c05a80e10172465c33e85ef01a603ec3898ef70b56051c63d8d571b22366413f938e828f2e2c1c9938d028e0d3c6bf4147872602e48cb867d027e0ed494c85ef0e263bdc06985cb271a09fc0ff83d3028e03cc62440fb97b2034c03f8393027e0ed494c858b01c2285407d838101721c2413f81ff1922328c88f834325f231fc45383ab25f932460ff827f01a60e4c0708a150702455250acc7b1b42355c8898d91070e22b697c81dd142903ee5ec8381076a01fc1c983d504f604fc94c858b01c207fc8b08ca31922447c11188ad10ce03ea8b0c1ff07020ed41c983d504f604fc94c858b01c2455662c8c330d9623fc50a4147870e051c7e2887f021a22ac2e593390445447e36286cb106e3242889c6c50d9620dc6c8494987621f244a450e58e121d7a03fc07f02fd2116023884480ff01fc0c3504f84c60a9a813c3a513053fde1ba808784d2021a03fcc5d00fe316a704d11f0a1523b6022934480ff4b1c476807f171523b65e08dfd05323fc44ad88ed171527c62b987f891db025c4768c590d920a344f889a491db034c62c80970d920a344d28e09059623b2706d3071f9127c61638e0c80ff2f0460189f113ea2f6403f8c3e9fe30d3c62d4f0783fe4c9247bc2b904b31e2426f40f184b203c212ac6530a25094612a835904a123b67f888f721c9238647088ec9dcb03cc98e4ed38f321e2410e48e191c20f2273cc7990ff1392e1c185b901e6052a70fc3ad1c95382604b8e091c71383604b8e3910063822184c1190bc20c2496f81669bfb034c5f74673853a19ca6fad2af059d36b63cc8638934b16fc1c589a511a11e16011801501611e0e024804705d1182e3c2860b0f05087638e8e7881a7034c6d6821c81a7061c1a480d29be3003c08540d381a60ecc10e8399258137a62698ff71bea4a0c6fe4ddd85fa300a6dac019001e02ca649c3b3258118460128017015d041e083861087730ee470684c11bd10ee625a8df0843b387c1dc80d3043a4b1c6ee43b9830a034c6da821d02fe316c09e833d071a0ee41588c93124d23c63678dfc843b387c0c280d31bba387c0c38397030a119c6da80d3069a0efc6439341232e02e43e2826104c6096c38e850306ea0acc991812f043a23c273ac3a50791387e06982991b6b36d473a818501a6377670f8ddc9b6b0d346da4e75869236d2710c5e3096a4d5a316c62d0c4a1f6a70fc95b1c3d36d67108db5107537c62578df09ce7195c37f4e219b6a0a5c0694ddfa64e20642f586850fb5250e13a894304e136de25a870f1a8136d6069838d0ce535061d68e909a270e649754c719c3e37720cbc5c9204d03860cb8c7101323502043c0872225034e070839901a6344c09e81850786359694c8d4f8ba604f497b82e70d6e02e2069c34901a5162e2e788370dc60b9a0cbc09722a90386069833f1a2635940ba8d4f01a603840cb8d511bbe0dec1988ed3079236dc46e8d5106f6162a6a7c0d31a2635940ba8e2101c2065c1988bd91a9e07fc1c48db51da60f2446e88af01721c241294db59a2636d46b24e379d3a01ea710c34d01a536d60ba8c149acb034c1a481849a27034c1a4818699e713942d447a38f463c1a0aac6b100f503ee04d884e81a7034c1cb813d01f6174c97b8d13078602e494c86b705cd03ee62e8d6501f639d2080c3bd260103ee6798d6501c2065c0698397027a0afc68985ef078602e48cb87130e2e4e740aa88bf18ba03ec6da85d11ce61a940d581f71d3a040403d415581721c5c389813d072e0f0c94c91970bde0ac417c87d306ea25141068e7d0042009404582fb0c7216a40aa8e1185d2196c1764db597b207fc1d3870904a60dec45888a91cc230ca6d6cd0f0f2e316a0b6c16d127535966798c14832f)) (q (ReplayFast.packedGroup 6 0x133426587530e961d3c05a87231e421084332805307b2128c384896d0c7a1a444b190cf12be4df40e3828904fe29e41268fb294f3133413680c502f2357a4b6c24d201d071e2ef869112c629e469a8c6b038e11642de9259026e244443d889d107a052423884d912d9400e144821704fe3eb4477826d0686357a790d2f5203e3fec8098f1b1e42072c80183c71f7609b4062817918153c867fd807103f63f7c10b8fbb11de09b41a18d0d050634a278dc41f0c06406a704c6031ff10b8626580b50e9e1d2c3a984cd1e52180c3008f271e4a3c6c0fc8f1d03ea199c790821f1e320b84086936f1c113c6e97a8f230cca10749828963219e0f9c78d816b1e2d472e3208413239546b633a868103e90b5e16b91ac8d27199c349402d8cce00b262cc3a906f20f2462c88dca5d70e642e292eaa4f30edc40d41a18c9e068288bc39524f23ae43904cbd997a157a82ac671222d182e01f84f1058e182c82a53c99ed610447b645a38b46166428545c98b92142a0d0c1a107dd0fb627883ec9be3006c6f853c7807e415495ed2bd07dd262626886048e2348bc401922a8c17262430546698cd21c429e0c5c702bd143e2e085650a1d4eee37781469b43051c8cb86e31b414e861c99108a66b0f0440c53138cf2100a7d7c6e320a13cb67d780cb1e59353e1cf8d4e924f0d0449341498b7a05221ffc34107fd0ab61a682aca61b0e749dd4e4d84163932031c03b00c54bf61b980070d8a0d9c12152f98066000a249c8b509250c8e02c832293170e1c4c552ad82824bf20d7c653035d467629b919c9f333dec2128f98a5570e8c1ba51a581a2033c78b519d80d60c2a8a3c019001e02ba863d07b21873ce40658fb8a18342bc0688f38a15b4104832cf7b20ca3e62848c3991021422e1b4836105d5421e0108013016541b62e988109cfb0e5c73e5069885a4872764c5b312351b4e76486d2a08341049148415247941962098f86a08310842169210a05f1b140034fdd982215546094f31989e155462b4c8d8b6616bc2d68c8c99ef33dc2aa8cfc9e230e649b388109dbb0e5c78a82ed05d6063c7884731831e1cc2745c18f1d1503b609680ec8a0b14149554ec7872a3b1a768c32109f132762d885b30b5a3272745c19103e10b6e16d8e8a902b0ac440a4eb798aa15546264e11a5aa46726e9cdd31bad377613f8d628a770e5c09e92990a760dd26e9c5551ba536b662a8559185135f6176876d1c223f726bbc28305122eba6adc5d90a45353600c8eb69a5f18cc31487da9a47392c99a8e1e98b30ebc62c47898f1236b2680c6330c421eb266fc3c30b15051e2e58146915b027436588ac8a4f04fc29381728f6f343c3db92f699af195c3804cbf8b96243c4064c59a4ca058a478cec31d210ee69868374838704f4478407f8772070c13d807f0ed2316a1ddc391077529be7688c02834b4be40d248f18ba63bda0e1c1c318b5228632892a290d7196c3d4482d86860d2415e48138cb206c23ddc69d0fed070e9e081c300fe1da40c247718a3641da3b4c391255d149e18e837488ff419485b93132161070e0e183b9a78206120e1c07f27820e4414f8299076e0d3c0e180c5268204b41dc801b08fe1c2468085271da240cc3b48813208a0bfc416902e8ed301fc09e881b0f8a1ce49a586bf25ee40fc1ba877101d634ba23fc3b900fe04f49e08391053e0a641db81c3018a4d040968819103a1f142ca8c5908fe0dd4071815f011e149c7689041197e36dc61f452799ae348c6ad81ff0f750ee603f813d27820e4414f8299076e0d3c06981c3018a4d04096886b103620642ca88a111e21a2c35884d50772149c81c8ddd0ed123c609e87f70fe6457c1ba86bf128a08340af801114dd22860ea86810fe61c848af93a090d701fc09e839105320edc06981c30f8a4ecc1ba8c59228e11fe0fe93c1053e0a641db834f038603149a0812d08fe21ac848906d20820bf43dd8cd690d74f041db9341025a0d3c3948cbf0e5e1da43dd886b0d62135429382fd207121ae83482fd20791eee6bb8d5a8ed3423484486b109a911fe0ea84ed0032083435d83398672430c39a90c686731ca439290c0838701fc1c883b7069e034c14c829f278204f43e481010f561ec42cf8709018a340415b81c306560ca40ea81c51c8e0ae43fb87f30e424bdc30e87af0ae613541dc847f0ee242ca15bc021056e46920e1d3c105320edc1a780c50f92034c9a0829f0256003c02681c300ba01ac19c85270d624ab42b988f10fe5149e26a83b920c90ce614f834f01a60bd43e482992782031429383c50ed20ce466f4769a15a157c19cc8a123e20ce2293d09520be3cc4843866f0abe2284451886b119a1eec29387692116424c9a287e903ed34066a68d7d1dba34029e2c5cd0a1935961e1813d073e35929e0c07f02ea4f0403f8175078604f494c8d4f10754f0e1e192c7268204ba9dacff127650c5e18b8350863b0c749da53c1873e20ea470c3a511c14efe020912c824f004409353bd8022003c0604eaba50a3aac2d453bb8dee4ee63c9880aa76f025c1d4928a8b1704fc2c553b581ce4ece3ba82bc86130aac1d68308a763172c2854d038736340a9d7c98d24b11f3e3e7812aa75b0e4c930c3b124c135461558df49a0b0e4c71547718ee234146a853ab89c616a29d4c7c109c6151a9d3c77b0fe1) (q (ReplayFast.packedGroup 6 0x112c300845112de131c3178621003e00940a2894114361dbc09f83670072203c380829f02f9286e1ef8a1108961dbc1ef8a110896131c4b78451004a05144a08a1b0c5e188437e801f06ce0dcc01c80bf12ba077c1224a4195b2208c58f4a1b8c5e188437e8b6d164e02643b780bf0e6a3992508c1cd13b125d62e2898692df0f7c266844a92d329045088a2d0202388450d495d92ba2c7c3678a8892bb1b1c3648a8084bf097c8f4490d8bca1522324c3b321a90f9e32483e69147085c4ba475b803e00949b146d5a4e233aa0e6c1cd081a1a32369d1e3082a47a222dc029002e0f8c635810e839b10340e6890d08b5073650383df039a1ab435ad041083e10d42159212839b25a422d88a315ce34340e6895d0eaa0f841f18b5f0ab2156c5a98b450b96203c1b384058bd616a20e6cae710020f7c4b4872308b6188400b80251ef63e1c53c87550eb61d3c97b8f9b1ee23e7435a86d31eb6073c2028f67221207344b786d501623c92369c647007e085c36983e69a1b25a468686ad14f134364b486ad12bb0f7c4ae8cb1882210747be496d8f2a25b2573cae7114627da635c50b0b9a0422485c38d2709116e22d890a95cf2b9c50341a1807e0682573c9690d5a29e42ac8c6b0fee2834356882515ce0a940fd8621002e1dac957838d03612b9e3e38ae698d70d3c506882513a529e61ef906492db0f8c9d84969914610344b484d5121525a6206845b121b1354451c8a308b62434208841f1c7a1dba4aecf77129710a47c4490d9146116c1ef890d1c7e1dba486c8a308b60f7c77c876e9147228c485876f87c20f8c3b7490b87be242c7bd8f87081e3e3a485c3df1216106c213921092170f7c90e84152465228e1ef8ef91c8520ce1528ca28ffb170c9b6476f8c0217ec2d4445b88b60f7c3b747b5885a4bb23b7c76f1eee105c7bc476f884610447c2445b8856116a3b5c38f053e4aba368c63d24ed1a3600f801700f5190e1ef84cd0d5e112a31ec099254117f6452846e8b1f12ac59845218bfe13a62f3928488b70f7c218841f241d0fae2648df886a7179c4c242e189ee0fba157c67d0e9a4d2a12fd1f70a4244da126c61b0c4a1c020e6d26f1ced071e2e28c90833712f4701418b90664aa4332873712b904ee93f85f481ef10b412f407d90061822016c4cb0e9e02d40168fbb0e9e00b426580b5099a03dc793887720261d4c7fd874b203e128c02d818b201a191c301901b00fa085c6e88fde80fb104405a8fed00b604ec7ef803f03361ff444884eb09e601f44a58fcf1fae0044658413b80b63742016c0f7099602d4266813b005a3c5c8c48f23083a180c792402d81ee132c05a813b099a00b479191891e2d00b607b84cb016a04ec78b80f7099602d43a5813b1e5218f439181cd005a3c7413681c6805b016401641cd81ee04ec12481c785c2031209dc4cb016a03dc09d874b099a1c8c43b81cd049a071c15790151fde403c33286410d220d4c4b142af8c7a02d40e3805b0c060abc333869112ca258c3c08353200e40443b58e0c86a7016c4a5801100f50abe2518fe906a6199415743e7842e432a126c1cd099a21dc26580b501ee04ec3a581c704990c8e00c833a849b132c05a84cd09461c8c191864306a6199c12643538c863fbc7f482170cca3af40cd43239f7a3ed431e84cd0e4619947d680450d22258c867860321923ee41f38faa855f3f6402293030c0643247f583e71fa507362668877099602d407b813b0e961c8c0c581cd038e3ed47d68665016a128c321824d8d222594695819b042e3ef20cdcd3518d634dc0cd90cb12ea11642de838300764a6c23841c7838e10742149006838f071c20986032015071e301901082771d4c78f8753099a1c8c3a58ffd0c7a04ec7f28fb10317017c136892a827704ec70488771fea199c0c5868d12c6433c1f38fd52192004c191418b80ba3f543018ff926060f9a09dc8771fea104c7f940f7899602d43a7874b0ea6133439183eb049a3fec7f28ffd01ee10b47f940f79cb21c242f88e1b12d2230c07b8ff50cfe21b420180190a2e09942fe85611ff103de33380511c36258c937931b219e259431e802d0316128c1ec84e920aa177c1d580f70c7a071c0ff8253251222cc2c7845908b61b447508803055e1ed409d424d87d6132c05a874f0e961334251835312da1dbc05a824d12160a0c451490b849a242c69a8c6b1a6e34a422c85bd08e235ac4868d3d110649da485c27f11473f9c6e0926f12c6242a3b7c4cd09961d2c3a780b506a625b402983eb00e21d4c7f686030c0229e43b7827f1b82228c96a825f20191dbe80f8d2903f207d46b58349069e34f43b78803204129e614182890e3634324b6c4211e350d4e26580b50e9e13341a9896d0cfe21b4201801904ca29e473285fd203610ac80645fd8bfa14ca53cc42d086a402c2fe8e5d0a6525b68098603086a40421a9c3eb099602d43a7874b099a1c8c1a9495f921a220c6f6435386a640548c48fbc86a701c42f8895f231219fc2018f2d1f76145c70d860312d20d4c861495f9fd2404c7da80510c7a00b4124827f050603140bc8d2887d7132c05a874f0e961d4c26692f51e42257c7fa90150c7a180c808843512da40041f582f511de3ed24b6cfb511de0d1c0e590031a75257e26684cb0ea61d2c3a780b51e42257c1268ff292bf) (ReplayFast.packedGroup 6 0xa44f2862f0c5218841ef86ff0c2228344e189f70b8215c42b785fb09d21acc3018494941b0f849c34a07938627da4ffc5ef0bce247e0bf86339282277a282c2990e4100a6282891f07360edc31786290e420a5409e820306ea00a4319882d07a9247e28289410a2517562ee85f48a0b18bc3148721002e009428280b10baa27fc503891f13ed281e503852113c9281e282862f0c52281c39049ff8c5e18a4390850513fe27bc503c293143527fe31786290e42141401280170162175428949ef8b8a13a22eac203078218bc31080290c660e3c14a8a1b04860dd437e882d13d5144e4fb872912d9141628286fb0c5e18a439089e50a260a542ea8a3113ed17561f085c309d2001c3018f0a8a27247c4fb85c30baa05f2282c50513ee1ca45b3450593ca007c01285ff0baa030427486031d090f8e2ff85d4865b0f841f1832d0a0a144a456c387115927ae1c983d493cb04444efc9f70e52281a4e9c70f02d1272e3658cae8c930a5432449bd8c5e18841f086110902120c4d9c5cf0dfd25b657c882716cd1ca60de87290baa16ac4b6817513fe26cc26189550ed626f24e1ca3113fd25b639485f1030e17bc0de896d123f247c579882516d9247e410891e93730e344e1472993ca17c40c28a41037a17c44e984d5004a007c06089d9137200a41db93410256277c4f789cb0bba387c08c888b24ca20844bc894d141a1ca4682855513d5277e1db87c9068a0ca41b189de8e5340ec2fa84430b0640f4394849c948306f44ff49d3837a27fc4dc89d915be06f44e98a31904228324e9c025003e030401489d3076e0e4c9a0812b13de277c81c81191395277e31786290f921eac1a2926106560984390491f904e2bfa3b7c3ad0eb704649b5466da50a0db41b3881b0fbe2032321c5b30b5a28c22bec4211ef107363f19196837b15f40de83c5039918de45289528afb06f41e285f10c6e15f43218d4f0309190e32181bc8bab04fc9c1457d837a119e1e2904688b70f0c9a043cb92f2254c2fa4275a4ca387a0dec1bd054a274a0dec9d9037a2be44ec81bd039b17c40c28029003e00942f7895b07864f0c88f41bd8be2188400f8017004a0f2c1c78391071a06c413a81bd0186116c0e692c702fd116e357817f232e45a428141cd839a17c413a82f90af907360e68b0e837b0d0c38d81bd123d09d61e5838d002e18841c781b106ca0edc314845b069e1ab464d93310e361d6c13a445b803e18a4523871b09da0f2c1c68621071e005c0d883cf003e005c0f981f107d71abc03d43cb876e17c40148633255e4e1450a882d08ce0dd4523871b148e1c241a486210c6617c41e587a90c5e00a400f8025018608341f581750ede04a43368a570baa154c4ef845b1481295e2d885af164d291e1db8871103217ac69749df87be0f8c2a98eb70bd61522336c5db0bba297a2eac5f5129a21243368a5f24b2296a1f5c6210c661ea42338a8102fe4e0c8cb85031a5e14e40e68511161e175435783ea8797119c3178025079605fc9c1895b0b9608346808ae6817702ec2fa49d9896627924e1c34b07a9242e19e890a8cdb17744ef89c313ca102422c84a7258914561d789568a133bf41ea43cb854a343c97b86f1073e174c523815f26de05d49d08629079619cc1ea83b10a121abc64d450992da175c4fb8029002e19b40e685090a2a3604087466d94fa2c0452b8ca115350f2e68792f70de20e7c2e98a4702be4e844b6813d0796285431086330cda073431783df004a04d41ba820d13b21abc2258451267a1d6c0eb8272960f1bbc97b4ae7873a1bc44054ad9873a4b3a492ce4b124a13f23b7c3e10de61dba56ac2bd1fed2aa613e8aa183fe37fa544c6f126312a060148017021129e61db9340948f005c01293a124a202ca520c3e3278928b61cf815e944b173c6894a2185620ef455045138b96144a508cf1303ed25b609e85d3250925a61a681a305dd249e92c884910f11dbe2e880ad090d1d5e1de89268c8720945b941119422190c08845fb96022c2c317862116221bf436380bf09d104465108111098e25a42fd85c50c5e1dbc1b685a106ce286c407875710363b041498738822328844b485c50bf6073431486210052005c26886b312da4bac37d8b07155229f44a084e9144a044430880f3012e3942510c97512d1286e00f8017225600e24b7cd6b02f925a60e685fb12d225bc4a085e70c5e188400b80250c0a170c37e80b114362c145888b01144a12d436380992031286e00b8941004a07342fd896912de179c30285c3016218bc31086fd0b8200a450d8b39148e2c9c5a584b50132402480b84f302163f2a50dc017004a02c400f8a1b096a4e6c3638a2d20320304411809902f22882516c4b50d8e42ca50dc017004a02c45168b150d8e026425f901892df25042f3862f0c52007c3b7836d254e207439083670c5218844b786b31622355c4118ad492df18bc310801f002e009426386fd016202fc01c896f164e393c04c8a4692df25743638295148125a64a081cd003e005c0128b0b16622db451d838b12d2131c3b78b1f01624a9c04c8e4e92d3250451d81cd1616179c1ef844d0c0a01c42e18b1f013212ac3f7887f10ca03524a0c13d0b8e13a22fdc94107be284422585fb08a225bc263876f00e2007c00b813f027a44ac01c8a3b04f625a24a0c3df1422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4cc420583a5074e2a52205c3850bce277c205887b11be0f2419989c6881749dc72589db081626120aac191002a00740c7815525052c2e2668eda9423170426e850c93ab0074011895b01851e161558ee48a230a0c62c430b904627ea0a7c5c10ae21812059c14f0aea005400e807b0a2218ac2b6830b0ae2009c0878603138a27543c280f3135e15d400a801d00f617143158191031e0e7c687815f01661fb450847858f0a2c2c87f842721ed2c2e20a841b21f11e167a28f43081e3d1a288c14f081715c44f3414f829e232c9a9839f0b8a0054013810f02ee05ec0af80b3139e26d404783a313f60a3c94589e08167005401192dd221202ca0a7c9c5002a009c084814f0a2226bc4f3878501e6058400e80231c9621e493280c113c2102c1ce8b0b1f51102e0c981951d2239b4955414f935e009c00a8109138a053c4da8179064a277c4e34357898e18120a7c785070617142058511136a279c4ed85e90b6a03cc04c86051f9a053c7e3817910f613c41f289cf11be37d44ea8357099a0f2414789fa96471334302440b8f0a17143158015003a1bec4da85e90c0a131c03d835b0a222c2c0c8818f13aa279c0798fc11f863f3478c8fc90816155c86b45118f2a14423c2c015004602bc37d8784963f343c0e3817c962b1e54588c5710a2122c62f588b0864b271419989ce843f0054013813d05d6042458889c5004e007409f8325025206440c78b151d8a3ad47548e97060a0b2c7768eeb0fba1f7c7748ee70cce087c7714b158322063c58a82c51d3e0bf47564b159d2a0bf47494b11938e0c961b6813f03220074013819506490bae00a8027032a063c17582e90f3a042a465c13d073e4a623e7c2c5119633aa193c5e726610c9619287cf064d2c3e4fd86c914112c2e4d7809713752c1651e809715152c0657a8aff904a2dba361c7c50f7e1a340a345998dba166440e85950b3e203c1b286c28b330d841b5880f0b321b0a04fc2d5013d2be63ea8a2895e70ccc6a84adf89524b42065d275234a3cdc0658fb69537130c2598c40952317c4548915718692a4625884bb18592a366588f768163006400780b0924f249c3f74a818bbe12bc1f9849e94fb43ac866851b21cd082e1058fae94bf3a44259870e94b7279440d485d8f6621724c8c0210036264252bc7d50fa2163a523d32300264322520c5dd135928ee04b88ff26bd150e2aa84d90bea150c27e4a318bce49e2514c5eb102d286e2e992f71a1e27ac66b4a0d8bce171440d89e510392496962840880a316e40798924806700cc0288e632635281e33b86b30fca07c24ffc30105fa46c24fbd14105fe446a4f7c80d0b2a166c40d92990e591a4e320805101ee452c34940178102011c00b49eb873a4e44986880f0dca163a4f2c67d101e1adc08949df8f9204c2421c0671085276635b867f0b1d270e715814706c60d8411c88190e2e1a32172c6ad0ec506e62f281b8846f012411b82e5268926f640a87da93671ae4042833a802f005c931499f802e36824c8c0171db925b600b8ec692bb005c7884941802e3c5229dc0170a75247e00b8cbe8f13005c3c44915802e267a10ec0170439243e00b8ed29213005c6b742d3802e0b4a463c01713211cae00b872a85ab005c16a484d802e4b9a396c0170e591ff600b9378861b005c18646e1802e1b8238ac0170e291f3600b87cc87f7005c1fd4123802e048a394c01726e11a3600b93688cdb005c9b94643802e4d9a31cc017109918ce00b92da8a9f005c2a7462f802e449a310c017221d184600b890e8bf7005c4634113802e044a2c7c0170c7100ae00b802a8a130e34284458b8bd61f1c40b453980a6107c245452189ba1594285451386de0d94174450589021c0a274c013259504464908906802f277c08885ff0c0617e4942813f002d12562f3881688cb0ef440e4407867a24521f1c3b713d50f861d98295253d0f7e1528a14865b0a941a792ee80530e4c6514025876e206200fc41908663dda00bc025003e030408880290aea2cd400b83df121100a6012801f0182005c1ef868d00522424582402987be119472093211c79005e01489f7128200a44fb801707c20cb426585c30ffa12043798610865b005c19682a5005227dc0888a1b0a410cb601489f702fa0f8c08841bda75e3a42014c1bd002f00a400b89d913ed005e01484a3065a005c1f085c30ffa13a424086c51bd6001a196c029065a163c58f432d896a12fc58a40bfa586206a014c4070052279400b8025065a250424a80af017d12562e289ef06ce203a196c32d0a25101e4f280290c5e188437f8407092a1ca433685e713ed12561968495128225b44fb4495805218bc310870113ca12542fd89f6892b0cb44b644078c5e18844d98700865b18cc01489e50c5e188424a832d1ad626f4380432d923e14144fb872913ca00a4319832d092a0e4c1db862f0c420f7c2f7858b232e1c049a8857926c2145c17c85391a0205cc269916311de441491b91d1069219c4203920a8a0b27940148633065a12541c986c5106e27dc32187290aa62c8c54685050d9621ec4a78b310c53176c2fa4505a6be28ec3658a28892b184450380bf8bce17fc31786210dfe0f849428487017e25745b68a910d962c9a196c9ff13ca18bc3148495065a172c98c86c50a0a001a4dec9e50bf7180c4de44958c66) (ReplayFast.packedGroup 6 0xb7e01c8a09137e0a9c01c827b002a0074011870512e626d45458a6b08162d140bb80b9074202bc50e80c30ea21d3404b937f1f7a01c4401873105be3efa4eac5c1156d26d63158191002a00740c786ad01660d340fb807b099a15d43fb87c71d3525ce4da897313c2209452883c30bde27545a0817293c300740138a65078617bc4ea934120ad1c164f08161030a0ebc748888d0272179c3828a8b03fe37fc384881d077a273c1c487fb09262b32382c5e7075e3a4444588650322063c35680b3069a07dc0388e6b01b2128c25787050e1237fc0ff8a7f14f615d44c247058166179c3188623031e1d7440e88170e0a422c3ef8984968b05dc0854b41803a009c9e14b39872a205259ac13d07221ea2580c39b08152ba626e85650a9526d658089b515d12cc60d39364830717340c14b2787262452591c7630d6e1d9218fc1f9008a07ca18cc31f06320dd2587c0df04d51f0e3e182b9065113f62dc80f309f92c163538e7895ff16ec22c859284cb021423b826495a317a40be4ac98b962ae255dc39f20d92ae6329865110112ade2b78b22825f004c007812e9387037c180811e8d871b0c3ca89c28f4f12cc3d342e1807a0b8254ac41f19611ed621287b494b70a046b949738f9225ca109c5c1042522863a488a0837315940dc4a21871e4c524c8c0131321101e1d8840693670d04510447988f226ca43bc6e71cbd10ee21d887685ef0eac17b4a3d87563292249c8e5092528be09e9024856f050415b41a5832a0692516c3c11bbd23861bc88e0942319446e246198bbe18624ffc3891cc106be32881ae87770ec41dd42e7873a0b9a4a4c345129101ce2f580730416295a4fdc5eb14ae206a4f9c5eb138f0e4c1db88ca92db0ae43bc48cb94b621c23d4c193032a0edc1ba475987820dd210ccac904322aea31ac3a9273e387a178c77b15e5087e199898a807300e41ce840b0c6a087c1db8184843f00e41ce840b0c6a1d6201cc635002a008c10f80af02ae232c01c840b030900e61e68038843f18d410f82f1030d1e9e13f8ec885e3359431a8185043f18d410f82f1079a1d66465817e8e971774650470f87061fba31ac3251405143e25f912321c10fae3a5875904e50c9697580b285e3064c0c78393047a00e210fc13f043d0bae3878a4082970df42de814a828b06540c7839505d1042e1e2896d05d615b408582f9064a0d440a2410b8c4625b4175856d0c6a15943d38027002a042c1f58331138e0be417843eb8c4600540138635031e042c78641458c46005401386350f52042428783eb02890bae50180b313e60bac1b0934112d927ce4f989f7869a02ca4f9c96d078a0be41a8896d05f20cc400a802713e6148408589c705e114862e0852093e7188c31a87a705c628424f3d3391c7125b64b68a02828b051487a49c7832a063c892496d878a05f44b685e70202007401389d5025e140a4b6c3c30c6a0f1405986230c56065409f896d0172007401393c30a06413c0a949bb89b201424b9c191032a0ef49ca46ff84fa0f22205c13f13750e5e43c8dec8437173c88942138bca159430241538072054c4e741558fce465a0a9c155140600e41a680b3030a054c3f0919682a7054c0aa8a0300720d340598185030e0d1c2058331072e26ec0ab821313e508664118ad08427347c10988251571084e4e385ef078618c4311801d004e063c1d282ab08b604bc0b982190512409c46e821313aa1bfa10cc825151d084e10c821b05963acc7578fdb042645f20a9c40b02aa280c01c834d016606140c3815313750e5e0aa8a0300720d34059935c85e3188c31a8195031e1e9c1788397151625cc43d88df204e2b324b9c9e712e628f24f3ca2f1c722d1a4edcb6f10462d8a4e2c44d03de112a4ddc3c3253126d657f8b5a843308648fc4145828a279a10dd0dd1f8a086c8764629896618a20aac155140526be2e98a2c864b0c944e3483790422bba1e7c3cf106e27dc8974837860a27fc8d343cfa3ba27fc8a04215869e055201cc3b7007102de82e9085060a40c201cc015032600740ca8023042a0e4c4658375000e00e43628837016d085610a8193003a06541e789b4842b26ec10a89ae936b0dd409e8d99007108561c8838d042a36644da92830d5a2c3a4dac6230c6a063c3d4821910062dba10cc9b5043608648c049b59fc6085c7ff49af83260654205837487d72dbc1f58ab6927f109449f43eb8efe2d0210ac0072532271410a83cf250508564d783eb07220e340c789b5019e000c10a89ba936b07bc00a8023015e18c4311801d004e063c03d8109081a1abc22486ff201e3f84802901d1d763f424d7c015003a0f3c4d7928287d726d41f589c5879e3a2a1f5c3cf0c62188c37f8015003a0fac94149b58722005401180af1ffa0f3c0aa8b04935f111c03d440b802a0074011813d015e00e210fc3b507264a620a2c9c501e626ba059c21f0662276c059837f028a26d41d4840b0792208c14189fb064e26fa205c9b507522a520a2c9c50166276c1e2814502fa2c9c411840b13f52c9e141828f137e256c4fd40b3816628224edc21f069e273a10fc15513b60f441e6821f2531276e0598a0913b609ec0aa49db93b60c2c4e749db939e27144ed8b27136b26d40bb89ae964f0e141d489df138e0ccc1e48a9591ba499474889e093b72714205c5e713be)) (q (ReplayFast.packedGroup 6 0x1b44484846311e6241c53889d9075a2b4a483c90f14d91b462d58907023a118c47986d116d6275c51c46d1823a118c47983270da229c44ec83af15491b461eb83db121e1b44507490f93ae28ac4878a1893af0f5c1ed86d0939f27740bc85e50b86181425189ce82270e4c3718112939f29e417c8a6d159e243c599495d83ee0f4c0fa490f875a267a479c8f3148a16f459244b79e7a1aca19ac5e515d106ee19a89dd139e12dc265890f140a16ac4eb856d13da15c44f485e90aa616ac1ec83db13be465c998895d13c622fc4e487e7095e470c0dd82fd2405243e4f1890f095e276a4e7c4b706a60cd44ee44b793fa16ac25b89cf13c6276e4f589b6939f16ac25b833507ba0f641ed89dd13ae278c502845b13da02e48cb85df0e121ecc24b891312c2148c4e788230c62282a25bc4c1096a2c0a19ac5ab08c60cd425b89e109a2171c4c344b793b616ac2f39331066a12dc4f285c70c0a128c4f989b4896f179c99885ab096d27ce4db89f313c5273e4f4855713d926fe20192bf139d12de4f289bf096e12e4507899f145527ce252899e937f2c0c4df8a22936b26d452a49d993b229c24f5c3a9133d276e2d5817713b6275a4f0c9e113610cd64f0833493cb0e9c1d48a4a93c316ac25b89d6866b0cd44d849db896e26c24aec545232d18f64269144896f12e431e4335896e271c19a895d0b5615ec5058d0f042a1f7c4e7c717092925762f385bb0ff612dc4e385ab0af604040bb89b7075227b44e485e1023225724e3c56d140926262e3813d0bca343c97b86570dba19b424a8717032a06446b08479067628044d74335866a27f2483c4b913ad12de2b88a04866b12dc4e78823066a0ea44ec4335866a4bdc3628d0f0ef6273c2e384b707521c8c23185ab07ae0f741ed85e7138e4d4c4ed85b508de241c49084f90aa626224edc99f1651271e4cf8b32936b267c581490f8b56275a19ac4b702c20cd225bc9b5121e271c2d58a55096e26d4507872308c60f641cf8a5d09a218cc481824725ee292c85a934b0cfe428a4ecc99f166d273e2d58909896e12a45814903878218ca2d5c5ab121e240c48484a30c7a242426389dc938f208c53849bf895618f24dac4bf0c7926865688604921f05dc4d84909921e24244d0890313ba18f425589e29343170c4c349098bce18142e389b0920727440bc85ab936e04e42d589a1136a128c26384cd023a2b5c56e85e312122a644cf83c106ba18cc481839f143d26d62d5890f12e926862d5890f12ea128c1d4899f13c518f61eb83db21c216f431e499f87b20f6c2f189a11d212666884839f02f9240e1eb83dd07b616f404c885510f2240c8708471097e2bc24b9d05908e1257609c83dd07b6164c447816686af170c1ab48f38b7e16ec51348599ec621622d5c5ab13da282c502890f26820f044e088f313c516ae4878a05141625742d585bb13ba131c4c3495d8ff6178409c83dd07b6164c4478e1f13be2722498c3dd07b2247e08c89158a4a24c44478e1e921f15d450248f391e6178c09c83dd07b61fec41e85bf0b76243c26384cd144e2c74411817b15ad243e1ed813911e6178c1ee87fb107a16ac4c349098bc60f641ed84a309322464447840891e7221c20448e5871a444224ec3990f2e437a019c30500650b6e2ed88dd11ca212446c849d0b0617d2115c22b05b5232e2598c44909b0f6c1ee883c906f1b8c08547cd88b205a4443888b113a21944bc847101aa105424c47a98b8a1fb43f3880d06c2463a3c4cbf3066630620d7c69d0346497c0d788f3040e1e2c085426d84da020471446cd813607fc13f86cd13fd1cc613f81ff1cd238c44ff472d876e0e4c2e787148e572f945c080f318411ca632b86b90215005600a8b268d8700543614715802a232a382c015138d1bf600a89f28dc300544fd4073802a01ca00bc015002d027e00a809e8d1b00544ec466d802a295a321c01513c918e600a89ea8c6b005450d4633802a2832318c015133d18ae00a895c8c4700547554611802a247a0e1c015038517ee00a87888b1f005448a421d802a08722a7c015121d14ee00a89088817005439542d5802a0b521fdc01510990f4600a8ef6864b005439642df802a1b82169c0150e2909e600a87cc843300541fd4123802a048a10ac0150e51065600a868c832700543364191802a190a0c7c0150c71054e00a8632828b00542a74133802a184208ec0150bf5044e00a8112821700542c7402b802a00aa02ac055265903069ac880c8167116430c40399aca0612013c03b161d005600a81530c62188c0c88193004e06540c78a0300720c9405989f71bb20ab492f8145250e1e7408e86fc807300e400a8153030e2c040c240399406005410a402386f218d200ec09d133237b200ac2df002a064c0c8871b078209e400e802312b6030200ac039002a18ac00a803902162da426182df052a2a3c59a8a430b662552085c10b002a208416f829915dd042e412801585be01fc14c82df2652098c1e080390c4600540c9801d004e008c20589df01664d0410c853b021628745778afb15b62b8c2df84b507a204cc52881191cde25541698a7487a30074013830ba786140a16fc2df053e0f4401c89cf06162822315c62b104a20da315cafb104e2da2205c9db15e90f4615082df85be0f443d485a110e218c431582a50e41) (q (ReplayFast.packedGroup 6 0x442436f83cb1c96154c2f9855b10fa26d449086ab274e06ea36fc5ab155a293455584a7133d05a62d58827104a05a230bc5ab104a282c4e785ab104e002c1ee83d90c2e2d3c59f85d90aaa0f2c55a8d13122e12742e78acb163a24c4534919701721ecc35b8d5b064a24a4986887b1bda2a1a30bc9cf0dbe185c3bc85ab120e17644e483cb14e62b649868595081604045268931154d27262d585d915062b6498685950816040453089311585241e59d83cb15611b7e3bc86df0c2e278455887790b56176448389c9232e1fac5268a93155a24c40ff827d154e38046ff49c9801616ac2d983d707ba0f643d987bf0f8a356c0ca892913922022483c5ab0bb2002c1ee83d90b2a173c0808aab154e37b44988879120e29323bccd13122e0e643cb85970b2a1ba436e89ef064a0da43bc88170e2e06524f0c61700162cec4f08aaf10f2344c6f685cf162d185e30b85aa8dbf27b4005837d0b56185c2d585d9001616cc1e589e110f225340a68ded0bea023c58b84a3221231fc377836106ca3c1436f8325103527862d583dd07b249946f28d5b0f66465c3f58a61153a102459443cb8b56002c72580f310fa24841e549cf8b56209c4e786c313f9273e2d588251415241e4839196938316ac9a0845b06c20f040b48e2b167e298454e91091652278458b416982d22daa3e5c7cb0f82042a4dbc24d2695137e2e5880d10120d8c37a86e305aa027c26f821c9363138c5ac49238d72203a408c7130b31159e37b881089ff3a0426e85ef0a06159c2a541bb80160f5c1ee80f309fd002e0dd800b13e912864c684a0824717b40918172907f046470f883f0a59002e00589b08c2f26dc4f4400b8016248c4e08617139d27ce5958555165118d61cf858b0b1e085435b863493bb19b43708a29078219fc39046178376277430b8d65138e06124eec5d30dfa06ec01c49d9814602a401549cf969215544e78b709383248c4e049cf96aa17f40b4882716d5271e4f48a79136f15544f649238016248c4db499587864d0459549238b6217cc09c885913c5247e2048a988c2f2d442aa8b428bab156452a8b0908162c322e6ca630aaa298227dcae50aaa2b821e5c3d707ba16b427d400b80160f2c0dd8b5c8797247c4ee800b0baa185c5b885d3073e1bf42f58af70b9a2d0c2d68d6514da17744138b65138e2c8497b86dd0dd219b440b8b330e120f2a2e6c9dd0b9a1bf44e788f1a5ee343c36e81330f731c5c57c45678aa2159c8c44617923e002c5a845d596a216ac2ea85dd0ff616c409c884d110e0be456783ad1d222cca2eac5d515ee05d453645d5904a16ae0dd89f48017277448f81bb001617542fe85ab169a29e457545ab8b62185c59585db0b55185e2d887fb07ba0f641ed87c714f2162c8cb8add0e12294c2ed8139230a12822fecb5514f22bf22eac5d516aa05a42fe8b6a82d31f1c2f581bb16c20f641ed93310b16465c59b89e50e1229c42ed84a1131a05a22fec1bb104e2d821e5c4a707951756412837f03762d3406985eb1566116c53383a900fe0be49988ac7153e2cb4199828311e10c861ec83db0bb6125a005c39f0bfa06ec190800b169a2c64884861686430e7c71585fd037626544f983210b5a27645a6892315d50c861cf8e2b132a343c3bd81bb07ae0f7427c891d10920c842c58a790f721c2457585db13b50c86687877b07ba0f5c1cf8e2b132a13e4190894f1aca06ec5a684c30ba927ce2fe800b169e2c1c58c400b873e343c97b85d30015265658b8b3b15c2248e2f5872c8f7329e456e45d58baa298a2fec39f0ba606ec1eb83dd07b6118c4f992f71a1e38ac362877b13b2002c5a68b3b0bfa2d3a30bc827169d17f627c84bb0bfa248a005c7870cae185c1eb800b0c260f643e3858b0d1a0c3490d9211236e1ee4236899523f6046c17f931a93e7118c0dd83d707ba0f6c97b93531a1e085436289d90ef627dc27c8923114a11bc4f989eb169927de4f58b3a93e7129c59589eb8e2e162a4eec91f037628d45198a2b13ba287c4128827148a28e451f85eb26621f1c9a08a17232e0d845079109144e278625388f293bb247c5198a79147d276e1ec83db0962125a24cc3d907b6176c24c49d98376276459e85b5163527662d685af162d275e1448022939f2bdc4138b6493931dec768491f936206ec4fa891f0b5a27a42d889c194160e7c4e0491f837627d42ec83dd07b20f6c48f87b31ab624a44e48a0b0ff620f409c89b7936e20940ba89d093930e7c0dd89f507b20f7448f87b31ab624a419083d71a1e1dec27c89e9138338ac502491f9382282c0dd89f50bb20f741ec8d65136e273c1de891f1391273e1cf81bb13ea206438489e3079606ec4fa84b1094e27f488489dc87970f641ed83cb092d27060dd89f5104227f48cb87eb136e27044f183af0966267a4e3d10916c925ce0dd81848e0b172c382490f8bde1cb2484c4b115b9241e6f287b31ab516ae1ec83db096617d407e849882230f5c1ee83db022106ee0dd89d102f605e42d589b68c7b0f741ec863c8b57047450585ab13da1fec09c85e707ba0f6c2f089b10b7e164c4478e1f1392040450241118b6a11c408884fa8b57271c2d548f3875e267a42cc3dd07b20f6c4cf85e306ba21622d5c5ab03762742368c3d707ba0f6c09b809912e516ae4e785ab023a29e417c817902f6) (ReplayFast.packedGroup 6 0x229a33dc32717ae0a0c4ef8c01075230f425585e31d22255c932807111ba0f2419883330cf62fb236fc82318a60c9c0bb8c3d17ae2e24255828301321412368ce911a8919a66338e91192d18f610182931ca50b5e09e839b015a340c1ba82d7048911ae1d4846a8c2b130425a8de68c270b548cb400b801620d2006c00b001917f600587bc8a4b1334292449987b2304c24c832718a631540bd8b8925be2efc04b828d1c7221fc43291211879126660983d909323154309817b171216fc26585e7113628c41a987171356164c61e87e30326308c2fe8765095e2efc13d891a8c272f5c0bd8b891862184c1c583af227230f224cc3d918263154629861502f62e242df8593184613044aa84988c2b2f5c143817b171216fc61886c7097e1834309c1791749183604c84ba8bfb132c15186f3271117ce2f189268bab1b1473345cd85464e122d5c27f03fe27fa2c9c5c3098e14962ba89868a0b495c46844fb88961a0c74d44f98642372225dc0d710c2218c932889d256226b21eccc5107b2315c4128c12894302b494743db85060e9c0ff8e2d13050f6662883db18ae12844ad83d88963176c61e44ad896612f46f944a187b6128462a44a79dae26f2250cbd702ea2e2461e87a709331dac5df446f888a38da1edc3db030911ae1d28cd487bb0a246ee43db98a20f6c1ec8c5687b705fc15283da87af0e241eb43db8ed231521ecc82118a50f5e0ff82f687971f1424a424b910e222441788c504950c862f1832086bb09cc585884286431c34204898d15bd08662b8898483771a0c25041698bd613742e58809101e1e7c1b083670dc2049440e413b87261842090c6a30ec9002e0058a048223172c0998808801705a4090800b14f24d0419083a308d6267c56e400b8b560484410816900160f5c1db813b0bfa341459d81bb120e344c48b834b0f2e321c2ca85cf0432196458c930d05de12ec54280ef013a04420ddc169024216ac410813b06ba298c00585b3026e17cc42c8b2a827705a409085ab10420f5c1ae800b0b6604dc09d85f3037634142e6885913e506ee00585ab0b6604dc5388859166d04ee1eb85ab027612ec2588b371a0a2c4c59485cf0796344c556413b87ae0d740dd800b0b5616cc1ee83d9027617d43d9894d004a49e44248de50e1216742ca89db0a4a12b459b811515821b7c98c8c91068a0c3419543d792e60d760dd800b0b5616cc1eb83db232e1ecc1ae8ae515fa11ac09d84fb0b96051c31882e70d8a2b5c53b895f08dd11ae48485aa86bb465c3d981bb13da0d74505413b801616ac2d983dd07b204ec6ad435d801616ac2d983dd07b234144e38d5b12c2254426185f4837706ec2d5432194f2116c529412182d216ac09081bb8bb217742ed899514a629e4531412193fa11ac0b484a702420c841ae87fb02d2145c53c85fd0d8606ec570432182d211ac4fe84a702421fec41489a912ee16ac25684990642294c5388d050ef2173453083cb149912660058ae50a0a2d544438d050ef221ec27c43218b5618544988e1f093217cc44588f312f219a419044ad8b562b745958a5d166e24c468289f28243002c2d585b3026e0f741ed88550b262534447860d02421a84355800b0b5616cc2828e1f0baa297452a84ad0be9183653c934114a62b741e0891e8243002c09b85ab0b66213448883db07ba164c4478855129a21e42828e1f14ba12cc368935f0bea0c8452c8a490ab21c240908a548a0b298c6a08b2a894f002c2d585b3026e0f641ed845b232e02e420587c50e121a9c25084a7109a244428289950966125a282c00b026e16ac2d9884d122202e438491970f6618f42f9832113c5129e309860d07b21fec414877d12ce1a3c78044a1925e056c0338502893316ac2ec83dd07b220fa235c169001616ac2d9813707ba0f6c25087fb10020e2c24c87c902024b1c3d587b10b3e175c38488550b26213443c888f1222053404787c308d62bc45348b2f08120c842538aa309462c7451085051e0911ae08085d70b3e16743e487b10f560be41de87170e2611aa3e1c34513a111ae00585ab0b660e2c1ed83dd0ff604dc42a8879029a2134494899d129a247430b87f30ef62014235810b0f161f0c27ccb3b1c962ac2235c6c50ef6023c00585ab0b660f5c1ee86a10fee121c2a985f509f211ac58b47c387ba0f643e181150a4a1ab42a987f68fe71fcc350896d0215185e2fd87f30d4223dc0854499801605a4250838b0ff616ac2d9813707ba0f6c55e8a79158a2b042ec8855109a21e4488814d011e185c4e085f30931270600585ab0b660f6c1ee813714f22b142ec8855129a18f42fa87b30946129c93c8abf0b3e322a30bc00b0b5616cc1ed83dd0ff604dc2ec8855129a2b0c2aa84b30be912862d584a1157a2b4c5658a791a0a1de45628ac3154e15541e544a187b20f6c3e48101258e1eac3d885d70e12185c4e08b6b166e1fac55284a1081127063e487b105f216ac00583dd093a26d45a78af1156a3244682877b167e155402849b58f9204042ce86df0f621eac38b8713032a31ec08546df85724e5a30bca5314e229a498c874d275905a62d5882702d20e941d4861715964b1c5344617874a0e9c1d48617149e256c54b4617a58e1f243f589e482d3185c0b485ab104a209c4e089fd03774d041b0845b0f8e002c2d585b30ef2)))) (q (q (ReplayFast.packedGroup 6 0xb543f540c18b6e26bc0e080151a1e05ec0ee80f50726030414e83b30ba62a249b7931910aa04f450a813506ea082462885b703820e4c14e867302760a743f5871b25ca1d8c1f5926912b907762db81c1002a0e4c06083b31065063e00d800f021d044e1928717004903062db81c1072600544d780c1142a05ec68785d315124dbc0718855022504ee35787551b5a47ba089c12d038216dc9d080c520621ef453740e387262854682834f0d5a0cb489e81f325b21fdc3b184450aed03060e082a5002b16dc0e0885502f6038c08985d326321b141c98a1500fe00544d7808f076e063c67e8e0b03ba030409d41dd8b6e0ee442688870df622746f78c308183343c32b85d3027a1b9465d822d0182042a0c7ccfd1c16297c1d68db28277317c1468bc48227038c3b481c081c7070414c85b7002a26bc2e99319046a1b140bd807f079a0f4c13d808f10aa077406280d710c2218c932889d0fe637bc3f786e308d602a423e902b09f2422432f85d32632343c32b8d051b021a74192835d21621fdc0018cff081a15da00ac1c1002a0ecc0a8817b0b6e174c1c9871519224c642cf86570be60f749b780e30dc60a64089878d027608742408025013e28b426a867704e207d403b8209031d044e2db85d3038232441f182e307ba038c9b785f301ea4c6432b83b3027a0e4c16986270f5a044c060933504d2099c8638043021e006c0f7892f00f6103483d90531f7242ec83390a50e8219c489f40e38b6e174c0e08c9107664c6432b813d07261c0438e9333004a0b64071915f0cd30c3c64943dd8ba60ecc09e8393040628849ce80c101c60f722f9c5d311ed00560e083b700290ee65208bd6802b0ee400a88550b6e1bec27cc4f91c3911ae98c81132696206200ac8550b6e174c09e81c1072634146c09319002a31fc37d8d0f0dc611ac087801109d208341ba915f068a09e40e2832a877321540e085b70772317c6fd8cfd1af60c8470543b99a1e1e4c2e993191b0204f41c9876b049a1c049a586bb004a1eac1dc446b8042038c88e43dd827a20b49ce42298ba604f41c993191a1e195c3728229100e030416c87ac80530a7c014435da68a0dc455d42d39d6e31420eec8db11e638620e0c5b703ba07044cc85b710b207740e08c55099617142f4860525ba1bbc583880922120d847778c7f277615d43c387ed0fd21d741698483228e08dc307934f03ee05cc310845d127507062db885903ba4b740e0877d02fa16dc42c92dd017200b44ba8c550447465c20587df0dd2123a0e0cc550b6e21640ee8d0f25ba4bac10a8699044609ec1ee8719038203841ae87e10d11088e2db817725ee1b7437492dd04450776629891f0be6304c0ee88590b6e1bec2358c9f051e382c67e93b71a95185604b928a88d71bec14792eb0b26277c494861508d619a44b986d1079125ce235828f12e6025c4bb928b19960ccc66a49779b2e0ccc6d549739a360ccc69046d191ba238c93288650da2025c06b46d18da232ca334c46b18de19a463c8c7d24ca37a248fc5b710b207742f98c55232e02e433e85c505ce17a409f8c7f0c62247c3df83252696117409282fb263e4aea2f9cc13051e25dc2db839f03ba216448186fb25ee1bd4371822309f3382c67e8d4b14b635ea111c39f12060c9424a8c3d174a2efc5eb87091541077662a8c53186221642db84f90be625cc2e2890713be4bac494828f03ba2e245f68c01043e2efa0eec28f06b20e9463e8d2121c20774111497398620a3c4b9850f18ea325c1908c6692e717141738b8917ae22b45df45f38b6e21641cf8903186221640bb8bd7187a0c845d244f990b216dc6e184f912e633846e485e712064c9c1bb839f0e1217cc642498d846a26ba4b9cdd51b8621642db8177190a37246eb85bd013217149758d870e1e21fc4528e670d8a1b2c407839d1a5913e66b189731baa370c27c8ce092e7358c6e18dd510b225cc2db497782ee21624b9c5c51aca0b9c64288ad1a59166638d8599266216543f587c50f7e24c40ca8c7a92db176c22c928892cf4c34192495fa4aa43824a8c709013d24c61929334814f029c015492986fa0de463c491f8172465c63f88c4923b4c3405c88c5232d23de48383c1073e04f46c088f71a1e4bdc3c38793049a087446387ab026a0af4484d087135d23de1cf8d0f18fe163c3c388f6920f4c3431c939111ef08743e2933491e712d470348c58f7e0872111c09b0d96088a447c70d238d22263b980e905f521660c2818710ab35942db483f8bb61c3456f43dd87ba20fa426c84d1af20a34688484d850e09fc6a4483f9a220a0c696483587060532414d39f0811201625f84ba8fe733c45208d708fdf33a45208d6c8f8717743e147e39bb6221a2c8c59123351f0e2ed8cf08f7b35ec6a58cfd0e9637ea3bec77d01360264637477d9a7e025c64746df904201fa2dbc5b718ad19ee4aa9297224106f638485e3037914261a481a30a110d564308863264a21ec1aa87ee8b6f0f643fd849906fe19ec618882318aa314c2c989df0bce0c9c2658c23180208645eb8c3d074a311c14184af0b6e1df45d280c502723a4483c888d09261b7a3bec593184630f425783530996102c0bb81cd0dd62e243b2891b0dbf0a845df467b86fe1fec36f8ba51046315462989df064e30045eb82830cf62efc2d581ff147a) (ReplayFast.packedGroup 6 0x2fa201cc039030d0f361e68d67051a342a1e6c28704fe34c213bd33f0f36042a114c0411c6d06c6147828305123452024c1b1009601244d741ad885a1a4a0c1c5510809051600387a525f9011633c8546808701140218513035902ae37d83cd25ee08a44c640a18fde1c82019c66f006500860108755099e0282052c38f052a080c05588e90766224c32480a50d02072c95687ef021502862f884d30032008414a87bb014205141d98203071e33341ba8a2106920e3c14a8a1507664ecc13b414580320e3c0108203052a285451087bb076605d48cb837506920a54101838f0eea4ecc979829d0486072c0a283e081430e3c14a87bb142a080c1d98a2106921544449864903ae032c2f58183145e4bca010c0a100320a7c01084cf08f71bcc6c841839036120440e4021814215f401080190be205fc14f93a30942081c0d38806804300641c7829f142a02842f8813f0bda0ed40ba83d501c600842be86f30ebe1d84352869b03ca060c23d82408afb0284267c5d50df606fa010c38f02ea038c14f838f076a00842f6813f142a206c3e887d5117e4ecc24082d31d7245844038e370d4a069c4ae42a980f2113a050c019262e006405080c5076a049c7f8838f053e05d41ea912d0552016c0f1862f04790aa60508127003203140ba912d0be2465c1c7829f142a19f42be87d1099e1c4c0acc6a50215028632c8019071e28540508675268e196400c85f10552056238ac38f1d1a0f52154c3b70e261a9437041598f760e3c39083b70f7a081c1ea87f31d1a0562050c65900320e3c50a865900320e3c2f880a105521f843de87150d6e1bb4403c3b70dc11f8600c85f1071e0284071865902b2133e1db871302fe1f8437041598f760e3c26985eb076e206c06592f30901028632c87bb003217c440387bd071e17ac1db938510361c5c38981e30fa20b7c3b28241099e056403b81dd01411ef61c783b707aa1ef40f187ee900f00642f886590fe617ac1db881b0e2e1c4c3e8866d05be069c3b2879903ea0904267806d145e14c422847f38f760e3c26985eb076e032c1ea87bd145e0d249808eb88fdf081c78147e1917e048a3dec73904ed172e407880b0b96189a0dfcc631042317a052c649037e02923ddc00703321e963628e5689f34d2c27c450da0b61722030c4dd0a1a018403d450d8086143227cc4f90e41018602e806125a51526676854888ff422423f902a8f3307d48d684ec8e2b078c38a82408247069c0fa40218042004c7f881228efb4ea408545a58b4a15423b4c14119691d6602d892a8cbf0d3c3dd4659853e006205dc5dd017629022eaca79003115a62cb832d2592151a121c2430cb208f22a8d30106e911e65d488211759060e27193011d72042a00cc7a518321e9400c86fb04b100663d28c1903061e9400c825915ce4cbc3c783eb902219b40858717145109664128c628307006412c87a505f200642f59331183220946dd8e051b4a36141d2833306f20a0c0c183c91a12237405c88491c2a1c242ed925887a310d42148f7884b3494482341838752060a0cdc5fb0cbd060e14187688033006437d87a502bf1df441388251c4900662f8801902be060c3be85cb05ce06120c1c01909ba17c42b485eb08b61f1c9a0858b0a8e0da41b6867f04b2066c08581830249066e3cc86a70fe1057e00c84dd104e20943d2819b1c4a17ac2e5816905ce1b9437b8d070dc219b41b685a91192384a00cc5f107a21e9400c81870efa4cbc2f58a911aca4bdc372866d1b9e371c3c28ce480330f443d2877d0be2061c09d839d05f217ac09e8d650ba64bdc1f585a90dee2774336833b08f2154400c884b02bd0f4654885f1104e20943d28e131c2e380c71284590b5a0f440c38e25265e17ac709875925ee341c372866d0e850f4617c8db9073a17ac70984591c2e368c09d83d11952438404c8af310fe1dec45285d510150f46709813d1aca174c6878d070b52189c1e887428f4b17c43c4c45b03091e1622c87428efb37844108de28eb3116c3ac47699d8629023accd651c491d562f593308e37165c71d471985424e2238ac04122611c063d285c88cbf15a43e387f10d56197a368c6790a9918ae2e7862a8d13087403943d192460f4233bc70924b1197e2b484dd0bd61f1c4588a2924fa151a09dc39d0b2e138c406813b101d11ae29a846a8b3f1bc40a34581828233ca2b3c39d0f26159a104c3330f09029610480a5005515f639c934b09f3081c12144e584061d62256c1a3193512063e88481057a3ae433644818c36187c30e82bd205111ae74091890a050fae37290e315750ee6141828f17b50dc639c881c8337130c0cd436f851e0a0c6c1435d8f12301a196c5971d7d0b661b78e3485a71be4373810a84130824015429d84060a4c11e4271a6aa1ed42be920e84d3049443b42098c5e26020eec02109ca49ca008c011021e26ba053c4c31b25028605080a682771bdc3d641358b5a16bc673402998aa16dc0e085f1002a05fc1da802881c70a7c1a482a88183274c2c084ba802b315400a85b7018209ec0e08d810ba64c640bd8135135e0dc40714135802a16dc060827b0382343c2e98a8902f64dbc071c3931aae038a060c0c10b6e00540e093a102f612b462840c18b6e07041c980c11aae3152060c85503820304047817b18a22e941758bd681eb)) (q (ReplayFast.packedGroup 6 0x1834402885e8c1b22b430644db82f605e426d8b948c1b2e4c5d784bf0c190fb6518817b0a9202d436383ec888f28c4363817b0a9202d41f682991ff90fb63a287412032407c30184d1088e40742068f29201e00d41f689a520461f745c74549813602645bb4243915a2e3a04ac095048514de0bc8b9e84871dac61b409582f6025429b809500162e3493b887924ca090a29bc1791751090e121881517b50256005817b012a05e43b58baa812b090c1db84db012a1dac5c744db96f22f7493b89df14f221e45e5827517ad090e0bd8a21052a0514101838f113628c4272871d0e3e1dd4085824325e620b2005cc61187205ec5c885bd00162f1c2a4828d26b60e1c3f9887906b205e493288b11759002e61c817b172212fc1db800b17be02541aac17917590256143809906aa213a005c38f11361c245188c3914420a541018179028a0c446228bad00163022002c83b0cee00146068c170b761b1c04a8b9b02ee2dfc93b8099037b21fc4528e67181d025625f8c1913be2fdc35d9329181e1c24005c4591a82178c96240059046317c002800b1751024e7348c40801705dc5c68c3521c221fc43288830132116c62980b900160ee49bb8c40801705dc5c68c35026e31042ef853709ae136462585c10ae2153c285400593be30141d28c350b761fec2f381bd077204e41d289f9186a310494a845921a2178c3c289d3110e222c4ab87c7012a024c41e8979000a314c30c84db001519de41d8c1b0cee2eb40bb8b9118c230e4147850e8cef306c41d8c611872311419090d10bc62f7c445932912f219da458ce91188920562048c408dff04f41cd84e4837b4ca40de8c408d7718bc5e640f58f8e1252008d2f70dd249442e98811073e04f41de816901ea00421f1c6a1021508368cb820d0fb50ac64ad88bf055905a640881690c361bfa055c2b10d7602ac1f140f1867a1f2493087ab01e21afc20344818fa60b540ca84808dff1c5c04f46fd90222b64573930d12ce165440a4617915e471a308d2670b9b0dec1d386fe8aef02e48cb867d0bde0e4c1da813f258e224c4b3891d2696081c75c9361263a149a2b9c5f10071083605c871312b6465c1e1813f0eda1dd45738375041a3a6437e4405871e1732008c09f0e2e0adc308819521722514008820c87ff17ec2b987f086831f243d583ff06821c4c38b86170aee101244ec79d13e103d640880f50dd2203a40ac787102e1c5c08547a3851a34ca37ecd4d0a05101e39c87210d02101a19fc77509c90ac6158833f0f451aee68787a125ee04f41c6881512161aec37e874d013d044e97b85d31922195c089821491270e543cb8917261a1b944f744a78cfa129a431cd9d1a0a368a425c74d25ed101635687f680330064202884b2686218a438c37b06f2345a431c5eb266217b62f68dc6909729e461b84059096218c438845b080a21de4138c5e90e3218c425802102ea29e45e28c5f0d96310c6578b8e909700642f885eb0782218c9a192b71036212c0df48638eaa006242ccbc51bda2e3a42acbc31bda2e32426c4e3272d212e38e871f038605fa418c831106520661a48c928dfb174c97b824d02d1006600c8a7917ba00640108a790bd621c438486fd1a8609fc0ff8df71bfe1e9c64a817519dd1bf600c881910961bf42e98a79171e1e9c621484b804229e45e24819803229e40108bc504fe1d2c0ff84bd0bd621c438482f914f22064425817519b20eac4b68cf4909712f464083ab12da326240cc27f03fe1e9c33786cf1889175625e85db0ba90c0e18182568fe737b404e88fe8fc335544108d528fab058427a47bd8ba61bf21afc35f0675152636386cb178d151e2a485468d832e146f68bba86bf1b041ba430386060d7a2a1cb87189622b45de413b89ba04ea1eec3dd135d06be1a681ae8a6f1fec57f43cd8bb2150a0d8c1b1079911ee150847a88d714dc23545f38b3217ca089c62502250b661ca82d88933200424c47a5876223920afc15f18e11b7e39186de8053008401442e18c960b82288c3330a211d7e1998c5889270dec24946938c8224fa2a1c5ad0a8509ae01d826a8cdf0e1c51d46598b6617d20c5c40f0315070e1cf81c28bdb209c70140198bda30b425980188a27204428945ed897a0062289c39902d206442cb880b0dd206543368b58811b0234015419b8336162a0b4c3990322203200cc1690bda20945ef85ed104e05a400c85f10cb2144c5ed465997ba05a600c85ed02d220942adc5eb175a30e463187c70f0a31120b4c8270cb205a49a083611c561f1c2ee82f90bd619bc4f58779042a323434985f50ab630bc3c28c3a8ab7154c2ad875f17fa2fa45c28c1f15e61aac9d3475f88121e144438b8325822f9a349c94d129e499443d840918762fa47258b848cdf1f1c2f58c350f0a31020b4c6590bd630dc62f8811188610243c288870faa1f44336887b032a05a497b8481189a2e3c7258bf28cb317c45d58513175117b600c85ec833727ac389819a8bdb30345cd85eb18321f1c2f6462f8642303a2f6c785181d144e4f58215030100662028513104a006422d8d84803310141d388250a26116c05c8e151c0a1c242ed8459003235540ff827d251117562fa8959099d15f65d78ded16f115466b281868a27359482344cf813609fc9bb448187321e84405440588b630621f0cbfd0666) (q (ReplayFast.packedGroup 6 0x2e1206dc09d0bce171c0bb80db17262f144ef852517662edc25c8bbb08b2054e3c28e270f8e070206dc37f0ff607fc13e80db13be1cc42d588a7174228f45fe40db8e62310a04ec09d176a2f3406d8b7f1bda21fc43284cf181d036e13f8c1b1aca2e6c1d780db1831027604e8bdf175e35dc04d815302fa02e401681b517b9054e6b2801101922e545e5801500462f249758bdc813b0e9c04e80b90e1205dc2a4802d02ba07fc13e815308b607040da814b188906d6111897482bb15245dd8b770506257a0a9c27d074e310c267861710c1052e22c84ab0bbe4a2204ec09d0182052c5e3821502f9052e04e83a704fa05f406dc0c10b8e149410a8bad1856026c25c89d30ab6178400a40c18e2e0f2a04ecbc502fa09f41d38bab013a128c26680c103820324622809b24d9032647889888183395444589790bc2310c6148459091902765d5809d04262624631409d802a395444388a918c64bdc362809b2675002e005930b000a002c04e8bc11866030462e80db02ea2e2c6f680c910fd036e1d9883118b503264528e69187d030604e800b000a0e4c1d980c0813b37f404e8ba717822f640ff800b18660e040648c5d0d9e05d45c5827f0fe50326005809d174e0ed40028393018320cc62d409d97822f640058c33000a316c6fe83af027207fc1c0809d18ba1fec0608c030556032441c40c1813a31742dd87fb0181027604e8c031a0a312453c811318a2348c5c540c9915616aa04ec39307bd002e00582970009002e62d8c15186600145ec809d18ba0dfc00592c7180637f422d8c51187e177c05c8709074e0ccc141925911ae0f22005cc1517b203246fe837f18060ccc5d383a705060f2446e9265001503265d385bb0ff62f64060c1390f560be43e481010e121c5c3898c51187e175c22c8409124a221c252883d184a136435583ff1891027662d8c151866001404e89b5180603241d3827d1aca1de45c5821f17dd02760028c5b182a2e9c04e8c03018203265e086d724a2167c5738bef17160bc462440c18ef230fc5f784090666184204ecc5b136a0012005ce91187d001603f8005023a0014005809d186a305c5e18c5f25d6277c5f88c05074a0ccc0608b8d0512262a060cc5f13be30149758bf117860e7c0bb92f712062ea4126863517b6314c13e8022813b02740648c0d179a2ed414088ad0d962dfc1cf8d650c662e6c1d184bf01360302064c09d01922ee45e880db25d62f9c4ef8bfb0666173446e88df24ca21ec0a58b831c9630bc7158147136e11820a5c9df17f605dc97b8b9f049a18d470f8c3081b730dc064c09d01924bac0a98baf17620a141d3837901b62ddc4ef8bb306660f2446f887b0296392c0778b150a85036e0bb80da82a70274365828b02a60a9c2a480b51ffa05f4126934b0171054e06485c5027a4d4c68792f70f0e093439485e70c6a16a417d80e5121103260648bc481b72e4c1908bba81930274064824317b90326145809d1aca2f740ff8c4327322eaa04ec09d181a2ed4365809b01922dfc2de81bd1bd9027604e92eb01b62ee45f38871051617cc5c1809713be2fec94a83a506660f2494688e281b70274064828f01b6143c5bb40db851e152497586cb06f6277c9949343097e1c240e080db02a616f46f687f310fe0d6445283c908e611641f0415396f6234c5be40db897e1b2c2a488dd11be238c424887b115221944bf86c104421d1c22c85df01b6057424b40c9873e240a04ecc3712060e7c5e28859171e310c365887f0b7a027422c84a92341002e002839d0b8a002c60b8c5f25d6159c970879517e2203c31c877b18961b9434e80c9171a05dc5d4839d0b8a203c3728567186a179c1928c41252a1e12064ce4b15e621f4602892104f20d1c3fb85530ada13f426c8c528017032400281b525d64b843ca800b0ef630bc6068bd117ce0a141188b8302ee2e7c9758be706f20e9c0a98bfb105230b2118caf313be2fea0dac00b186d04ee2048c2c819300141ce8902816f487c921842b1f21025685686b51519002e002839d0b8a203c372880d0cae240c2f3800b046a08c404989af04ea4bac715863927220c9434e818f012a205c06480b708da07a44ba845109a102de3fb81f70aea4c1a04ac30d0d0a1252049c5c505ce05f2005c005073a171440786e5101a195c17386331206054c2f3809307da002c9758e2b0c720c9412388170d0219fc09d8095036a0c8405b8c0e836b2e8c5cc915d20e641d4842905d20ee11b41f281b5091641ea05bc32117fa02dc08a875e82772e545e984bf0f09002e1ce890307da1714319836b05ce08ec5ee800b073a240c0a9835d06a22f742e2880f0dca203432b82e70bce301c5d58bf30046144425f81c1022a475c336813b0c06152a11dc3ed073a203c362880d05ce32e411d823d17ba023c5d58c4d097e16d425d43ed850e0ee45e64093873a1714406877b05ce240c0a9827525d638ac049809507da0c845cd8b7517462bcc5cc43ed981e2e145fe8af3187509d62e282e7073a240c5ee8bab0642310a04acb9706422fa2049cbcd16f22f2c5e48af317a9002e3178b9a800b01fc002800b012a024c5dc8c3702f6277c53c8b8317f630c471c817910f209d45cf4093800a0254381800b07da2f0c0bd885510fe229404943ed8d8e05ec2a481790b760f1422383ed09b6) (ReplayFast.packedGroup 6 0x1ce435f86bd06ea0acc1798c9d0be20f642ec829707562a6c18185f5129a22bc8e38bc30dbe2f1a14bc5f1052e0c2c3d380fd12361cec6d7430b9a4e1b7c69243038be2155479886df18950bce3ce938705e6451c8b2830a85e30f0c1c68832856300741588c1885cb09fc0ff85db0966471c94488b50b06236431442b1803a0ac413e82d59836208460b42b1a58e22fc205879b0d420d340d581f3047a197214bcc831042301212bc1b304ad0a2e0d5865c850b2f542aa8bd684fb0e641e187971126202c05c8cdf136d05763bc815c84f3209c4128c6084eb1764258414b8966366a00ec01d1aca119a00ec01d04b103f60ff866e807318a407e8a80803b209c412803917e22f6c63083990f2e245c68783c319be224c3628b8d186a00745e14039878a17c401c85f117ea2f7c22d83a705060f641e180b9258e321c622870904ea30e40a581ff04f109d662284b3078a17c40c380b90e12102c3cd861d0c360f642ec92c70bde04fc2e8827504f30ac45e3427585060e9c0ff83db25120cc422b89910a76369a133c6f32569093e3eb87d30326120a123d34b0c364a8a106c23b0419090e1d08374847b1d3405c423b84760f4405b423b884610bc2188f7c841b3e647c741bd8cfa042a084c59b0b4206f4760400f801e04220aec15d073202e40b18717041908e62e786ef10121e1c884836118fe20441929375021508d636e86e9032a1f2c42642318462137c37186f50f1a087404f42319c9a137c088879f0e3e027a039c0730dc61bd4344866d0f1e26c2039c5cf2122393431587a10e3e01ca114c79f0b91088e3868e1f04434bfc8e3420b878231fc110858f06c6088c10e820b0215088e3c382388443189438f8930843f1b8c37a82d4838f0dd4133832e837b190c40d4049873e174c97d804882d3184420441638f72144a0aec81102d21ec43eb848082a71a9c0d381fa829b1534196868d101d05261e089070b2a4c9c40d871d12cd03566208731178502ce5ba811916f900b640e881b22de19f439c87db0a620492005c3990c650016002800b005a02cc1938405069e035461b413b8dda4e3a06ac17b02f20a8c09d8149118216ec93b809910f221fc4248865114a2e8444d84590956399c384849b01aa11c4362841501922e720a4d2dd06a904ee15192dd029204ec96e82a3029a0e2c3fd8139071e49dc43c925b24ca22bc10f84091caa226c38983af17fa16dc3848163100e0c0c37681a7049d05361c5927710f2499444d82f90e1216dc2f08e55124e2f4a09dcb79170a04ec44d84590bc605720a4cc450bc62e445ef89ad110e21ec387814917ea03bc28440b3805a002c002832702a602cc0a640e19ad6071c3c381950d321b7437492eb069e0a9407086210d0a0b94301865e8167277c059414d829a054e5dc8bd104fe07fc44d8709185a37fc29b414d829a02ce0a9817b023a15241db81bd0166234443c887f24ca22ac10f84090b562eea10fcbd31a822f2a0decb7716f206f45c8414d829a054e1e2817910be2e4c5ca811d070e09fc0ff8bad0d9e1fca0a6c14d07bd02ce5e380b3072d05360bd854907620f141bb8393171e16f40a6887924ca02cc17c84990bc226b426d40b397be2f1c13f8f06805b002c00283270016001401680b3181a30b40a98b9f044630da0a9cbd105064b7461c837f074e434493288dd186e0f244ef80c106622fec1998be705421ab425640b38016001401692dd01662f3460d8c1902a62e6c60781770172116c5bf870903820e2c2ef892682a74b7460d83af181e116425585e31d222494443870910f649dc2f389df103a2dfc5fb85c702a6149444240518efe0142059c00b000a00b4059821f0442088c5ca42218166087c14182210447088c26686ad0542277c20588bf0dda069c120822903e9088e38c86ed0815088635682a1018a2e8483e84ab183a41e42928603173a088483d421f81661ab4150821f0bce03045e984590956178c868874311161efc4bc82df21ca496210fc3a902c202cc141817d02c21ab415087230b8e031483e821f20f21334301907b0442307c34a85e312d6274c7088514844310a483a421f895612e42928c1e82a711642528152836b1c2423240b397ba02cc4d38283171e02648709255188504ee2558b8481672f7405982a1027613341418161018a128c3018c07188630a483d84590bc643449ab888b083e3d8a059c0b30bce0ef417c881d03822f4c38485e108b212ac96290d0816704ec26681b5111625e46218c2905f202cc0e041b585f239540e0415d8e12249209dc15d078e0a840b080c50276310a0aed2dd05420574141837f07520f2446e92650812310a0aec16105060314622813b895641e206dc2d5026100b60058005064e00b2064c4cd11d902769de8946805b002c002809d181a2ee45e883a703fe09f401680c9173e02e40bb870911aa2e0a064c7fb04fa0dec0ff8139019223742e68c3713be2fec17b813a819328f499283bd17f500b66068bb9187203245c1809702fa02e401681b5186d032661c827d1aca00440648b9f17f600540118be725d630da04ec09d0b76036c5d786cf01362f740ae857d10fe22947338bd282bb2f344ef8bcb074a16ec2e381770a4a2e545e784b917a6178c3e640db813a036c5da8731181d036e04e80db02ba1b3c00e81bd8e62))))) (q (q (q (ReplayFast.packedGroup 6 0xe40088113178a310c52d8bdc837f32642368c768227384c6a98d83195207fc3a5827f1a1e4bdc7018dff0cae1b8c4a840bf853e0eea01cc1bf0023096401c801112b64b1c45f840b0d4217bc4d580b90e26465c33e82a5069e284464d81f9063e0f8c237824a807302fc12c801101721c240ba8b8f070616cc01485d91886249c01c8c3708f630a205fc01112b62f7412c801102ea0b92008c2590be207f4008811302fd00465d582bf04b207f400880bf274213d497b87bd002a1b146038e1f178a30dc62188870b5e026c92e40bf804202fc202401183fa17c4008817e84a739c49d241fd83fa13d2125c7f70ff2196c19241fd84b20e441a381fd0fd61d541ef8673066216dc3d98bab0612301a0fec25907220f7c125834704b20e4409e82a3003217445d58bdd04b20edc98b8709057e07f413f8bc483fb17744d683af111622cc12991c703fa351c0c184b308ae0f6a151c24b068e0abc5d58bdd135a119c443424b84b20d1c1c8840507be0cc41518021005203140968c071756111c1558119027239c48188c63070a092c5ee434784b20b6e1c8834684b315cc12c42d78aaa175212cc2590be21ffc22d895b08164b1c8cb80b90786061c2db87b30e120b6c2db8c1b070a1fec30f8bcd181e2fdc1d584b305560de460686eb07922ed416b81fd077e09ec0d384a0879307fc13f83bf8b2216321bcc4b30b621764350861d0c36187c3669259176a25e416f89530c523f740d383be85b720941bc85d9188a232c6048bdf074a0ccc14183c911c223741f582da8073156401c43eb8a362202196c3791ce90c8637a86e30cd905369a0836906420d843e3858b029a0cb43c9880c846b27ac9a0836906c20c8411a93b907d511c60558bf0873b11e45e3839d17bd095e3d58709258e11e45ed8bc3188207fc55083af081209ec44589491166095a111c3ad044511b66548a5b18e50d8e5f8882117e90cae3bf855513750ca6194832b06c607142c744678272301c5ee82ab075a318c5e287fb274911860c983e2888f387c5fe840917950f8e3b087650e260f8a140ce1f023204e41bc802306660aac125405189b201420ddc1bb232d088e1408222880f2f7c6228aa9178d02fe1db839315121bc457385950b9602fa1ffd2b70e3a1b821f6c3ad075236a21f2c94105d1051e361814687c31c8c1f643db8bc62492090c6eb024108ee2a9823a81c34b74070410986ce0422190c7c1109903f615f80fc81d703ac190424b8756092a1ecc5950ad107760a081dc858f0b1c16283cc87a30aac60243cb8556329c70f43bf8bf619721dac54f0171051e05c8e8f0d6e051a071c61b01c50d068b78ad4867b0e9466d41a98f1606a2181cdb5135d0bc65d185551749096612c8c1885df209c6068bb516fe272c60742d58232301a082c3a9075a2fda055c5f1020a061415f80d501550abe2ec87c284fb0bc432c4105820a0afc055827d05aa36040ba82ae85ab17c414c818684fb041415f80ab077e26e413e8d81055f256c13c427d820a0afc05583bf1372411a04ad0ad012a1ad454a894a83531e6c10e80b882db430483d410783524b5a082c2bf0156256c15f80ab01aa0b52078c13f02d903561c688188177137408340ab8682035400e8285068203f42f880ab269211e428b80f1025a0edc4dc834b02fe02ec3ce810505de078444e81c91536031426a847f207102ee28b8303148249944a685d9017616c454d85f48177313c1da80ba8157035405540bb8b5a02ea055c5f102fe06fc65c827d055e02aa13eca9b1756145c75b85f10af204b413e8119017616b45ff40ab867a02aa1dac4c318c109f6062903a81e30e3413e80f0855f0edc1c685cf02124c64157821f00490ec635881fa85ab21dc60c427984f20b521bfc82317590d56683882719c903f601480fd06aa0d04142801d0b6e4e8461883b1174903f60148285003a0d041aa80fd06fe0ec63a58bbe86ff0074142834106aa03f42db8c31144a352c6298a5b1c1503f61c68cfb002a16dc6338287005232cc45680fd272633a21aac37f06a90e766308a5b18890dfe1a0828501aa0dfa1cbc27f238d0dfe00c85eb0e5a29e401083af0bba1f8498b89ad03fe09fc5ab4377a0a2042a1aac34114f200745d540d5871a0352148c2910a8d09de040802a82034cfc3e389eb0b161c4c13b810b0d421fc2078c9b302021d5c07885a106310a165e4801d17ba0d041c68b95050a2f6c1a3c3b710650a164108bdf1a26341453c849d0b2a2f541428bd7179649e426c83ad023221721a0c01d0ffd09f617c834081ab0d249c6401d81aa2f2406a801d17ba2f6c410827d17bd0bc64d1935e803b035400e8bc905e22f7200ec0d5003a2f32197c281111d0bce2d982f286431ddc15e40a7897a029a06ac32101aa00745f1876b17e50c8600e80d506422ec45bd87a717d10c860ba8be28297130c0a5430d850e09fc68e430b83e60c7c40942f389862552158cb8d10422e42071c6a31d35035615880e302ea0354172cc43178a1e9c5c742b387560b92090c4c902410abe20386bf0f49035606a80e38be20e340ba80e2852f141463040d58bde49e405c83c313720abc48b8175052e0bc42f882b30dbe035461a42b3978e2e443d38c44852f29e42f7927901720f0c4dc82af122e09ec3848101069605d41c6813f05e2) (ReplayFast.packedGroup 6 0x9c43da801e84b309c412c8427081e3e2212ccf7d0836484a12bc5450c7e1252103c5e706d6080c1038371231d094e20192bf0cfe1252126c34d0fed092e12593c91ee1092e369842b083e477a11dc89b20c228c2110c7752611066689083590cd505061d782211ca902c614c819907660a647658141027a050c0159147000e1b141b98367047e02c404783d5000e1b1409e813f02fe35ac1a181e5047208d439e87351db108d611a8c608473132c3b24235988230145d48b8d0fc63502118c4c7000908a6336871301710046008853884030044100421f80222e9a108c011178108360088bd883fb00442b041f9802215720e3c0110ac506960088c14832f00445f74191802231420bac0111805058e0088b8a82bf004462e414b8022316a0a4c011184904d600884c4824f004461f4109871e23a2002c011000903f600885930009034e06980ef8782463a069c8c5265102de4ad8126813302643d18de08157083411d80ab016e109c91440ab886641a204dc47d0cb9026614782891aa501fe00880d280eb103403a403985060e9c7618e54804b004403f4021a5260fba00ec5ef027e13740cb822908ba19b474088730b4619fc0994019851e0a245e1401587520cf2008c015104e00e40088470802b052400a8011003200740128d651b02330a00ec039029200542f8815f1aca0d5200cc0ab004a008401c8149002a00446c48cc300320072012c039002a09e2010c0390292005400885f102be03bc1aa8025073232e400e80b919be1c7438f85ed0322026440586c5013632bc0e381090042374a04dc0151b9d00e60a4801103f2069401c93310eaa16642ca8cd119ea2b6436d8399197232dc677880f19ee026c36281c68073052c008814903f20694142828300721de436d8163197203f4677813519ee176425e85f502ea253c87088a918d2494497b8cb70d8a0dec7194039802205240fc81a5002a334437e86c3047208d46568cc7199200e466282d7038106960a5882503f2052400880ab19a5052e00a81f9029200440558cc28293058400a87fe8213005469940ef9b46209c6c540a7946e1efc0c940398b5e16b46c74015815600440fe8039043e1bec0538021002a17c41088d05029215dc09a8285018a331c15784d3199e33246658cc508b220fc26c8e831d0e461201cc21f042234140fe801114f200e42f9814b17622fac5f681a516f500e61088a79043e341400a81fd002200741428ccf199232b466584c30aaa069463280490072331c0848cc0802b00543b58210802b005410f821102c217c42f9817e802b087c3ea8d0f0ef600441428a41111622cc0fe830d075e08446828a79002a052c175808f135e03bc1e688631a320cbc6ca421f83fa00441b141fd815607f41c883b7106608460088bf283fb13d40fcc01112b600720e3c5af1bde18dc31441bf86660cb20d2c5d9034905d643c887b24ca253c5208cf70be902fe8a3860e813f2c1c9d08186803305242f9820b05dd004600880190ae500a69da8526802300640088278803300643b58019013e35fc01481750be202fc36f8b9105e62f1a05fc011003200a40ba8a790b6e31842ec80b90bde26ac04f821d0d4e2a6c5c68bc3065609f46258553076a0d3c3fc409f8052006496383b700220afc04f8393017d06962aa827c817f02e48cb85ef027e3a3c35f85271fe20d0204fc02901721c2400c92c702ea00442f880bf0dbe30245ef82b1013e2f1a05fcc0517b60ac404f8bc2805300643b5801914f213d400a81a5025a06fc68285f3017e130c1a7802917322e4c5ca8ba105e20422014c2bf0092071c08c83ad018a40b47389033058e0b040148bd503fe2ef20e3cbcb1766296c5fe40bf803213d42f98a79025a005400880bf180906fe00c84f50722355c2f881bf0dbe00441ce41bf834a006400884f514f200546028a79025a02fe0628ba9023239c45ed80bf1785069627a801900220afc0d285f3009200e20d2c5f1003213d41c88011034a1b7c6ab839c834b006400884f50722355c12b416581ae3d3c0b24113a4ae20d205fca41110e0ebc09c83d1274900e697b839114f20edc9d683450f561f2415b8e470f6e4d1c19481f700ba04aa014c1390795006600880190be2057c2a880190ffd009665488271911006601285ef02ea004401c890f0e0a2a4400c8b8f1d6e09d405f827d00522efa05fc5d90cb2253c9608c4c813f0eac9af8879115e0e5a012c039004a0edc15f84f51a1e4bdc37b809f175602fc14a82030dfe0f740d28942817f00e406280250042027c09680110be21bec2698a9100520b5481c409f804a02fc27a40259756027c0128039038e13d462187bd002a301c5e2828d0702343c3bd83930556387c6db8887011e22f44d780ef059e0cc4649409f813e2eaa084c70d0565027e01287d90072004415f8139038e06fc02487bd018a0054096809f1b6235d46a382ab075a387c08c8253110d027e5e2813907020a3452d8d5d05560eb470f81191b6e221c738902d042220ba012c11300720e4c1db8011057e071c26184f5013e343c97b8657076e04241c98024813f0be42f882311d6e027a0e3c01118bd00963db9177049a00943c68669118d027e68792f70cae0be408482310dc6087c3d68579013e0ae485c81c7010e13a48a490af1d4a26ba089cbab0fb2)) (q (ReplayFast.packedGroup 6 0xd9e8248679087a147a1b2c04322e50d8e2f182ff09b20464104891486bf082481b40b3823202cc6048bcb13ce2eca041ceff010612120a3c30d1235030e0a380c286b3082418690a2837b1db40de43558dea196c4044347894e20721a2d1a323260acc8c64343a3ca47ac15991f48683478c17791de867b46ac15991a88667103434841fd881a07f2198c40d07d10cbe20690d283f310340fc41c7881a071a196c40d07f90cae2069118865310341fc4325881a1a5209ac40d0269010e2158042863f10b402143138852010a186c4af00850c262608042860f109c0214305884a010a181c43100850bfe2ab804285e7108402142f1883e010a177c41d00850bae20d804285cb106402142c1882e010a15cc41500850ade20980428567104402142b1881e010a157c3f700850ab61fa804284eb10d402142598866010a129c42f008506e639982b68337199c172414184fe0502071c4c901c504ee034825282030a8409d40f58a7e2222005c00b00fd006e975807e801f006c00740e9838204742db40e583620a9c83d8771206101a63e38a79020203a42b680f526864d0422d870906d606e403483530b26066c8b78efb01ca1ebc3f882af268e394c0d880c5210641fc12c8803080e2eb2034c27501d217ac2b681b90b8e181422d89df13d61494034427581d209d407e804284eb03a42f5856d0372171c302840d09a106e622d8a7902f9066e074934106da4d0c07a85eb0f8e066c2e081b909ba3bec13a424d8846010a125c49f0b12126a0f0c04900490406080807e835f475c8ed873723b104062f587c713be15b422d81af02020f6430241018f8e15b40d7810101fa03d49a0836106d24d0c2f5856d09a2170c77d933f069a093434e87f5268e042c3ce86bd090e16043c19336839f073c0f0904505fa42520f0c2ff0571073e9959070835f4d041b6836106d215b4080934301ea4bac4ef933f0bd629e43e381e1000a170c2c98efb00860d34126869d05d24d1c0d7810b039e079c0d88125049614f41e78c0517ee208c60441e1869a09340f082e884bf097c28d85192281090e899825f0a3a47b211bc203071e0ecc1ba421b86be16a210ac019182d044633a85c5157217e42b786b30e9220240888501024902ae0558455008508261f9804283bb16742709056837f4eac0c941a39a9a04bc057414982ea0ccc0cb4147827e16a40448172803f113c00f8042812b0254021409f813e0092078c52b0b0e14a2074ca790f11024e71b81f680bf093c09840438086024c0a4805f170204746158e39176e1dac614409390f249940498c2901d205246118e1f13be2fe2074c14902f22e72049ca791851017e021817b0291010e605805f01e2010a02fc04318521c8c0a4805f01ca024a02fc14918524bac4ef8bf901d21ea41d3804300be0a3c39183c5000a2f9437d81bf06660aac1538bb711be3b3476793a481d3017c5e74043985200140748c271702017c0a489df1ab22fe42f383c506a60864265817d0172102c0e687090dd61d9413d804900be2f3c6158c2104123d645f28043176d03a660f805f179e05242f38005184e012461581770ff62e740748195176d017e0a483271852051c105800480870a840d1834d0d5a0ab40fd805f008601ea0dac6f30471065626586f30e310536231800482530ccc83940e18b2e1a5a024c0490dde0012024d2f7009200149d080e10eba132c0c340e18d321a84024821b22121e1c1b283768093200416081dd0e9a1ba40da8129029a4b740ca82150f0e1ff407085c50c0a17a4975817d009207d210ac5c50c0a17a458f4195825217140a686050bd206541cf839302f906560ca81dd0dde04a42e2814d0c0a17a496e92eb060e03840be82b3260e4f020cac1dd025217140a686050bd22c7c3c382b1032907762e28d6b25ee04a40a689a0836b04a42e2814d0c0a17a434c8749042a25ba0a6c14d0e921fa4247414d829a086c002414d8aea04a43c987870fda05342e2874d101e212c96e800524a6120c3108237228e183c0fb414d82521e1c3c987ed25ba4bac59187650c420c2a094c8010582132c0024069a6621f1c2c58101029a1d3c389875300d24b343f881dd219204a40fa806b268a069c3be414d8f8e162c2a6854b0e9e1c4c3a992f51172138c3f8810b0cb607d2072c5c7130e05dc09e89df0bce4bac687935325ee1e1c268847508fa16a44d780e5031e0bec094814c828f309c078c823185503ae07582428127171408e897525d606d412482eb01260014265817d1a720a9c22d80b9028e3a3c12981c10e56043435b86bd14fa03c42474093823a024a175c11d181506d64ba8bcf064e082c26840e98812223409c8493155206d45fc40698bd601a445f829101d204a20e8c1d703a20094175898683a307641898069039607443b184530f310bae2e1800485cb4ba412e42d78ff60f5a16ac7230049019e03382c8859f2fcc626877f18c50b1e17c8dba858300940af809f813e001215cc3052065022e045837485670e7c7158b07031e0c0a014c02906e905fe1a782b302fd0ade4cd917a85670e4464942b18d56133433f844a855f1fc40f587f48547183c6e641598d360562142c10724d509f637a883684f330644118c62844b2dfc1128c1a84eb04944ee4271887e264a12ccc1b17c61dfc608401f84b2) (q (ReplayFast.packedGroup 6 0x277c2e185ef064e132c0bc898508161c4c0c98177117e020c0aa81cd0fbe00a414281ab012500a609f83a10051038e034800500fe07840cb815f07021fec01292c70172102c4ad8175024e465c0dd87090dd61a8410683ab05560f24251830d0eca038c22787df03be197206bc1370506025c4aa80d70b0a219c249411f9ee20ae48f1411b86860d0415b831323d103de2f4813f0b9e012405c91970c623a3c28180f50249039600286fb023a012400c8c7f0036277c2c980d300d203a4096813b054e031483b80e504121ea46078be902522ff2073c3610ecd037626480048033085400c828d176903460568004819b033484d90a5056e42ea066c0cd212e0c4c85340cd85660bbc84e404f810a013a03ccf8d05623e5a03ac0d1216d01b606d871308c9015e1b78d69050e3782029c7090495013e23b833a80230044020904b009e010c83a404fa0963cba020c041060609347b540419ede010c8f0401785e2005a008c0111eda005e1598f6a80230bc402191de801305341f74001801201040fd804122e200247aa80532216013c0009179002e460c4bd8011060245d402b81fd087224cc001926f02e24d344e1811f22d6437406e80cd00da3f6c824804704ed015e000917900123d5400b9183002245d40208368802f00247aa800122f20d94004804103e20ec400b8005098e052a00bc057002e145c8cc4057800245e4029910b029645d428d80e718a901060048f55000245e41b280532216010486e80091eaa00c4027800122f245cc27981c700ea24f2020c0091eaa014c885800122f2015c8bd827522e600d4320807912f607f4020893480f3015c8bd800122f200247aa8053221609d48b981ad22d601e48c0804f25ca03dc28b813510a5015e000917900123d541b2805722ea00247aa800122f210e48b98003006a01e48c0811b09d6062a08dc2e300123d5406682c31fb5005e000917900123d54002814b0b86118c8b980350cf23ac400b8c5509e215048c0845d0ca61db4085405780123d54029910b009e00048bc82f10a36004400281fd230624cc867832d0cca45ec3f2814b18aa17941ab405380123d5408d800122f245cc021844d00ae45ec00284c700a5062e0e389350f020534198411b800245e40048f5522e6010c02b917b0872000c06681d71fb5014e029814a80af001423180091eaa00048bc827522e6015c01a864119ba4aa419740578d1600240008f5522f209d4228866302b6460a004c009036e00048bc811b1fb6062c8ba81b900ae04d447e405780ae000c00091791b1a442c0ebd04d209106e600081b700ae062c22591750ce2076c8b5418b8012015c00181b7000245e4220917b03fa233c4b5818a823745cc02b8003036e046c220917b08d21e044b2818a8237412400081b70012015c8ba844b138a076c8b8916b00b219c419689010236157c6e0818905ea0924482910a802f005c0fc4135918607f200bd2b30661002602b85170012000c0db800122f204d48ba844100ce45ec8b9917f03720804330850721ba3f6c00b910b09f625ea09ac0570a2e0024000813522f1015e0db8231000a015c0dbc00122f206dc8ba82b322e506de45c800122f219e48bd831322e5062e39f8324826b146c43a910a81cf0384486407989e236f495981c680a71aac0124001826a45ec0fa8001088a3d548b9843722ea014c01a864101ee0014428846306e1015e264802480831e040a6832e800304d48bd80030e7e41240008f55000604d48bd80571fb6039c020405780023d540668002808345cc01a814d0d25000603c81f500ae15ac001813522f610fc004917322ea016c32086650316141c1998fdb12ca258c02080810f0249bc0eb802b22d6000449c418b800604d439f917a80f304d48bd81f500f210fc8ba866522e6190402b856b0012016c001873f0a0e0ccc7ed8965008202043c081f300560004326826d22fd01e609a81fa80af45cc0fa805722ea10fc7aa8035026a45ec001807912ca1e040a6906281cf1984333917f04da45aa03cd04900ae45d409a917b22e6190400181f500f2460c29a8067133645fc330833280f304d48bd91730c8207d433192e280af45cc001813507e2007c138800900b604d48bd86650c8207d403c82d512ca258c3c0926f08d23f6c040802b000219348bf8ff104da09240db916a800311a47ed8eb10002015c02c818b20c6442c8b5917d08c6039c9df9143073608b418c837502de04b216ac135239645ea138c13522e6000c0fa917b0a2e09c4332832d0652000425584b50d2509c60fa813522f6199432088cd12d60b5419941f584e204d40fa813522f609c47aa82f325ea45d2138d17304e204d48bd832b056e45d4277843b145109c609a917b04e245d415b9172865704d48bd8003060a45ca09ac36722ea04d47aa84490656180c09a8f5506da112426a86ad02950db609a8f5508920d9c8ba832b80060ac48b9413586ce45d409a800308860ae48b9413586ce45d402982eb22e600d409a8607029a0de209ac36722ea0bac1b686a922e600d40298383065623e447d878110b6053419781350e5e0ddc8bf4383806a0bac029849122fe12ac1bb8379865e23d403ac85700e90dde323864b22fa460435b9347037a03ba1b8c781065d0db6012836722ea1abc175436b82a237c21b4d2f503e1) (ReplayFast.packedGroup 6 0x23c11a80130c06005411b822b276633340524015800e1cf439d8ed480274ae451093290e3e393407785e70b86181423b838f014a2cc40588622801b003400980050036005406986f90c7a00c200ac01502f6006c06986a7000a164c09d9329064e082c03489df025a170c0748019009215c42a78b050a16046c58881e90b461384131826104b60544081806f01190126024807f104630145d48c4106c6312a03fcc09175a31141b18c4e80932fdc5cd8c0f06c6304200ac17d0036034c00a8571069e2c1200ac069000a005407484a300360c9c2c989df00920bfc5d18c4b177a2ffc5c385e102320a3404b816480930f14034800501d2006c07787b301a61a9c10589df009201441a590aa8093180c00ac01b01de1ecc00283270416179c4ef85c300d2261c0a78553009200541e280e901aa0146041807f10be2e8c5d68051172d01fe1d6811900fd020e5be8bff181201445f0407f9c924dac4438bbd170e3b7c6274015802a304c5fb8b9b0ede304200ac823002901266028ba918a61dbc625401598122eb400a8c570eb6313a00dc00500361bec03480e913be04b42c980c5027601240bd807f206e39c41048bfd17a631145d08c0f0502208c5f48267188101fe002807f17362eb45d0830d0412428c41184cb175101fe002811917ee2ff46048823061a082460284cb214501365fe81191741012600d80318ed605f200dc06901d2277c09680050b26006c08e817b1136008c01880c50276091c02480b3206e40fc1048c410d923112024cba9175a2e843648209215100e681b903505723caa018c06901d2277c5d98b93023204b40028593018a2eec09d835e804728c43e285e71356132c1528460803701a407485e7000a164c4ef803117662e4c5da8d7700462ec400d8bc710462f0c10c8bbd06c62eea018c06901d2179c002859313be00c45ca8bcd1796275c5e4801b17be208c5ed821917aa0d8c5e9403180d203a44ef812d0bce001401881b1054e012424a881d0f8a0d841d1858f00722fdc5cd8c170446303a01cc1ff06f6013401c807f10462ea203fc1191046301201cc37b1d46208c6028ba91c920b5c01c404d98122eb408c81390bc200e475382f702cd0126384814117362ea4072837e806301a407480050b26132c4df80c500621c240a08359174100c606084cb014e1252009c00d00d2087c0c88013042200c410681e102be0e2402481a500fe00e40a08e010291012610f820d03c2057c01280690322279c16d8162806308440bf80690322087c0d2807f0512065c011817525e20092009c00d0ed60612006c013000a003401889df0b2602e406986f90d4e012447780bd04c601341518e36809b048c0094049801a03bc06986a7000a004c37c859313be080c1e180690a0604bc71b8293034e09bc0a9824125ca1f9c04d81d0806300344ad8024801b004c00680310ed60014009840b030e02b40804031804a003600280130df617bc1e1813f00d2170c4ef8593017205dc8c7870901d21ecc3df87c502f20b4c0188503022a020c747812509ae024c07a84a309d607740268091001a445c3ce87b312d20b640478091018e0124411850516fd031e14b8b8c81230f841dc8c16801b003460d8c0911c22fd2006c091018e23840068c0e818f00345fe4091801a2fa2041c005032a004a018c0050026065403480b9000a164c31f816b13be22fc3ac8f4d1fe20f0c8c787c500261efc16981790f6603a438481770b861bec2f7813f1d1e049426b8093261e128c2758049024e00362ef8209049624444898919109221ec45e896111ce21a445b897d0a5a148c0068b8d180a2f6c60b837d07720e946e5400d87c2208c4e68b7f17ee2f34112838b11a2036408b82510062024413a800d0bfa0bf43a3870b1122200c07c819d0599012660d8c09172231846228bdf074a0a3c1be85df0412092c489891912c2239c45b8dcb0a59004e00280130422020c105804901ed020e0098211000a2f1c0418bc302f2208c5da40498786463c05c85c30bde04fc034820b009218c47478ff1261e0492009c3c300d2001407185930172463c0098067018e140a009c0e3000a004c26583c3231e1f143df80b90b26180c0bb817901ae1adc13e8e73269622843fc834d020d035e0718005002605e40bb84cb094603ac1e1918f0f7e02e44ef81290fba1a9c247821d1812306c5c88bdf01ae3182094c0e3000a004c26585930c0605e400c81770172046c153820b01a604d408340138786038c8c787c50f7e00142c985c3130e07343ef801304fa123a075c0e300d200141e1918f0172164c2e188010252034c31f86a701d6261c3ef801281d7038c075812901a61a9c03480b9000a164c31f8801010605e409a8177020d04d60d4828a820f0f0c8c785ef00320e84301811b04c6096c29340eb878604a406986a700d202e400285930c7e1c74400808313be170c2f7813f1ce6004c23a85a902f205dc30180190ff2046c12d834d01d5004e1e1918f0f7e02e44ef813f00d2261c0bb8179003e055471b8a470026041c28182bd07423fda094c9df117e05dc002880101060f0c8c787c50172164c2e185ef027e01a43908efb0c7e091c0bc812500320a9c049860320b6046c05f81a3140e3b842814127981e208c62040938b86494a041c3c3231e1f143df80b90b26)))) (q (q (ReplayFast.packedGroup 6 0x3e941f39115008322449378dc1132e092477d8fa680673d147a08f3f1e92016401f83e7112249bc6e0899704923bec7a54027804e13dc001800103de195432886a50d523d5c7c582cb042e33e40d0402789ee00f400081d903de1954352863b00220fbc47588f524de21040318f5300b237044cb82491df63d72008c4630d4a000c35484d08013180c001c00103b207bc05e86550ca21a94354800300f2009c01083e7112249bc06386a90d4a02f40f781d90002195400180090022009c329806f00f2194401083e7112249bc01988991b3e0ae487f814d05c100ce7bc91b9241e31b46e080852445009e00480110caa02f4001800103b207bc32886530d521a9c31d8971004e48847bc91b9244a43e48a7821701be00cc135922709d614d42bd402780120fc400885530caa02f400186510ca61aa430d8041249a01340139104808302f400489710082004432a81ef00f2000c00086530d520f9c44c8d9f0c3618ec002846307de147c81584f700e9010600480110caa02f40f780030ca63e5c7a380271ea1002632a80bd03de01e4001800103b207ac32886530d5218ec05880e500823e4c7c783e709e222646cf8008808302c40208043239e49141f3889124de31b4923918902d902c602092211ef246e41f3889124de31b4911918921310106020921d1ef20bc490740418082010c15c923280833e141598f8e80230044002402181924882008c0110caa02f40f78079000600040ec86510d4a1aa402084630c7613ac01080d701b2227c63680b11df609246e09237241e4af41f340d98f0234ac1f783e72441008631d8f790042031a06bd1b90572470a058c0b12445031e7bc8f851eca035c6e0808584923bea020c65109061a9c354857f0d0e021402380010ca21a9402080ad021a0d2416e8b310121010606380ae80231aa4353937b12e2194435286a90c360044241931306b615140208024818f05ec00c4041866a0daa008c01103d61eea008c6a90c3a186c06c400183d607bc05e86550ca61aa43538001002247848f980411daa47bc06a8971226a009c874937b01c607ac0f786a90022010405e91ef0caa00048f0865323e603544b89135004e43a4328861b090615140a8931306b6003c6f883490a4213fc0c0402789ee009a008c1eb018e07bc3548011209603ba080c6030049031e30180c68023004407bc11f23d103be0f581ef0d52004483d40eb81ce2cc2072cf9700864922071c61d0c3601048f78f6f0572479c06cd31306b60c8c29940d781ae3e147b28e771f29035e15c80b118da470a06acf6f0572479a067cf3b008642f2064d23705723e4a03fc07f1f160acc7cd40c78d4a0092060d19505723d7a05ec6a906121a9401840b381660ac41758f7e816748541838f8a80cf1d8c033801e81630ae41839238814f1bd41aa879f15921972037c06f24763e5c15c9224814b492c1838fa081430c1418f8f92813748b490b82f11f01024e31f92bf103d023e0468f9b1efe0c4c7d0408d811a48ac13a9230811b0c7c021924e8117022c2d4408381063e2c7cd82b31efd020e03f922b05e2485203fc043057248fa03cc00325f200fc7bc406f80de48641758f8280df0c1c03c4051868e206a026d245246e46748b14039a41247f415b9202804700346314015801a2eaa009c005009205ec00a8179054a4e84074832700462e845ba8bad172a16fc0098b93007209fc0a34013800a05e40094023802a001402480232742318c0028049002a0d4c01185c301d228c42f382a5099605ec02680390af60144036890b049e1bac42282390e360952028c01500920a9400280e9009a00e44df8179064e03149d084cb02f604b422380b3110e40dc81c903110f6082406788d1170900e600285c3099600e41a9855314621ecc44d87170e260c9c1db85e7274205e40bd83c502422754036810b0c46014477f838d1dad01360028179054a004e37980c90025005600a804b801a310a00ac04902f205ec025804d002a04745e3404d809205e4025803101d2177c14684b502f6047444d8b910e12025c33d404b806205ec0068b8f002a16fc25a895517890126006814a807340bc7774031801a317a016c5e70b8604fc05c9197271616a433e934b0c061c6a00ac5e7000a170c0be889b146219f40168031002a4e2c2d480390ee60b4a01cc4c70d0d005600284c7001a0a7c00a8c5e806300b40be889b146219f49a58012805b05f444d8a310cfa0e3c0028295005a004c36282d3000e0cfa016c17d052a2884518800d0bce001437d84c706ae15ac01680b10c920c5497e808f002a08d2016c203071e28c427283110441004e002800d002600b48aa817c805b04c43e983bd0df604f4681839b015a120c2658603040e2ce4122876910d6012c286810e80270014009817d015a120c00286fb001a132c00dc27918bd004e1db838f10560d241e9889b146219f41c783b70026179c00285c3001a006c26586030476031405082070e7216940f182691cfe3a240218e2e80370034518838f11360edc2f380050b8618146df801b047e1fbc1b980c5005a15140da81ef02b21f44074803906b2013200dca31000a170c2f386051b7e00348b0889b076e07940f181cb036a031401685450e7201bc5094013800a1bec1e0832701de080c31e817d14420a541c792b9047e) (ReplayFast.packedGroup 6 0x117422f810b080200aa046c0d7018e026a041c0bd00a100e601c808305620c149034083a4020b948fd4003811a000c046806501050286002809f0035023e009801a811b033c0478065019e023405080a4819f19e428f808d019e19e4032808d0a3e3cec18390b2811b023491886790a3e427a046cf7f04b21a2c04680652441011e33a80468293052c0a4407f80fe47948fa80431ee5051e06b80c100c1017e0a3805e80eb02f4069807482a3053c883414b82964834159920082970fc415b814a8293481c8fd83132409051e0a48253028d05260a482c1049a484a0a4c149243d053e0a782b30626440a0a7d0fd05de43da0a5d1ff05de47ea0a4c2b32469051e02f82ef0626483a000c1ab000207da0a1c08102864a42022c0d7008e00f4022413b89ba04ea09ec047007a1b4202fc05f243a4844172922880bf017c91982b72485017e15883052479012602f804880db01b4024413b831a0122016c02d009104460888048826f0b4402441358d0e012206dc0db009104c61ab8048825306d402440e981d20122070c0e10091049e12b80488247081c02440fd81fa0122069c0d30091047e24a8048823b26fc02441199206012208bc3350091043e4ea8048820f4ca40244103864e0122080c353009103de4ef804881df148402440eb930a0122073c131009103966b5804881c74b7402440d9a54a012206bc5e5009103562b28048819315bc02440c78ad60122060c5c1009102f62f38048816717a402440b182f2012204fc4cb0091027626380488137181402440958c020122045c5ff009102262e38048810b171402440818b86012203fc07f23c60c7c7b8407f84ea0c4c7b5407d80920014391801b0dea1b8c06d401b801a006a03cc21300910096006802480eb0f0401b40658c060122031c451012901660bd8048808f0004359401781ee011c00b91de809f0f041ff404781ee005c0218f6c808305ec04f403d80024a72012c03700020f0494e8025102d00de00084b680170f0c00540358a3e2be442140338326071418540278eb238dc0978502804b19d477d86b28043022c10d401182ee0122004c25f0485000e0598020800302f400086510ca61a9435486a7004a123c00181d503b64bd403780211006004406a91e08007009c35280348003000432a86510ca61a9435486a70c76135401e8003091e0024019906f20d6200c631403389a2118c26a92f50066010401b90968067180c79c909b05724292004c6a50d5213543288653091e00f400086550d4e186c0f681db11720024019860323a900ce35386a90d4a194c3288655000200f426a848f03da076c30d88b90012000c83588031c4a1cf40314009867a00248df803323810026159804680071a9435484d5009e07b432884d10b86016c004817903b6016401e800300c7180c8d7404f8d4a1aa426a806300b2186c28f803d009e01943018f6680cb0ae430191c4809f1a9435484d50ca2013a031c0590d5200f435284d50ca2018c30191ba80c71354027c4d10b86013c8cf80650172002202cc61b0d52147c01e86a50002194432986a700b2134426a85c3009e123c031803703da076c02d91a9236646fc00483c70e7a05e46f0403785e23d840ea8037002d018e2a99219236e48548cf81d503b6200c04d91df0e4e389202cc61b0d52147c01e86a509a2118c00086550ca2194c31d82b30082076c023d1b522da47348e488030c150106021855300820acc2788f57278e3dd2020c0470081013e0448081090d013627490c8807f00fc1f74047808e3e0c1598f8c808f0bc40219218808348bc92082b91f3d00f635286a909aa06cc01380358ca2194c24786a70035009e00086550d4a1aa444d8efb0532324c0f880e702f20272001c6a50d521944000865504f607c43538035004e000c77d403589aa09ec26885c300b6002471b82a30031009e13d827300ad00268948847090d000e13d80010ca21a9435380eb01ce324c04c400180060024825800103de194432986a50d4e009c79d8025091e1cf46718e24804f009c0018009209600040f786550ca2194c35286a9008600d40128603019e42fc82983e70e7a200c10b88950db205343044027800600248258651213e000c35280010012412c35380250ca619442478033214100263528025001200040f786510ca61a94353848f006e009c90c8033242900de2478f831efe00ce39e910c804f1aa4328800300120bc401386032455009e35482f10d4e1a9432986510002000c004848f0c061c44008c73d1c490026352802500121aa400880430572000432a91910ca207bc03f88a3112a1b6410b8653007a4902008c00103de195432886530c76009c7ab8f8d1f1600fc45188991b3e00cc7c384f100220fba019c0030c06000c35286a909a9009e00181d903de1a9435482b3004e00cc7b3800909a9009e4758891004e000c00081ef0caa194435286a90d4e187431d8011008200fc451819f006e0fbc7cd82bf1e5213ac0c7810d1402011c027857b0afe171c01585f70b0101060f781011eb500ce35486a50ca6194432a81ef000200cc02c926f1b82265c1248efb1eba00040f786510d4a3bec7d182171146225436c803d80221cf403e403380b203047d2803f00820f9a013c00103b207bc32a86510ca61a943548033007a009c0608f8d1ed2)) (q (ReplayFast.packedGroup 6 0x21c24186eb026e1ae401c8083900e00640be401f803e0c34025401f817a0134275802b0156007c045803f0a5e02442d3809f10da462409283230106451c241874d0195027e05e802b003e02ac275803f0a6a205a048c01f015602447848532812314cc720831f1de102360068110806b462401a401d81aa007203ac10300e9021606080a680ff031c235407d810a0b9a035c02b0ec1017e015876480ab00ac3b1404d800a00ac02c800d160e004408180c50096013417c805504ce0c34741805f00d62eac6a08c0680bf00141338103001a01640088c1917562f140b48bdc80ab00ac1ae8351061a4222026c04b061a0204008802b0206047406290a280930a3430a403f801a15ea01ec67509f1001e00381be80770c241868e12803308a48cb4009802600e40f381ed009a0704004800d00790026002817d00120064048839b015a0a7201cc013007200ec0158019000a1bec050403b8092017c03181e9029200ec983805b019900ee00981c100be018c024803b02a200fc91e9229055e0ab402a83451176224493781d323a6062498d807d22cd00fe02f803b00c6012401f81df068900fe02f803b02a20b14024801303820bfc01f82b30a36454c03181d3237a32f403ec2f5148d00fe9098055068a193c45d88991b3e053401f405583be018a01dc05f00c6012403e814f06260bbc01d81df230d00ee177801303820bfc02f806319d60b1401d87cf112e0bd438580f901be291c02a407d80be018c024807f00fa02348c88ceb058a224444b91f1013e4564864812f05ea0cda04fd26f00c609740e991c4811b017c03181df009101f615b805f00fe004c0e080630092077c0e9807d23760bd417e8a4722a101fe87d82b7220101f615b8665055e462c8dd86d52635017e0328038809300e4032811a8073001402f801f009200c4009800d0af6030404780a7197200e403e807e8073003401c4087817e020e1508128809300ac04080490c1e016c85390a3060a425a024c013001a00ac02f857b010639f4024800d005600e61ae83510071020e01584830dd604dc22e801302fa040c3098026810300140408209009501de04e8076810307049d085b680ff494c06d407781020232022c04502f901b633c80bd00020f0c437851f02e5019e25a8e2280a300f4023811e808b02cc098402f805e011484c82b9214501161758307212d00be79b8f3505623cca015c09f000900a606a81468043004c37386f9100d0006028802f01fa0374010802b00520d4400080bd00da00ce3758004805730740464029800200a43a6811f017a1194150802100a200bc08780fd0c5a05f40158103008900ae6878627038500a63578051000200a403f830a8053040c05e80dd0052031c17c80e1052100a635780dd0ec6040c8cc802925b2113a014c6af00a2000407383fb0fa600cc0024021800202e43a4823d0786465c008813f00a200bc05e810f01ba00a40ad80f5063a00ac09086e90dda0e84010844a805702f40879197005203d40818ced01fa01440178317000202e43a48713047a0374036866d1a9a13ec01586f3061500a600080b90e921c5c389823d0786465c028802f017a040c06e81730052042c336877309f6019c0458e9d018500a605c8749047a0f0c8cb8011027e040c05e86e90dda0e84043837500520c3c18d830a80a3014400080fd00ee0574008802f0d8a040c0118bc5171e30647078bdc80a302f400080fd00ee465c05c87170e26029406383c3027e1bcc1ca82df00a21dcc102802a80ef0294063802f000202f408180fd000a1bac37986ef00da01160748015088e04e493288dd008a01ae5e28c0718322f746318d7705ad01160828bc513063062017c0050026031c08040018d5e0002015c13f017a0cec0154001800a036405280c701ba1d943ae80bd021e020c000802f228e02d48cb81bb09120aa428180af01ea050a000c0dd0eca0a9408180830eba396c05d80a5018e1c5c3898709017a043c07e808925ee0044062938102ae011405180010c3e036c096806b056a35f417481c9039e03a400a8bcb02822eca035c0c50e0e0d74054400180ee040c06280bd021e03f406e810b089e18ec8cc806b03ee0004435872301520b3c862906f0336410a054c2cf2125028e05480a302ae004497b82c913b2033c085844f03be19741f28706819f187c27382bb01b603b2022c103018a1c5c05e8723227636d484385a902564c3c17d80e71ac21ddc27682ed06ba423c846905f2066424c84a86450089020e06880dd0eca0a940be80dd0eca089c119822f01c60294063875d0e2e1c4c05e810f01fa04fc8cb83c32622020c3ba87070cba042a05dc0a5018e03743b280bb037607a422740bb81ba1d743b2810301760a9438480fd000a00540be80ad188630645e28aa917b902ee06c80048043022c01040a58202001203fc6f3000901568ad831322990116331868f21b20152021d0f121e60adc877402b811616a2007c0d5015602740218063027600ac04f80ef09ba030406b85a908ba117c23a8045001e100402c81330141018615381b100fd011606a806306b61a0c08b886d21b60ce4018402b81de1e4426e80d5018224dc07f87010176035c04e809f00c20114031802b0b52010e05280cf1e1e010c77a40cf84ea0c7c77940a59c8a390c1898e3c8057) (q (ReplayFast.packedGroup 5 0x3e008802b0002145c017800f009612d402c800d073e046401480c5000a0e7c08c86fb002e019483c400f801a310c01580590112003c00c828f002a43441d4888b00ce25e40028071001a000428b809d006e00ba00cc00d183100260008517005d000600680190b6e006c015800101622eaa000c001178a00946218059001232ac02483ad058d002625a805925022e3a000c161003a09240628025053e455400080210009000673d838f20fe1c9439a873b210241f483c80330002027404a8265076e008c0048182803b083c00e4025850e0a3400ec005178a2f74084804e8037006c00cc03b038200140128077007200740b580310df6007c05c80350032046a012c01d0df600e4015801f00ee0be4005802d0172465c013806506a20d741318321035d007601c80fb00ee00445c78025003a002c8cb8503189a0d440868bf306ba056c0798042807300ac0028c4317560be41f686fb1d22499446e8c19178a260c52d835d00e62f7201bc02d006e1bec01c8063020e0fc4029403b8056001437d8041016203943628b8f178a310c5d5828d070e025c0cc80488003000401e40398002018201bc0010075009600080bd004900ce00080468063000409e402f8002023a016c00100a1006e000801a8057000401840298002015a013c0010059008e0008122803f000404c40198002413a00bc001054d003e05e809a80130edc0a28714800f001c0148008800f02140078017262601d40034017800202f400b8062801f00040348051001d002605e8001132600e400c803701ee1a9c06980270011006600083c30011005e04983c100c1001e00081b1054e005a001c0010192035400681bb00a200e2000c001000600ac03c8007001a3132001c01300060154026817d003e006401c401f803e000c019805e800702f4052808b0aa601340be869f00561a9434d803f00f202040e080030096177c8cb80b90a061c4c3d986230e12045422b80f1125a25e41868496800700fc052804d02fa1a7c00f816f000a008c001802f016e01ea011c08d0dde01aa001c6a500aa00ac026817d232e02e438981bd0e92000c011880300dd00fe35280a5009a05f400c803e80ab01340be806d014a01340be801f00aa19fc8c4919d0a0500be02d805d131d007e152801f009a05f200fc01f014a049c5768039003f02f4008829b0542007c05a9147017e4d3c075807f005600ba00fc02b000a08f42414007803e001c3a8804d054a02e40be4007810e007c34d86a5009a02940458005000e11740414007817a00ac09a86c5000d021e275803f0149007e002801f010e22e493d867f023d021e015804d003e) (ReplayFast.packedGroup 1 0x428b80130012000c007817c80070014005807d001e000c0228006801700340078b8f005601f4006801f0016310c5e28bf3189a12d404b85b90225)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36454 : (runProg 6 (evenMask 217) (s36454,get4 s36454 0) p36454).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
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
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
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
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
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
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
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
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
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
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4347 := (m.poolC true [21, 42] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [53] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6107 := (m.poolC false [6, 10] [60] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [12] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [12] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6245 := (m.poolC false [10, 23] [12] 0 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6247 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [12] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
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
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 58] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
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
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  intro h7 h8 h12 h60 h64 h72 h76 h80 h84 h98 h103 h127
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36454 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3158,Z6983,(R u1 Z3 1)⟩,⟨(R u29 Z1062 29),(R (R (R Z4109 u12 12) u60 60) u76 76),(R Z7691 u98 98),(R u29 Z1062 29)⟩,⟨Z1811,(R (R Z4996 u12 12) u76 76),Z1811,Z1811⟩,⟨(R u80 Z2476 80),Z5809,(R u80 Z2476 80),(R u80 Z2476 80)⟩⟩,⟨⟨(R u65 Z221 65),Z3456,(R Z7114 u7 7),(R u65 Z221 65)⟩,⟨Z1205,Z4336,Z1205,Z1205⟩,⟨(R Z1972 u98 98),(R Z5135 u60 60),(R Z1972 u98 98),(R Z1972 u98 98)⟩,⟨(R u113 Z2614 113),(R Z6134 u7 7),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z502,Z3651,Z7258,Z502⟩,⟨Z1370,Z4556,Z1370,Z1370⟩,⟨Z2165,Z5303,Z2165,Z2165⟩,⟨Z2783,Z6579,Z2783,Z2783⟩⟩,⟨⟨(R u80 (R Z826 u76 76) 80),Z3830,Z7509,(R u80 (R Z826 u76 76) 80)⟩,⟨(R u29 Z1505 29),(R (R Z4911 u12 12) u76 76),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2297 45),Z5579,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z2967 u60 60),(R Z6844 u98 98),(R Z2967 u60 60),(R Z2967 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u64 Z3278 64),Z7024,(R u65 Z28 65)⟩,⟨Z1118,Z4148,(R Z7743 u98 98),Z1118⟩,⟨Z1828,(R (R Z5014 u12 12) u76 76),Z1828,Z1828⟩,⟨(R u113 Z2509 113),Z5864,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z281,Z3503,(R (R Z7134 u7 7) u98 98),Z281⟩,⟨(R u84 Z1240 84),Z4404,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨(R Z2003 u7 7),Z5181,(R Z2003 u7 7),(R Z2003 u7 7)⟩,⟨Z2665,Z6242,Z2665,Z2665⟩⟩,⟨⟨Z550,Z3710,Z7324,Z550⟩,⟨Z1405,(R Z4611 u60 60),Z1405,Z1405⟩,⟨Z2209,Z5448,Z2209,Z2209⟩,⟨(R Z2836 u103 103),(R Z6721 u98 98),(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨Z908,Z3876,Z7544,Z908⟩,⟨Z1552,(R (R (R Z4929 u12 12) u76 76) u103 103),Z1552,Z1552⟩,⟨(R u109 Z2321 109),Z5643,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2990,Z6869,Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R Z7064 u7 7),(R u65 Z62 65)⟩,⟨Z1144,(R Z4180 u60 60),Z7779,Z1144⟩,⟨Z1854,(R (R (R Z5032 u12 12) u76 76) u103 103),Z1854,Z1854⟩,⟨(R u49 Z2525 49),Z5998,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z3570,(R Z7158 u7 7),(R (R Z348 u72 72) u103 103)⟩,⟨Z1318,(R Z4483 u103 103),Z1318,Z1318⟩,⟨(R u8 Z2049 8),Z5235,(R u8 Z2049 8),(R u8 Z2049 8)⟩,⟨(R u113 Z2726 113),Z6382,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z3735,Z7341,(R u109 (R u93 Z663 93) 109)⟩,⟨Z1443,(R Z4662 u60 60),Z1443,Z1443⟩,⟨Z2232,Z5476,Z2232,Z2232⟩,⟨(R u64 Z2858 64),Z6751,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u84 Z969 84),(R (R Z4067 u12 12) u76 76),(R Z7594 u98 98),(R u84 Z969 84)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R (R Z4961 u12 12) u76 76),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R u109 Z2356 109),(R Z5717 u103 103),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3028,Z6903,Z3028,Z3028⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3392,(R (R Z7097 u7 7) u98 98),(R u65 Z118 65)⟩,⟨Z1181,Z4227,Z1181,Z1181⟩,⟨(R Z1920 u103 103),(R (R Z5052 u12 12) u76 76),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u49 Z2576 49),Z6070,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3616,Z7215,(R u65 Z434 65)⟩,⟨Z1347,Z4527,Z1347,Z1347⟩,⟨(R u109 Z2116 109),Z5262,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2764,Z6486,Z2764,Z2764⟩⟩,⟨⟨Z724,Z3787,Z7371,Z724⟩,⟨(R u93 Z1484 93),Z4703,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5533,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R Z2890 u128 128),(R Z6808 u98 98),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u84 Z1028 84),(R (R (R Z4090 u12 12) u76 76) u103 103),(R Z7644 u98 98),(R u84 Z1028 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4979 u12 12) u76 76),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u45 Z2395 45),(R Z5747 u60 60),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3082,Z6954,Z3082,Z3082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z3205 u125 125) u128 128),(R Z6993 u98 98),(R u1 Z10 1)⟩,⟨(R u93 Z1082 93),(R (R Z4114 u12 12) u76 76),Z7706,(R u93 Z1082 93)⟩,⟨Z1815,(R (R Z5000 u12 12) u76 76),Z1815,Z1815⟩,⟨(R u49 Z2491 49),(R Z5824 u103 103),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3463,(R Z7120 u7 7),(R u65 Z233 65)⟩,⟨(R u8 Z1215 8),Z4356,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1976 u98 98),(R Z5145 u60 60),(R Z1976 u98 98),(R Z1976 u98 98)⟩,⟨Z2626,(R Z6142 u7 7),Z2626,Z2626⟩⟩,⟨⟨(R Z506 u76 76),Z3675,Z7307,(R Z506 u76 76)⟩,⟨Z1383,Z4575,Z1383,Z1383⟩,⟨Z2178,(R Z5310 u60 60),Z2178,Z2178⟩,⟨Z2787,Z6606,Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3847,(R Z7523 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1509 29),(R (R Z4915 u12 12) u76 76),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2303 45),Z5604,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z2975,Z6850,Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u64 (R (R Z3286 u60 60) u63 63) 64),(R Z7041 u7 7),(R u65 Z32 65)⟩,⟨Z1125,Z4156,(R Z7748 u98 98),Z1125⟩,⟨Z1832,(R (R (R Z5018 u12 12) u60 60) u76 76),Z1832,Z1832⟩,⟨(R u113 Z2513 113),Z5907,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z291,Z3528,(R Z7140 u7 7),Z291⟩,⟨Z1254,Z4432,Z1254,Z1254⟩,⟨Z2033,(R Z5187 u60 60),Z2033,Z2033⟩,⟨(R u84 Z2670 84),Z6250,(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z559 u76 76),Z3718,Z7328,(R Z559 u76 76)⟩,⟨Z1409,(R Z4623 u103 103),Z1409,Z1409⟩,⟨Z2213,Z5454,Z2213,Z2213⟩,⟨(R u64 Z2845 64),Z6726,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u84 Z923 84),Z3887,(R Z7568 u98 98),(R u84 Z923 84)⟩,⟨(R u29 Z1556 29),(R (R Z4933 u12 12) u76 76),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R (R u109 Z2328 109) u125 125),(R Z5660 u60 60),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨Z2994,(R Z6884 u7 7),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3337,(R Z7083 u7 7),(R u65 Z67 65)⟩,⟨Z1148,Z4195,Z7800,Z1148⟩,⟨Z1864,(R (R Z5037 u12 12) u76 76),Z1864,Z1864⟩,⟨(R u49 Z2529 49),Z6014,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R Z352 u103 103),Z3581,Z7174,(R Z352 u103 103)⟩,⟨Z1323,Z4498,Z1323,Z1323⟩,⟨Z2068,Z5240,Z2068,Z2068⟩,⟨Z2749,Z6418,Z2749,Z2749⟩⟩,⟨⟨(R Z693 u16 16),Z3741,Z7346,(R Z693 u16 16)⟩,⟨(R u84 Z1450 84),Z4667,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨Z2237,Z5495,Z2237,Z2237⟩,⟨Z2867,Z6759,Z2867,Z2867⟩⟩,⟨⟨(R u84 Z1016 84),(R (R Z4075 u12 12) u76 76),Z7600,(R u84 Z1016 84)⟩,⟨(R Z1627 u16 16),(R (R Z4966 u12 12) u76 76),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u109 Z2360 109),(R Z5726 u103 103),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u127 Z3032 127),Z6908,(R u127 Z3032 127),(R u127 Z3032 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3399,(R Z7101 u7 7),(R u65 Z128 65)⟩,⟨Z1190,Z4239,Z1190,Z1190⟩,⟨Z1937,(R Z5070 u60 60),Z1937,Z1937⟩,⟨(R u49 Z2586 49),Z6086,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3620,Z7230,(R u65 Z447 65)⟩,⟨Z1354,Z4534,Z1354,Z1354⟩,⟨Z2133,Z5279,Z2133,Z2133⟩,⟨Z2771,Z6510,Z2771,Z2771⟩⟩,⟨⟨(R (R Z748 u7 7) u16 16),Z3797,Z7381,(R (R Z748 u7 7) u16 16)⟩,⟨(R u93 Z1489 93),Z4714,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨Z2271,(R Z5539 u60 60),Z2271,Z2271⟩,⟨(R u49 Z2895 49),Z6815,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u84 Z1032 84),(R (R Z4095 u12 12) u76 76),Z7653,(R u84 Z1032 84)⟩,⟨Z1734,(R (R (R Z4983 u12 12) u76 76) u103 103),Z1734,Z1734⟩,⟨(R u109 Z2412 109),(R Z5763 u103 103),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3092,Z6962,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u125 125),Z7002,(R u65 Z20 65)⟩,⟨Z1101,Z4124,(R Z7734 u98 98),Z1101⟩,⟨Z1820,(R (R Z5005 u12 12) u76 76),Z1820,Z1820⟩,⟨(R u49 Z2496 49),(R Z5830 u103 103),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z249 8),Z3488,(R Z7124 u7 7),(R u8 Z249 8)⟩,⟨(R Z1223 u20 20),Z4364,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨Z1983,Z5160,Z1983,Z1983⟩,⟨(R Z2651 u20 20),(R Z6162 u7 7),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z510,Z3682,Z7311,Z510⟩,⟨Z1393,Z4584,Z1393,Z1393⟩,⟨(R Z2186 u98 98),Z5425,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2809 u63 63),Z6634,(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3855,Z7532,(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1529 93),(R (R Z4919 u12 12) u76 76),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2310 45),Z5620,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2982,Z6857,Z2982,Z2982⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3318,(R Z7056 u7 7),(R u1 Z37 1)⟩,⟨Z1134,Z4164,(R Z7754 u98 98),Z1134⟩,⟨Z1836,(R (R Z5023 u12 12) u76 76),Z1836,Z1836⟩,⟨(R u113 Z2517 113),Z5962,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z295 u72 72),Z3538,(R Z7146 u7 7),(R Z295 u72 72)⟩,⟨(R u93 Z1281 93),Z4447,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2038,Z5215,Z2038,Z2038⟩,⟨(R u84 Z2674 84),Z6354,(R u84 Z2674 84),(R u84 Z2674 84)⟩⟩,⟨⟨(R Z563 u76 76),Z3724,(R Z7333 u98 98),(R Z563 u76 76)⟩,⟨Z1413,(R Z4636 u103 103),Z1413,Z1413⟩,⟨Z2218,Z5460,Z2218,Z2218⟩,⟨(R u64 Z2849 64),(R Z6737 u7 7),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z934,(R (R Z4051 u12 12) u76 76),Z7576,Z934⟩,⟨(R u93 Z1580 93),(R (R Z4953 u12 12) u76 76),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u45 Z2332 45),(R (R Z5684 u60 60) u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z2998,(R Z6889 u7 7),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3352,(R Z7087 u7 7),(R u1 Z91 1)⟩,⟨(R Z1171 u7 7),Z4210,(R Z1171 u7 7),(R Z1171 u7 7)⟩,⟨(R Z1868 u98 98),(R (R Z5042 u12 12) u76 76),(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨(R u113 Z2549 113),Z6034,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3586,(R Z7178 u98 98),(R u8 Z372 8)⟩,⟨Z1332,Z4506,Z1332,Z1332⟩,⟨(R (R Z2079 u72 72) u103 103),(R Z5244 u60 60),(R (R Z2079 u72 72) u103 103),(R (R Z2079 u72 72) u103 103)⟩,⟨Z2755,(R Z6454 u98 98),Z2755,Z2755⟩⟩,⟨⟨(R u80 Z708 80),Z3760,(R Z7355 u98 98),(R u80 Z708 80)⟩,⟨(R Z1462 u76 76),(R Z4683 u60 60),(R Z1462 u76 76),(R Z1462 u76 76)⟩,⟨Z2241,Z5501,Z2241,Z2241⟩,⟨Z2873,Z6771,Z2873,Z2873⟩⟩,⟨⟨(R u84 Z1020 84),(R (R Z4079 u12 12) u76 76),Z7607,(R u84 Z1020 84)⟩,⟨(R u80 Z1646 80),(R (R Z4970 u12 12) u76 76),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u109 Z2364 109),(R Z5730 u103 103),(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u127 Z3037 127),Z6912,(R u127 Z3037 127),(R u127 Z3037 127)⟩⟩⟩,⟨⟨⟨Z141,Z3418,(R Z7105 u7 7),Z141⟩,⟨Z1196,Z4247,Z1196,Z1196⟩,⟨Z1946,Z5097,Z1946,Z1946⟩,⟨(R u49 Z2591 49),(R Z6107 u7 7),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z469,Z3637,Z7239,Z469⟩,⟨Z1358,Z4539,Z1358,Z1358⟩,⟨Z2150,(R Z5286 u103 103),Z2150,Z2150⟩,⟨Z2775,(R Z6538 u98 98),Z2775,Z2775⟩⟩,⟨⟨(R u80 Z759 80),Z3811,Z7501,(R u80 Z759 80)⟩,⟨(R u93 Z1494 93),(R Z4723 u60 60),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2280,(R Z5560 u103 103),Z2280,Z2280⟩,⟨(R u113 Z2928 113),Z6822,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u84 Z1036 84),(R (R Z4101 u12 12) u76 76),Z7661,(R u84 Z1036 84)⟩,⟨Z1765,(R (R Z4987 u12 12) u76 76),Z1765,Z1765⟩,⟨Z2435,Z5779,Z2435,Z2435⟩,⟨(R Z3099 u128 128),Z6971,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7011,(R u65 Z24 65)⟩,⟨Z1111,Z4143,(R Z7738 u98 98),Z1111⟩,⟨Z1824,(R (R (R Z5009 u12 12) u60 60) u76 76),Z1824,Z1824⟩,⟨(R u49 Z2505 49),Z5853,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z262 8),Z3495,(R (R Z7129 u7 7) u98 98),(R u8 Z262 8)⟩,⟨(R u84 Z1232 84),Z4379,(R u84 Z1232 84),(R u84 Z1232 84)⟩,⟨(R Z1999 u7 7),(R (R Z5169 u60 60) u103 103),(R Z1999 u7 7),(R Z1999 u7 7)⟩,⟨Z2659,(R Z6194 u98 98),Z2659,Z2659⟩⟩,⟨⟨Z531,Z3688,Z7315,Z531⟩,⟨Z1400,Z4599,Z1400,Z1400⟩,⟨Z2197,Z5436,Z2197,Z2197⟩,⟨Z2820,Z6714,Z2820,Z2820⟩⟩,⟨⟨Z901,Z3866,Z7540,Z901⟩,⟨(R u93 Z1533 93),(R (R Z4925 u12 12) u76 76),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2315 109),(R Z5627 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z2986,Z6863,Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3323,(R Z7060 u7 7),(R u1 Z42 1)⟩,⟨Z1139,Z4175,Z7772,Z1139⟩,⟨Z1850,(R (R Z5027 u12 12) u76 76),Z1850,Z1850⟩,⟨(R u113 Z2521 113),Z5982,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z299 u72 72),Z3547,(R Z7150 u7 7),(R Z299 u72 72)⟩,⟨(R u93 Z1293 93),Z4462,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u8 Z2043 8),Z5224,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u113 Z2713 113),Z6366,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z3729,Z7337,(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R Z4644 u103 103),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2225,Z5469,Z2225,Z2225⟩,⟨Z2853,(R Z6741 u7 7),Z2853,Z2853⟩⟩,⟨⟨(R Z960 u20 20),(R (R Z4056 u12 12) u76 76),(R Z7589 u98 98),(R Z960 u20 20)⟩,⟨(R u93 Z1590 93),(R (R Z4957 u12 12) u76 76),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2336 45),(R Z5702 u60 60),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R (R Z3020 u60 60) u63 63),(R Z6894 u7 7),(R (R Z3020 u60 60) u63 63),(R (R Z3020 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3361,(R Z7092 u7 7),(R u1 Z104 1)⟩,⟨Z1175,Z4219,Z1175,Z1175⟩,⟨(R u45 Z1873 45),(R (R Z5047 u12 12) u76 76),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2555 113),Z6054,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R u8 (R Z378 u7 7) 8) u16 16),Z3595,Z7184,(R (R u8 (R Z378 u7 7) 8) u16 16)⟩,⟨Z1343,Z4520,Z1343,Z1343⟩,⟨(R u45 Z2084 45),(R Z5255 u60 60),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2759,Z6470,Z2759,Z2759⟩⟩,⟨⟨(R u80 Z712 80),Z3764,Z7363,(R u80 Z712 80)⟩,⟨(R u29 Z1474 29),Z4696,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2247,Z5522,Z2247,Z2247⟩,⟨Z2882,Z6798,Z2882,Z2882⟩⟩,⟨⟨(R u84 Z1024 84),(R (R Z4084 u12 12) u76 76),Z7637,(R u84 Z1024 84)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4974 u12 12) u76 76),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u45 Z2383 45),Z5741,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨(R u127 Z3044 127),Z6946,(R u127 Z3044 127),(R u127 Z3044 127)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3451,(R Z7110 u7 7),(R u84 Z183 84)⟩,⟨Z1200,Z4329,Z1200,Z1200⟩,⟨Z1960,Z5121,Z1960,Z1960⟩,⟨(R u113 Z2604 113),(R Z6118 u7 7),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z483 u12 12),Z3644,(R Z7249 u98 98),(R Z483 u12 12)⟩,⟨Z1364,(R Z4544 u60 60),Z1364,Z1364⟩,⟨Z2157,Z5296,Z2157,Z2157⟩,⟨Z2779,(R Z6554 u98 98),Z2779,Z2779⟩⟩,⟨⟨(R u80 Z813 80),Z3821,Z7505,(R u80 Z813 80)⟩,⟨(R u29 Z1501 29),(R (R Z4907 u12 12) u76 76),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R Z2291 u76 76),Z5573,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R Z2942 u125 125),(R Z6840 u98 98),(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨(R u84 Z1040 84),(R (R Z4105 u12 12) u76 76),Z7679,(R u84 Z1040 84)⟩,⟨Z1786,(R (R Z4992 u12 12) u76 76),Z1786,Z1786⟩,⟨(R u80 Z2468 80),Z5797,(R u80 Z2468 80),(R u80 Z2468 80)⟩,⟨(R Z3104 u128 128),Z6975,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u64 Z3169 64),Z6986,(R u1 Z5 1)⟩,⟨(R u93 Z1070 93),(R (R (R Z4110 u12 12) u60 60) u76 76),Z7697,(R u93 Z1070 93)⟩,⟨(R Z1812 u103 103),(R (R Z4997 u12 12) u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u80 Z2479 80),(R Z5811 u60 60),(R u80 Z2479 80),(R u80 Z2479 80)⟩⟩,⟨⟨(R u65 Z226 65),Z3458,(R Z7115 u7 7),(R u65 Z226 65)⟩,⟨(R u8 Z1209 8),Z4343,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1973 u98 98),Z5136,(R Z1973 u98 98),(R Z1973 u98 98)⟩,⟨(R u113 Z2615 113),(R Z6137 u7 7),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z503,Z3671,Z7259,Z503⟩,⟨Z1374,(R Z4559 u103 103),Z1374,Z1374⟩,⟨Z2166,(R Z5304 u60 60),Z2166,Z2166⟩,⟨Z2784,Z6582,Z2784,Z2784⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),Z3833,Z7510,(R u80 (R Z827 u72 72) 80)⟩,⟨(R u29 Z1506 29),(R (R Z4912 u12 12) u76 76),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2299 45),(R Z5581 u60 60),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2969 u60 60),(R Z6845 u98 98),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u64 Z3279 64),Z7028,(R u65 Z29 65)⟩,⟨Z1119,Z4151,(R Z7744 u98 98),Z1119⟩,⟨Z1829,(R (R Z5015 u12 12) u76 76),Z1829,Z1829⟩,⟨(R u113 Z2510 113),(R Z5866 u60 60),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z282,Z3505,(R Z7137 u7 7),Z282⟩,⟨Z1242,Z4407,Z1242,Z1242⟩,⟨Z2030,Z5183,Z2030,Z2030⟩,⟨Z2666,Z6245,Z2666,Z2666⟩⟩,⟨⟨Z551,Z3712,Z7325,Z551⟩,⟨Z1406,(R Z4612 u60 60),Z1406,Z1406⟩,⟨Z2210,Z5449,Z2210,Z2210⟩,⟨Z2840,Z6722,Z2840,Z2840⟩⟩,⟨⟨(R u84 Z920 84),Z3878,Z7546,(R u84 Z920 84)⟩,⟨Z1553,(R (R Z4930 u12 12) u76 76),Z1553,Z1553⟩,⟨(R u109 Z2322 109),(R Z5647 u60 60),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z2991,Z6874,Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3331,(R Z7065 u7 7),(R u65 Z63 65)⟩,⟨Z1145,Z4182,Z7797,Z1145⟩,⟨Z1861,(R (R (R (R Z5033 u12 12) u60 60) u76 76) u103 103),Z1861,Z1861⟩,⟨(R u49 Z2526 49),Z6002,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z3572,(R Z7159 u7 7),(R (R Z349 u72 72) u103 103)⟩,⟨Z1319,Z4487,Z1319,Z1319⟩,⟨(R u8 Z2050 8),Z5236,(R u8 Z2050 8),(R u8 Z2050 8)⟩,⟨(R Z2731 u125 125),Z6402,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z3737,(R Z7343 u98 98),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u84 Z1444 84),(R Z4663 u60 60),(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨Z2233,(R Z5478 u60 60),Z2233,Z2233⟩,⟨Z2859,(R Z6754 u98 98),Z2859,Z2859⟩⟩,⟨⟨(R u84 Z970 84),(R (R Z4068 u12 12) u76 76),Z7597,(R u84 Z970 84)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R (R Z4962 u12 12) u76 76),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R u109 Z2357 109),Z5719,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3029,Z6904,Z3029,Z3029⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3393,(R Z7098 u7 7),(R u65 Z125 65)⟩,⟨Z1184,Z4231,Z1184,Z1184⟩,⟨Z1924,(R (R (R Z5054 u12 12) u60 60) u76 76),Z1924,Z1924⟩,⟨(R u49 Z2577 49),Z6074,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3617,Z7218,(R u65 Z440 65)⟩,⟨Z1349,Z4530,Z1349,Z1349⟩,⟨(R u109 Z2121 109),Z5263,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2768,(R Z6494 u98 98),Z2768,Z2768⟩⟩,⟨⟨(R (R Z745 u7 7) u16 16),Z3793,Z7372,(R (R Z745 u7 7) u16 16)⟩,⟨(R u93 Z1485 93),(R Z4710 u60 60),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2268 u12 12) u60 60),Z5536,(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R Z2891 u128 128),Z6809,(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u84 Z1029 84),(R (R (R Z4091 u12 12) u76 76) u103 103),(R Z7645 u98 98),(R u84 Z1029 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4980 u12 12) u76 76),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u45 Z2397 45),(R Z5750 u60 60),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3086,Z6956,Z3086,Z3086⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3206 u125 125) u128 128),(R Z6994 u98 98),(R u1 Z11 1)⟩,⟨(R u93 Z1083 93),(R (R Z4115 u12 12) u76 76),Z7707,(R u93 Z1083 93)⟩,⟨(R Z1817 u103 103),(R (R Z5002 u12 12) u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u49 Z2492 49),(R (R Z5825 u60 60) u103 103),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3464,(R Z7121 u7 7),(R u65 Z239 65)⟩,⟨Z1216,(R Z4358 u60 60),Z1216,Z1216⟩,⟨Z1978,Z5152,Z1978,Z1978⟩,⟨Z2628,(R Z6146 u7 7),Z2628,Z2628⟩⟩,⟨⟨(R Z507 u76 76),Z3677,Z7308,(R Z507 u76 76)⟩,⟨Z1384,Z4576,Z1384,Z1384⟩,⟨(R Z2183 u98 98),Z5420,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z2793,Z6610,Z2793,Z2793⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3850,(R Z7524 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1510 29),(R (R Z4916 u12 12) u76 76),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2304 45),(R Z5605 u60 60),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z2976,Z6851,Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u64 (R (R Z3287 u60 60) u63 63) 64),(R Z7045 u7 7),(R u65 Z34 65)⟩,⟨Z1127,(R Z4159 u103 103),(R Z7749 u98 98),Z1127⟩,⟨Z1833,(R (R Z5019 u12 12) u76 76),Z1833,Z1833⟩,⟨(R u113 Z2514 113),Z5935,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z292,Z3531,(R Z7141 u7 7),Z292⟩,⟨(R u29 Z1255 29),Z4435,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u8 Z2034 8),(R Z5190 u60 60),(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨Z2671,Z6274,Z2671,Z2671⟩⟩,⟨⟨(R Z560 u76 76),Z3719,Z7329,(R Z560 u76 76)⟩,⟨Z1410,(R Z4627 u103 103),Z1410,Z1410⟩,⟨Z2214,(R Z5456 u103 103),Z2214,Z2214⟩,⟨Z2846,(R Z6732 u7 7),Z2846,Z2846⟩⟩,⟨⟨(R u84 Z924 84),Z3888,Z7569,(R u84 Z924 84)⟩,⟨(R u29 Z1564 29),(R (R (R Z4934 u12 12) u60 60) u76 76),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2329,(R Z5681 u103 103),Z2329,Z2329⟩,⟨Z2995,(R Z6885 u7 7),Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3339,(R Z7084 u7 7),(R u65 Z69 65)⟩,⟨Z1149,Z4199,Z7803,Z1149⟩,⟨(R Z1865 u98 98),(R (R Z5038 u12 12) u76 76),(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨(R u49 Z2530 49),Z6018,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3582,Z7175,(R u8 Z365 8)⟩,⟨Z1327,Z4499,Z1327,Z1327⟩,⟨Z2070,Z5241,Z2070,Z2070⟩,⟨Z2750,Z6430,Z2750,Z2750⟩⟩,⟨⟨(R Z694 u16 16),Z3756,Z7347,(R Z694 u16 16)⟩,⟨Z1452,Z4668,Z1452,Z1452⟩,⟨Z2238,(R Z5496 u60 60),Z2238,Z2238⟩,⟨Z2869,Z6760,Z2869,Z2869⟩⟩,⟨⟨(R u84 Z1017 84),(R (R Z4076 u12 12) u76 76),Z7601,(R u84 Z1017 84)⟩,⟨(R u80 Z1638 80),(R (R Z4967 u12 12) u76 76),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u109 Z2361 109),(R Z5727 u103 103),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3033,Z6909,Z3033,Z3033⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3413,(R Z7102 u7 7),(R u65 Z129 65)⟩,⟨Z1191,(R Z4242 u60 60),Z1191,Z1191⟩,⟨Z1940,Z5092,Z1940,Z1940⟩,⟨(R u49 Z2588 49),Z6090,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z452 65),Z3632,Z7231,(R u65 Z452 65)⟩,⟨Z1355,Z4535,Z1355,Z1355⟩,⟨Z2136,Z5280,Z2136,Z2136⟩,⟨Z2772,Z6522,Z2772,Z2772⟩⟩,⟨⟨(R u80 Z755 80),Z3799,Z7489,(R u80 Z755 80)⟩,⟨(R u93 Z1490 93),Z4715,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2273,(R Z5548 u60 60),Z2273,Z2273⟩,⟨Z2916,(R Z6819 u98 98),Z2916,Z2916⟩⟩,⟨⟨(R u84 Z1033 84),(R (R Z4096 u12 12) u76 76),Z7654,(R u84 Z1033 84)⟩,⟨Z1735,(R (R Z4984 u12 12) u76 76),Z1735,Z1735⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z5764 u103 103),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,⟨Z3093,Z6964,Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z3254 127),Z7003,(R u65 Z21 65)⟩,⟨Z1105,Z4130,(R Z7735 u98 98),Z1105⟩,⟨Z1821,(R (R Z5006 u12 12) u76 76),Z1821,Z1821⟩,⟨(R u49 Z2497 49),(R (R Z5832 u60 60) u103 103),(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u8 Z251 8),Z3489,(R Z7125 u7 7),(R u8 Z251 8)⟩,⟨(R u84 Z1228 84),Z4371,(R u84 Z1228 84),(R u84 Z1228 84)⟩,⟨Z1989,Z5161,Z1989,Z1989⟩,⟨(R (R Z2652 u20 20) u60 60),Z6170,(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R Z511 u76 76),Z3683,Z7312,(R Z511 u76 76)⟩,⟨Z1394,(R Z4591 u103 103),Z1394,Z1394⟩,⟨(R Z2187 u98 98),Z5426,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R u127 Z2815 127),Z6654,(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3856,Z7533,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1530 93),(R (R Z4922 u12 12) u76 76),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u45 Z2312 45),Z5621,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2983,Z6858,Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3319,(R Z7057 u7 7),(R u1 Z38 1)⟩,⟨Z1135,Z4167,Z7769,Z1135⟩,⟨Z1837,(R (R Z5024 u12 12) u76 76),Z1837,Z1837⟩,⟨(R u113 Z2518 113),Z5966,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z296 u72 72),Z3540,(R Z7147 u7 7),(R Z296 u72 72)⟩,⟨(R u93 Z1286 93),Z4451,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u8 Z2039 8),Z5216,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨Z2675,Z6355,Z2675,Z2675⟩⟩,⟨⟨Z564,Z3725,Z7334,Z564⟩,⟨Z1414,(R (R Z4639 u60 60) u103 103),Z1414,Z1414⟩,⟨Z2220,(R Z5461 u60 60),Z2220,Z2220⟩,⟨Z2850,(R (R Z6738 u7 7) u98 98),Z2850,Z2850⟩⟩,⟨⟨Z936,(R (R Z4052 u12 12) u76 76),(R Z7578 u98 98),Z936⟩,⟨(R u93 Z1581 93),(R (R Z4954 u12 12) u76 76),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u45 Z2333 45),(R Z5695 u60 60),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z2999,(R (R Z6891 u7 7) u98 98),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3355,(R Z7088 u7 7),(R u1 Z92 1)⟩,⟨(R Z1172 u7 7),Z4211,(R Z1172 u7 7),(R Z1172 u7 7)⟩,⟨Z1869,(R (R Z5043 u12 12) u76 76),Z1869,Z1869⟩,⟨(R u113 Z2550 113),Z6038,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R u8 (R Z374 u7 7) 8) u16 16),Z3589,Z7180,(R (R u8 (R Z374 u7 7) 8) u16 16)⟩,⟨Z1335,Z4507,Z1335,Z1335⟩,⟨(R (R Z2080 u72 72) u103 103),Z5245,(R (R Z2080 u72 72) u103 103),(R (R Z2080 u72 72) u103 103)⟩,⟨Z2756,Z6458,Z2756,Z2756⟩⟩,⟨⟨(R u80 Z709 80),Z3761,(R Z7356 u98 98),(R u80 Z709 80)⟩,⟨(R u29 Z1468 29),(R Z4684 u60 60),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨Z2242,(R Z5503 u60 60),Z2242,Z2242⟩,⟨Z2876,Z6793,Z2876,Z2876⟩⟩,⟨⟨(R u84 Z1021 84),(R (R Z4080 u12 12) u76 76),Z7612,(R u84 Z1021 84)⟩,⟨(R u80 Z1649 80),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2365 109),(R Z5735 u60 60),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u127 Z3038 127),Z6919,(R u127 Z3038 127),(R u127 Z3038 127)⟩⟩⟩,⟨⟨⟨(R u8 Z148 8),Z3422,(R Z7107 u7 7),(R u8 Z148 8)⟩,⟨Z1197,Z4319,Z1197,Z1197⟩,⟨Z1948,(R Z5099 u60 60),Z1948,Z1948⟩,⟨Z2600,(R Z6113 u7 7),Z2600,Z2600⟩⟩,⟨⟨Z478,Z3639,Z7242,Z478⟩,⟨Z1359,Z4540,Z1359,Z1359⟩,⟨Z2151,(R Z5287 u103 103),Z2151,Z2151⟩,⟨Z2776,(R Z6542 u98 98),Z2776,Z2776⟩⟩,⟨⟨Z776,Z3813,(R Z7502 u98 98),Z776⟩,⟨(R u93 Z1496 93),(R Z4724 u60 60),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2282,(R Z5561 u103 103),Z2282,Z2282⟩,⟨(R u113 Z2933 113),Z6823,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u84 Z1037 84),(R (R Z4102 u12 12) u76 76),Z7664,(R u84 Z1037 84)⟩,⟨Z1770,(R (R (R Z4988 u12 12) u60 60) u76 76),Z1770,Z1770⟩,⟨(R u64 Z2452 64),(R Z5790 u103 103),(R u64 Z2452 64),(R u64 Z2452 64)⟩,⟨(R Z3100 u128 128),(R Z6972 u98 98),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7016,(R u65 Z25 65)⟩,⟨Z1114,Z4144,(R Z7739 u98 98),Z1114⟩,⟨Z1825,(R (R Z5010 u12 12) u76 76),Z1825,Z1825⟩,⟨(R u113 Z2506 113),(R Z5854 u60 60),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z263 8),Z3496,(R (R Z7130 u7 7) u98 98),(R u8 Z263 8)⟩,⟨(R u84 Z1234 84),Z4384,(R u84 Z1234 84),(R u84 Z1234 84)⟩,⟨(R Z2000 u7 7),Z5173,(R Z2000 u7 7),(R Z2000 u7 7)⟩,⟨(R u84 Z2661 84),Z6202,(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨(R Z533 u12 12),Z3691,Z7320,(R Z533 u12 12)⟩,⟨Z1401,Z4603,Z1401,Z1401⟩,⟨Z2198,Z5437,Z2198,Z2198⟩,⟨(R u127 Z2822 127),Z6715,(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨(R Z905 u20 20),Z3868,Z7541,(R Z905 u20 20)⟩,⟨(R u93 Z1534 93),(R (R Z4926 u12 12) u76 76),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2317 109),(R Z5628 u103 103),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z2987,Z6864,Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3324,(R Z7061 u7 7),(R u1 Z43 1)⟩,⟨Z1140,Z4176,Z7773,Z1140⟩,⟨Z1851,(R (R (R Z5029 u12 12) u76 76) u103 103),Z1851,Z1851⟩,⟨Z2522,Z5986,Z2522,Z2522⟩⟩,⟨⟨Z340,Z3563,(R Z7152 u7 7),Z340⟩,⟨(R u93 Z1299 93),Z4470,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2044,Z5226,Z2044,Z2044⟩,⟨(R u113 Z2714 113),Z6369,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z3730,Z7338,(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),Z4651,(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2229,(R Z5470 u60 60),Z2229,Z2229⟩,⟨(R u64 Z2854 64),(R Z6743 u7 7),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨Z962,(R (R Z4062 u12 12) u76 76),(R Z7590 u98 98),Z962⟩,⟨(R u93 Z1591 93),(R (R (R Z4958 u12 12) u76 76) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2337 45),(R Z5705 u60 60),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R (R Z3021 u60 60) u63 63),(R Z6895 u7 7),(R (R Z3021 u60 60) u63 63),(R (R Z3021 u60 60) u63 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3366,(R Z7093 u7 7),(R u65 Z115 65)⟩,⟨Z1178,Z4220,Z1178,Z1178⟩,⟨(R u45 Z1885 45),(R (R (R Z5048 u12 12) u60 60) u76 76),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u113 Z2557 113),Z6058,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3613,Z7186,(R (R u8 Z379 8) u16 16)⟩,⟨Z1344,(R Z4522 u103 103),Z1344,Z1344⟩,⟨(R u45 Z2096 45),Z5256,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z2760,Z6474,Z2760,Z2760⟩⟩,⟨⟨(R u80 Z713 80),Z3765,Z7364,(R u80 Z713 80)⟩,⟨(R u29 Z1475 29),(R Z4698 u60 60),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2253,Z5527,Z2253,Z2253⟩,⟨Z2885,Z6799,Z2885,Z2885⟩⟩,⟨⟨(R u84 Z1025 84),(R (R Z4086 u12 12) u76 76),Z7638,(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z4975 u12 12) u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u45 Z2384 45),Z5743,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3049,Z6947,Z3049,Z3049⟩⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3452,(R Z7111 u7 7),(R (R Z189 u72 72) u76 76)⟩,⟨Z1201,Z4330,Z1201,Z1201⟩,⟨Z1965,Z5122,Z1965,Z1965⟩,⟨(R u113 Z2605 113),(R Z6122 u7 7),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z491,Z3645,(R Z7250 u98 98),Z491⟩,⟨Z1367,Z4546,Z1367,Z1367⟩,⟨Z2158,Z5299,Z2158,Z2158⟩,⟨Z2780,Z6570,Z2780,Z2780⟩⟩,⟨⟨(R u80 Z819 80),Z3823,Z7506,(R u80 Z819 80)⟩,⟨(R u29 Z1502 29),(R (R Z4908 u12 12) u76 76),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R Z2292 u76 76),(R Z5574 u60 60),(R Z2292 u76 76),(R Z2292 u76 76)⟩,⟨Z2946,(R Z6841 u98 98),Z2946,Z2946⟩⟩,⟨⟨(R u84 Z1041 84),(R (R Z4106 u12 12) u76 76),(R Z7688 u98 98),(R u84 Z1041 84)⟩,⟨Z1788,(R (R Z4993 u12 12) u76 76),Z1788,Z1788⟩,⟨(R u80 Z2470 80),(R Z5804 u60 60),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6976,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3183,Z6987,(R u1 Z8 1)⟩,⟨(R u93 Z1076 93),(R (R (R Z4111 u12 12) u60 60) u76 76),Z7698,(R u93 Z1076 93)⟩,⟨(R Z1813 u103 103),(R (R Z4998 u12 12) u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R Z2482 u128 128),(R Z5814 u60 60),(R Z2482 u128 128),(R Z2482 u128 128)⟩⟩,⟨⟨(R u65 Z227 65),Z3460,(R Z7116 u7 7),(R u65 Z227 65)⟩,⟨Z1210,Z4347,Z1210,Z1210⟩,⟨Z1974,Z5142,Z1974,Z1974⟩,⟨(R u113 Z2616 113),(R Z6138 u7 7),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z504,Z3672,Z7267,Z504⟩,⟨Z1380,(R Z4560 u103 103),Z1380,Z1380⟩,⟨Z2174,Z5305,Z2174,Z2174⟩,⟨Z2785,Z6586,Z2785,Z2785⟩⟩,⟨⟨(R u80 (R (R Z828 u72 72) u76 76) 80),Z3835,Z7514,(R u80 (R (R Z828 u72 72) u76 76) 80)⟩,⟨(R u29 Z1507 29),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2300 45),(R Z5584 u60 60),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z2972 u60 60),Z6848,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u64 Z3280 64),(R Z7039 u7 7),(R u65 Z30 65)⟩,⟨Z1121,Z4152,(R Z7745 u98 98),Z1121⟩,⟨Z1830,(R (R Z5016 u12 12) u76 76),Z1830,Z1830⟩,⟨(R u113 Z2511 113),(R Z5869 u60 60),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z283,Z3506,(R Z7138 u7 7),Z283⟩,⟨(R u84 Z1245 84),Z4415,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨Z2031,(R Z5184 u60 60),Z2031,Z2031⟩,⟨(R u84 Z2667 84),Z6246,(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z556,Z3715,Z7326,Z556⟩,⟨Z1407,Z4615,Z1407,Z1407⟩,⟨Z2211,Z5450,Z2211,Z2211⟩,⟨(R u64 Z2842 64),Z6724,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u84 Z921 84),Z3879,Z7553,(R u84 Z921 84)⟩,⟨(R u29 Z1554 29),(R (R Z4931 u12 12) u76 76),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2324 109),(R Z5650 u60 60),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z2992,Z6875,Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3333,(R Z7066 u7 7),(R u65 Z64 65)⟩,⟨Z1146,Z4183,Z7798,Z1146⟩,⟨Z1862,(R (R (R Z5034 u12 12) u76 76) u103 103),Z1862,Z1862⟩,⟨(R u49 Z2527 49),Z6006,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z3575,(R Z7160 u7 7),(R (R Z350 u72 72) u103 103)⟩,⟨Z1321,Z4491,Z1321,Z1321⟩,⟨Z2051,Z5238,Z2051,Z2051⟩,⟨Z2734,Z6406,Z2734,Z2734⟩⟩,⟨⟨Z671,Z3738,Z7344,Z671⟩,⟨Z1446,(R Z4664 u60 60),Z1446,Z1446⟩,⟨Z2235,(R Z5482 u103 103),Z2235,Z2235⟩,⟨(R u64 Z2860 64),Z6755,(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u84 Z971 84),(R (R Z4070 u12 12) u76 76),Z7598,(R u84 Z971 84)⟩,⟨Z1606,(R (R (R Z4963 u12 12) u60 60) u76 76),Z1606,Z1606⟩,⟨(R u109 Z2358 109),Z5720,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u127 Z3030 127),Z6905,(R u127 Z3030 127),(R u127 Z3030 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R Z7099 u7 7),(R u65 Z126 65)⟩,⟨Z1186,Z4234,Z1186,Z1186⟩,⟨Z1931,Z5060,Z1931,Z1931⟩,⟨(R u49 Z2578 49),Z6078,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3618,Z7227,(R u65 Z441 65)⟩,⟨Z1351,Z4531,Z1351,Z1351⟩,⟨(R u109 Z2122 109),(R Z5265 u60 60),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2769,Z6502,Z2769,Z2769⟩⟩,⟨⟨(R (R Z746 u7 7) u16 16),Z3794,Z7375,(R (R Z746 u7 7) u16 16)⟩,⟨(R u93 Z1486 93),(R Z4711 u60 60),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨Z2269,Z5537,Z2269,Z2269⟩,⟨(R Z2892 u128 128),Z6810,(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u84 Z1030 84),(R (R (R Z4092 u12 12) u76 76) u103 103),(R Z7646 u98 98),(R u84 Z1030 84)⟩,⟨Z1723,(R (R Z4981 u12 12) u76 76),Z1723,Z1723⟩,⟨(R u109 Z2409 109),(R Z5758 u60 60),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3087,Z6959,Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u125 125) u128 128),(R Z6995 u98 98),(R u1 Z18 1)⟩,⟨Z1091,(R (R Z4116 u12 12) u76 76),Z7712,Z1091⟩,⟨Z1818,(R (R Z5003 u12 12) u76 76),Z1818,Z1818⟩,⟨(R u49 Z2493 49),(R Z5828 u103 103),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z244,Z3465,(R Z7122 u7 7),Z244⟩,⟨(R u8 Z1217 8),(R Z4360 u60 60),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨Z1980,Z5158,Z1980,Z1980⟩,⟨(R Z2649 u60 60),(R Z6150 u7 7),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R Z508 u76 76),Z3679,Z7309,(R Z508 u76 76)⟩,⟨Z1386,(R Z4579 u60 60),Z1386,Z1386⟩,⟨(R Z2184 u98 98),Z5421,(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2797,Z6614,Z2797,Z2797⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3853,(R Z7525 u98 98),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1527 93),(R (R Z4917 u12 12) u76 76),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u45 Z2305 45),Z5613,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z2978,Z6853,Z2978,Z2978⟩⟩⟩,⟨⟨⟨Z35,(R u64 (R (R Z3289 u60 60) u63 63) 64),(R Z7054 u7 7),Z35⟩,⟨Z1131,(R Z4160 u103 103),(R Z7750 u98 98),Z1131⟩,⟨Z1834,(R (R (R Z5021 u12 12) u76 76) u103 103),Z1834,Z1834⟩,⟨(R u113 Z2515 113),Z5954,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z293,Z3533,(R Z7143 u7 7),Z293⟩,⟨(R u29 Z1266 29),(R Z4439 u103 103),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2035,Z5209,Z2035,Z2035⟩,⟨(R u84 Z2672 84),Z6350,(R u84 Z2672 84),(R u84 Z2672 84)⟩⟩,⟨⟨(R Z561 u76 76),Z3721,Z7330,(R Z561 u76 76)⟩,⟨Z1411,(R Z4631 u103 103),Z1411,Z1411⟩,⟨Z2215,Z5458,Z2215,Z2215⟩,⟨Z2847,(R Z6735 u7 7),Z2847,Z2847⟩⟩,⟨⟨Z926,Z3889,Z7570,Z926⟩,⟨(R u29 Z1565 29),(R (R Z4935 u12 12) u76 76),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u45 Z2330 45),(R Z5682 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z2996,(R Z6887 u7 7),Z2996,Z2996⟩⟩⟩,⟨⟨⟨Z88,Z3341,(R (R Z7085 u7 7) u98 98),Z88⟩,⟨Z1155,Z4203,Z7809,Z1155⟩,⟨(R Z1866 u98 98),(R (R (R Z5039 u12 12) u60 60) u76 76),(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨(R u49 Z2531 49),Z6022,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3583,Z7176,(R u8 Z366 8)⟩,⟨Z1329,(R Z4502 u60 60),Z1329,Z1329⟩,⟨Z2073,Z5242,Z2073,Z2073⟩,⟨Z2752,Z6449,Z2752,Z2752⟩⟩,⟨⟨(R Z695 u16 16),Z3758,(R Z7353 u98 98),(R Z695 u16 16)⟩,⟨(R u84 Z1454 84),Z4675,(R u84 Z1454 84),(R u84 Z1454 84)⟩,⟨Z2239,Z5499,Z2239,Z2239⟩,⟨Z2870,Z6766,Z2870,Z2870⟩⟩,⟨⟨(R u84 Z1018 84),(R (R Z4077 u12 12) u76 76),Z7602,(R u84 Z1018 84)⟩,⟨(R u80 Z1640 80),(R (R Z4968 u12 12) u76 76),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2362 109),(R Z5728 u103 103),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3034,Z6910,Z3034,Z3034⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3415,(R Z7103 u7 7),(R u65 Z130 65)⟩,⟨Z1193,(R Z4243 u60 60),Z1193,Z1193⟩,⟨Z1943,Z5093,Z1943,Z1943⟩,⟨(R u49 Z2589 49),(R Z6102 u7 7),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z455,Z3633,Z7233,Z455⟩,⟨Z1356,Z4536,Z1356,Z1356⟩,⟨Z2138,Z5281,Z2138,Z2138⟩,⟨Z2773,Z6526,Z2773,Z2773⟩⟩,⟨⟨(R u80 Z757 80),Z3800,Z7492,(R u80 Z757 80)⟩,⟨(R u93 Z1491 93),Z4716,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨Z2274,Z5553,Z2274,Z2274⟩,⟨(R u113 Z2921 113),Z6820,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u84 Z1034 84),(R (R Z4099 u12 12) u76 76),Z7658,(R u84 Z1034 84)⟩,⟨Z1736,(R (R Z4985 u12 12) u76 76),Z1736,Z1736⟩,⟨(R u109 Z2421 109),Z5770,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3094,Z6965,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 Z3255 127),Z7004,(R u65 Z22 65)⟩,⟨Z1107,Z4132,(R Z7736 u98 98),Z1107⟩,⟨Z1822,(R (R Z5007 u12 12) u76 76),Z1822,Z1822⟩,⟨(R u49 Z2500 49),(R (R Z5835 u60 60) u103 103),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨(R u8 Z260 8),Z3491,(R Z7126 u7 7),(R u8 Z260 8)⟩,⟨Z1229,Z4374,Z1229,Z1229⟩,⟨Z1994,(R Z5162 u60 60),Z1994,Z1994⟩,⟨(R (R Z2653 u20 20) u60 60),Z6182,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨Z512,Z3684,Z7313,Z512⟩,⟨Z1395,(R Z4592 u103 103),Z1395,Z1395⟩,⟨(R Z2188 u98 98),Z5427,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨Z2817,Z6674,Z2817,Z2817⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3857,Z7536,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1531 93),(R (R Z4923 u12 12) u76 76),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2313 109),(R Z5625 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2984,Z6859,Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3320,(R (R Z7058 u7 7) u98 98),(R u1 Z39 1)⟩,⟨Z1137,Z4171,Z7770,Z1137⟩,⟨Z1838,(R (R Z5025 u12 12) u76 76),Z1838,Z1838⟩,⟨(R u113 Z2519 113),Z5974,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z297 u72 72),Z3542,(R Z7148 u7 7),(R Z297 u72 72)⟩,⟨(R u93 Z1287 93),Z4455,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u8 Z2040 8),Z5217,(R u8 Z2040 8),(R u8 Z2040 8)⟩,⟨(R u49 Z2682 49),Z6358,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z618,Z3726,Z7335,Z618⟩,⟨(R (R Z1435 u20 20) u60 60),(R (R Z4640 u60 60) u103 103),(R (R Z1435 u20 20) u60 60),(R (R Z1435 u20 20) u60 60)⟩,⟨Z2223,Z5464,Z2223,Z2223⟩,⟨(R u64 Z2851 64),(R Z6739 u7 7),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z953,(R (R Z4054 u12 12) u76 76),Z7579,Z953⟩,⟨(R u93 Z1582 93),(R (R Z4955 u12 12) u76 76),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u45 Z2334 45),Z5698,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3015,(R Z6892 u7 7),Z3015,Z3015⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3357,(R Z7089 u7 7),(R u1 Z102 1)⟩,⟨(R Z1173 u7 7),Z4215,(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R Z1870 u98 98),(R (R (R Z5044 u12 12) u60 60) u76 76),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R u113 Z2552 113),Z6046,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R (R u8 (R Z375 u7 7) 8) u16 16),Z3591,Z7181,(R (R u8 (R Z375 u7 7) 8) u16 16)⟩,⟨Z1337,Z4516,Z1337,Z1337⟩,⟨(R (R Z2081 u72 72) u103 103),Z5252,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨Z2757,Z6462,Z2757,Z2757⟩⟩,⟨⟨(R u80 Z710 80),Z3762,(R Z7360 u98 98),(R u80 Z710 80)⟩,⟨(R u29 Z1470 29),Z4687,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨Z2243,(R Z5506 u60 60),Z2243,Z2243⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨(R u84 Z1022 84),(R (R Z4082 u12 12) u76 76),Z7615,(R u84 Z1022 84)⟩,⟨(R Z1654 u128 128),(R (R Z4972 u12 12) u76 76),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2381,Z5739,Z2381,Z2381⟩,⟨(R u127 Z3042 127),Z6920,(R u127 Z3042 127),(R u127 Z3042 127)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3427,(R (R Z7108 u7 7) u98 98),(R (R Z165 u12 12) u20 20)⟩,⟨Z1198,Z4326,Z1198,Z1198⟩,⟨Z1953,Z5109,Z1953,Z1953⟩,⟨(R u113 Z2602 113),(R Z6114 u7 7),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z480 u12 12),Z3641,Z7245,(R Z480 u12 12)⟩,⟨Z1360,(R Z4542 u60 60),Z1360,Z1360⟩,⟨Z2154,(R (R Z5289 u60 60) u103 103),Z2154,Z2154⟩,⟨Z2777,(R Z6546 u98 98),Z2777,Z2777⟩⟩,⟨⟨(R u80 Z806 80),Z3816,Z7503,(R u80 Z806 80)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z4904 u12 12) u76 76),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2285,(R (R Z5563 u60 60) u103 103),Z2285,Z2285⟩,⟨(R u113 Z2934 113),Z6830,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u84 Z1038 84),(R (R Z4103 u12 12) u76 76),Z7667,(R u84 Z1038 84)⟩,⟨Z1773,(R (R Z4989 u12 12) u76 76),Z1773,Z1773⟩,⟨(R Z2457 u16 16),(R Z5791 u103 103),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3101 u128 128),Z6973,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7017,(R u65 Z26 65)⟩,⟨Z1116,Z4146,(R Z7741 u98 98),Z1116⟩,⟨Z1826,(R (R Z5012 u12 12) u76 76),Z1826,Z1826⟩,⟨(R u113 Z2507 113),(R Z5857 u60 60),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z267,Z3498,(R (R Z7131 u7 7) u98 98),Z267⟩,⟨Z1236,Z4395,Z1236,Z1236⟩,⟨(R Z2001 u7 7),Z5176,(R Z2001 u7 7),(R Z2001 u7 7)⟩,⟨(R u84 Z2663 84),Z6210,(R u84 Z2663 84),(R u84 Z2663 84)⟩⟩,⟨⟨(R Z534 u12 12),Z3707,(R Z7322 u98 98),(R Z534 u12 12)⟩,⟨Z1402,Z4607,Z1402,Z1402⟩,⟨Z2199,Z5439,Z2199,Z2199⟩,⟨(R u127 Z2828 127),Z6718,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z906 u20 20),Z3873,Z7542,(R Z906 u20 20)⟩,⟨(R u93 Z1535 93),(R (R Z4927 u12 12) u76 76),(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2318 109),Z5634,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z2988,Z6865,Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3325,(R Z7062 u7 7),(R u1 Z44 1)⟩,⟨Z1142,(R Z4178 u60 60),Z7776,Z1142⟩,⟨Z1852,(R (R (R Z5030 u12 12) u76 76) u103 103),Z1852,Z1852⟩,⟨(R u49 Z2523 49),(R Z5990 u98 98),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z343,Z3564,(R Z7153 u7 7),Z343⟩,⟨Z1304,Z4471,Z1304,Z1304⟩,⟨(R u8 Z2045 8),Z5229,(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u113 Z2719 113),Z6370,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z3732,Z7339,(R u109 (R u93 Z654 93) 109)⟩,⟨Z1440,Z4655,Z1440,Z1440⟩,⟨Z2230,Z5471,Z2230,Z2230⟩,⟨(R u64 Z2855 64),(R Z6745 u7 7),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u84 Z967 84),(R (R Z4064 u12 12) u76 76),(R Z7591 u98 98),(R u84 Z967 84)⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z4959 u12 12) u76 76),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨(R u45 Z2338 45),(R Z5709 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3023 u60 60),(R Z6896 u7 7),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3373,(R Z7095 u7 7),(R u65 Z116 65)⟩,⟨Z1179,(R Z4223 u103 103),Z1179,Z1179⟩,⟨(R u109 Z1905 109),(R (R Z5049 u12 12) u76 76),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2574 u98 98),(R Z6062 u98 98),(R Z2574 u98 98),(R Z2574 u98 98)⟩⟩,⟨⟨Z406,Z3614,Z7203,Z406⟩,⟨Z1345,(R Z4523 u103 103),Z1345,Z1345⟩,⟨(R u109 Z2110 109),Z5258,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2762,Z6478,Z2762,Z2762⟩⟩,⟨⟨Z715,Z3767,Z7365,Z715⟩,⟨(R u29 Z1476 29),(R Z4699 u60 60),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R Z2263 u60 60),(R Z5529 u60 60),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨(R Z2887 u128 128),Z6802,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u84 Z1026 84),(R (R Z4087 u12 12) u76 76),Z7641,(R u84 Z1026 84)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z4976 u12 12) u60 60) u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u45 Z2386 45),(R Z5744 u60 60),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3080,Z6951,Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z194,Z3454,(R Z7112 u7 7),Z194⟩,⟨Z1203,Z4332,Z1203,Z1203⟩,⟨Z1966,Z5132,Z1966,Z1966⟩,⟨(R u113 Z2612 113),(R Z6126 u7 7),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z492,Z3647,(R Z7251 u98 98),Z492⟩,⟨Z1368,Z4547,Z1368,Z1368⟩,⟨Z2159,(R Z5300 u60 60),Z2159,Z2159⟩,⟨Z2781,Z6574,Z2781,Z2781⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),Z3826,Z7507,(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u29 Z1503 29),(R (R Z4909 u12 12) u76 76),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R Z2293 u76 76),Z5577,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨Z2953,(R Z6842 u98 98),Z2953,Z2953⟩⟩,⟨⟨Z1042,(R (R Z4107 u12 12) u76 76),(R Z7689 u98 98),Z1042⟩,⟨Z1789,(R (R (R Z4994 u12 12) u76 76) u103 103),Z1789,Z1789⟩,⟨Z2472,Z5807,Z2472,Z2472⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6977,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3202,(R Z6992 u98 98),(R u1 Z9 1)⟩,⟨(R u93 Z1077 93),(R (R (R Z4112 u12 12) u60 60) u76 76),Z7699,(R u93 Z1077 93)⟩,⟨(R Z1814 u103 103),(R (R (R Z4999 u12 12) u60 60) u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u49 Z2490 49),(R Z5823 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3462,(R Z7119 u7 7),(R u65 Z232 65)⟩,⟨(R u8 Z1211 8),Z4355,(R u8 Z1211 8),(R u8 Z1211 8)⟩,⟨(R Z1975 u98 98),Z5143,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨(R u113 Z2617 113),(R Z6139 u7 7),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z505,Z3674,Z7272,Z505⟩,⟨Z1381,Z4564,Z1381,Z1381⟩,⟨Z2175,(R Z5307 u60 60),Z2175,Z2175⟩,⟨Z2786,Z6602,Z2786,Z2786⟩⟩,⟨⟨(R u80 (R (R Z829 u72 72) u76 76) 80),Z3839,(R Z7522 u98 98),(R u80 (R (R Z829 u72 72) u76 76) 80)⟩,⟨(R u29 Z1508 29),(R (R Z4914 u12 12) u76 76),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2302 45),Z5602,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2973,Z6849,Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u64 Z3284 64),(R Z7040 u7 7),(R u65 Z31 65)⟩,⟨Z1124,Z4155,(R Z7746 u98 98),Z1124⟩,⟨Z1831,(R (R Z5017 u12 12) u76 76),Z1831,Z1831⟩,⟨(R u113 Z2512 113),(R Z5883 u7 7),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z290,Z3527,(R Z7139 u7 7),Z290⟩,⟨(R Z1251 u72 72),Z4423,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨Z2032,Z5185,Z2032,Z2032⟩,⟨(R u84 Z2669 84),Z6247,(R u84 Z2669 84),(R u84 Z2669 84)⟩⟩,⟨⟨Z557,Z3716,Z7327,Z557⟩,⟨Z1408,Z4616,Z1408,Z1408⟩,⟨Z2212,Z5452,Z2212,Z2212⟩,⟨Z2844,Z6725,Z2844,Z2844⟩⟩,⟨⟨(R u84 Z922 84),Z3881,Z7567,(R u84 Z922 84)⟩,⟨(R u29 Z1555 29),(R (R Z4932 u12 12) u76 76),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2326 109),Z5658,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z2993,Z6878,Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3335,(R Z7082 u7 7),(R u65 Z66 65)⟩,⟨Z1147,Z4184,Z7799,Z1147⟩,⟨Z1863,(R (R Z5036 u12 12) u76 76),Z1863,Z1863⟩,⟨(R u49 Z2528 49),Z6010,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z3578,(R Z7163 u7 7),(R (R Z351 u72 72) u103 103)⟩,⟨Z1322,Z4495,Z1322,Z1322⟩,⟨Z2067,(R Z5239 u103 103),Z2067,Z2067⟩,⟨Z2748,Z6414,Z2748,Z2748⟩⟩,⟨⟨(R Z692 u16 16),Z3739,Z7345,(R Z692 u16 16)⟩,⟨(R u84 Z1448 84),Z4666,(R u84 Z1448 84),(R u84 Z1448 84)⟩,⟨Z2236,(R (R Z5485 u60 60) u103 103),Z2236,Z2236⟩,⟨Z2863,Z6756,Z2863,Z2863⟩⟩,⟨⟨Z988,(R (R Z4074 u12 12) u76 76),Z7599,Z988⟩,⟨(R u64 Z1624 64),(R (R Z4964 u12 12) u76 76),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u109 Z2359 109),(R Z5722 u60 60),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u127 Z3031 127),(R Z6907 u98 98),(R u127 Z3031 127),(R u127 Z3031 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3397,(R Z7100 u7 7),(R u65 Z127 65)⟩,⟨Z1187,Z4235,Z1187,Z1187⟩,⟨Z1936,Z5067,Z1936,Z1936⟩,⟨(R u49 Z2579 49),Z6082,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3619,Z7229,(R u65 Z446 65)⟩,⟨Z1353,Z4532,Z1353,Z1353⟩,⟨(R u109 Z2128 109),Z5278,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2770,Z6506,Z2770,Z2770⟩⟩,⟨⟨(R Z747 u16 16),Z3795,Z7377,(R Z747 u16 16)⟩,⟨(R u93 Z1487 93),(R Z4712 u60 60),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2270,Z5538,Z2270,Z2270⟩,⟨Z2893,Z6811,Z2893,Z2893⟩⟩,⟨⟨(R u84 Z1031 84),(R (R Z4094 u12 12) u76 76),Z7652,(R u84 Z1031 84)⟩,⟨Z1733,(R (R Z4982 u12 12) u76 76),Z1733,Z1733⟩,⟨(R u127 (R u109 Z2411 109) 127),(R Z5762 u103 103),(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,⟨Z3088,(R Z6961 u98 98),Z3088,Z3088⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3208 u125 125) u128 128),(R Z6996 u98 98),(R u65 Z19 65)⟩,⟨Z1095,Z4123,(R Z7733 u98 98),Z1095⟩,⟨Z1819,(R (R (R Z5004 u12 12) u76 76) u103 103),Z1819,Z1819⟩,⟨(R u49 Z2494 49),(R (R Z5829 u60 60) u103 103),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z247,Z3467,(R Z7123 u7 7),Z247⟩,⟨(R u8 Z1221 8),Z4362,(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z1982,Z5159,Z1982,Z1982⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6154 u7 7),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩⟩,⟨⟨(R Z509 u76 76),Z3680,(R Z7310 u98 98),(R Z509 u76 76)⟩,⟨Z1390,(R Z4580 u60 60),Z1390,Z1390⟩,⟨Z2185,Z5422,Z2185,Z2185⟩,⟨Z2803,Z6630,Z2803,Z2803⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3854,Z7531,(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1528 93),(R (R (R Z4918 u12 12) u60 60) u76 76),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2306 45),Z5618,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2979,Z6856,Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3317,(R Z7055 u7 7),(R u1 Z36 1)⟩,⟨Z1133,Z4162,(R Z7751 u98 98),Z1133⟩,⟨Z1835,(R (R Z5022 u12 12) u76 76),Z1835,Z1835⟩,⟨(R u113 Z2516 113),(R Z5958 u7 7),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z294 u72 72),Z3536,(R Z7145 u7 7),(R Z294 u72 72)⟩,⟨(R u29 Z1267 29),Z4443,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u8 Z2037 8),Z5211,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u84 Z2673 84),Z6353,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z562 u76 76),Z3722,Z7332,(R Z562 u76 76)⟩,⟨Z1412,(R Z4635 u103 103),Z1412,Z1412⟩,⟨Z2217,Z5459,Z2217,Z2217⟩,⟨(R u64 Z2848 64),(R Z6736 u7 7),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z927,(R (R Z4050 u12 12) u76 76),Z7571,Z927⟩,⟨(R u29 Z1567 29),(R (R Z4952 u12 12) u76 76),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u45 Z2331 45),(R Z5683 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2997,(R Z6888 u7 7),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3351,(R Z7086 u7 7),(R u1 Z90 1)⟩,⟨(R Z1169 u7 7),Z4207,Z7818,(R Z1169 u7 7)⟩,⟨(R Z1867 u98 98),(R (R Z5040 u12 12) u76 76),(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨(R u49 Z2532 49),(R Z6030 u7 7),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u8 Z369 8),Z3585,Z7177,(R u8 Z369 8)⟩,⟨Z1330,(R Z4503 u60 60),Z1330,Z1330⟩,⟨(R (R Z2078 u72 72) u103 103),Z5243,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2754,Z6451,Z2754,Z2754⟩⟩,⟨⟨Z696,Z3759,(R Z7354 u98 98),Z696⟩,⟨(R u84 Z1457 84),Z4679,(R u84 Z1457 84),(R u84 Z1457 84)⟩,⟨Z2240,(R Z5500 u60 60),Z2240,Z2240⟩,⟨Z2872,Z6770,Z2872,Z2872⟩⟩,⟨⟨(R u84 Z1019 84),(R (R Z4078 u12 12) u76 76),Z7605,(R u84 Z1019 84)⟩,⟨(R u80 Z1644 80),(R (R Z4969 u12 12) u76 76),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u109 Z2363 109),(R (R Z5729 u60 60) u103 103),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3035,Z6911,Z3035,Z3035⟩⟩⟩,⟨⟨⟨Z139,Z3417,(R Z7104 u7 7),Z139⟩,⟨Z1195,(R Z4244 u60 60),Z1195,Z1195⟩,⟨Z1945,Z5096,Z1945,Z1945⟩,⟨(R u49 Z2590 49),(R Z6106 u7 7),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z459,Z3635,(R Z7238 u98 98),Z459⟩,⟨Z1357,Z4538,Z1357,Z1357⟩,⟨Z2145,(R Z5282 u60 60),Z2145,Z2145⟩,⟨Z2774,(R Z6534 u98 98),Z2774,Z2774⟩⟩,⟨⟨(R u80 Z758 80),Z3810,Z7493,(R u80 Z758 80)⟩,⟨(R u93 Z1493 93),(R Z4722 u60 60),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2279,Z5554,Z2279,Z2279⟩,⟨(R u113 Z2927 113),Z6821,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u84 Z1035 84),(R (R Z4100 u12 12) u76 76),Z7660,(R u84 Z1035 84)⟩,⟨Z1737,(R (R Z4986 u12 12) u76 76),Z1737,Z1737⟩,⟨(R u127 (R u109 Z2424 109) 127),Z5774,(R u127 (R u109 Z2424 109) 127),(R u127 (R u109 Z2424 109) 127)⟩,⟨Z3098,Z6966,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7009,(R u65 Z23 65)⟩,⟨Z1108,Z4135,(R Z7737 u98 98),Z1108⟩,⟨Z1823,(R (R Z5008 u12 12) u76 76),Z1823,Z1823⟩,⟨(R u49 Z2502 49),(R Z5847 u60 60),(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z261 8),Z3493,(R (R Z7128 u7 7) u98 98),(R u8 Z261 8)⟩,⟨Z1231,Z4375,Z1231,Z1231⟩,⟨Z1998,(R Z5166 u103 103),Z1998,Z1998⟩,⟨(R (R Z2654 u20 20) u60 60),Z6190,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨Z528,Z3686,Z7314,Z528⟩,⟨Z1396,Z4595,Z1396,Z1396⟩,⟨Z2189,Z5434,Z2189,Z2189⟩,⟨(R u127 Z2818 127),(R Z6713 u7 7),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z883,Z3861,Z7539,Z883⟩,⟨(R u93 Z1532 93),(R (R Z4924 u12 12) u76 76),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2314 109),(R Z5626 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z2985,Z6860,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3322,(R Z7059 u7 7),(R u1 Z41 1)⟩,⟨Z1138,Z4172,Z7771,Z1138⟩,⟨Z1849,(R (R (R Z5026 u12 12) u60 60) u76 76),Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z5978,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z298,Z3543,(R Z7149 u7 7),Z298⟩,⟨(R u93 Z1292 93),(R Z4458 u60 60),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2042,(R Z5219 u60 60),Z2042,Z2042⟩,⟨(R u113 Z2708 113),(R Z6362 u98 98),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3727,Z7336,(R u45 (R u29 Z628 29) 45)⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z4643 u103 103),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2224,(R Z5465 u103 103),Z2224,Z2224⟩,⟨Z2852,(R Z6740 u7 7),Z2852,Z2852⟩⟩,⟨⟨(R Z959 u20 20),(R (R Z4055 u12 12) u76 76),(R Z7588 u98 98),(R Z959 u20 20)⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z4956 u12 12) u76 76),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u45 Z2335 45),Z5700,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3019,(R Z6893 u7 7),Z3019,Z3019⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3359,(R Z7091 u7 7),(R u1 Z103 1)⟩,⟨(R Z1174 u7 7),Z4216,(R Z1174 u7 7),(R Z1174 u7 7)⟩,⟨Z1871,(R (R Z5045 u12 12) u76 76),Z1871,Z1871⟩,⟨(R u113 Z2553 113),Z6050,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R (R u8 (R Z377 u7 7) 8) u16 16),Z3594,Z7182,(R (R u8 (R Z377 u7 7) 8) u16 16)⟩,⟨Z1341,Z4519,Z1341,Z1341⟩,⟨Z2083,Z5253,Z2083,Z2083⟩,⟨Z2758,Z6466,Z2758,Z2758⟩⟩,⟨⟨(R u80 Z711 80),Z3763,Z7362,(R u80 Z711 80)⟩,⟨(R u29 Z1473 29),Z4694,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨Z2244,Z5516,Z2244,Z2244⟩,⟨Z2879,Z6797,Z2879,Z2879⟩⟩,⟨⟨(R u84 Z1023 84),(R (R Z4083 u12 12) u76 76),Z7635,(R u84 Z1023 84)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z4973 u12 12) u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2382,(R Z5740 u60 60),Z2382,Z2382⟩,⟨(R u127 Z3043 127),Z6926,(R u127 Z3043 127),(R u127 Z3043 127)⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3430,(R Z7109 u7 7),(R u84 Z177 84)⟩,⟨Z1199,Z4327,Z1199,Z1199⟩,⟨Z1954,(R Z5112 u60 60),Z1954,Z1954⟩,⟨(R u113 Z2603 113),(R Z6115 u7 7),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z481 u12 12),Z3642,(R Z7248 u98 98),(R Z481 u12 12)⟩,⟨Z1362,(R Z4543 u60 60),Z1362,Z1362⟩,⟨Z2156,(R Z5295 u60 60),Z2156,Z2156⟩,⟨Z2778,(R Z6550 u98 98),Z2778,Z2778⟩⟩,⟨⟨(R u80 Z807 80),Z3818,Z7504,(R u80 Z807 80)⟩,⟨Z1500,(R (R Z4906 u12 12) u76 76),Z1500,Z1500⟩,⟨(R Z2290 u76 76),Z5567,(R Z2290 u76 76),(R Z2290 u76 76)⟩,⟨(R u113 Z2939 113),(R Z6839 u98 98),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u84 Z1039 84),(R (R Z4104 u12 12) u76 76),Z7671,(R u84 Z1039 84)⟩,⟨Z1774,(R (R Z4991 u12 12) u76 76),Z1774,Z1774⟩,⟨Z2466,(R (R Z5793 u60 60) u103 103),Z2466,Z2466⟩,⟨(R Z3103 u128 128),Z6974,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u127 (R Z3263 u125 125) 127),Z7022,(R u65 Z27 65)⟩,⟨Z1117,Z4147,(R Z7742 u98 98),Z1117⟩,⟨Z1827,(R (R (R Z5013 u12 12) u76 76) u103 103),Z1827,Z1827⟩,⟨(R u113 Z2508 113),(R Z5863 u60 60),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z272,Z3500,(R (R Z7132 u7 7) u98 98),Z272⟩,⟨(R u84 Z1238 84),Z4403,(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2002 u7 7),(R Z5180 u60 60),(R Z2002 u7 7),(R Z2002 u7 7)⟩,⟨(R u84 Z2664 84),Z6238,(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z536 u12 12),Z3708,Z7323,(R Z536 u12 12)⟩,⟨Z1403,Z4608,Z1403,Z1403⟩,⟨Z2206,Z5441,Z2206,Z2206⟩,⟨(R u127 Z2831 127),Z6719,(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z907 u20 20),Z3875,Z7543,(R Z907 u20 20)⟩,⟨(R u93 Z1536 93),(R (R Z4928 u12 12) u76 76),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2319 109),(R Z5635 u60 60),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z2989,Z6866,Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3326,(R Z7063 u7 7),(R u1 Z45 1)⟩,⟨Z1143,(R Z4179 u60 60),Z7777,Z1143⟩,⟨Z1853,(R (R (R Z5031 u12 12) u76 76) u103 103),Z1853,Z1853⟩,⟨(R u49 Z2524 49),Z5994,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z347 u72 72),Z3566,(R Z7155 u7 7),(R Z347 u72 72)⟩,⟨Z1307,Z4479,Z1307,Z1307⟩,⟨(R u8 Z2046 8),Z5230,(R u8 Z2046 8),(R u8 Z2046 8)⟩,⟨(R u113 Z2720 113),Z6371,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z3733,Z7340,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u84 Z1441 84),Z4659,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨Z2231,Z5475,Z2231,Z2231⟩,⟨(R u64 Z2857 64),Z6750,(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u84 Z968 84),(R (R Z4066 u12 12) u76 76),(R Z7592 u98 98),(R u84 Z968 84)⟩,⟨(R u93 Z1593 93),(R (R Z4960 u12 12) u76 76),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2339 45),Z5713,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u127 Z3026 127),(R Z6898 u7 7),(R u127 Z3026 127),(R u127 Z3026 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3375,(R Z7096 u7 7),(R u65 Z117 65)⟩,⟨Z1180,(R Z4224 u103 103),Z1180,Z1180⟩,⟨(R u109 Z1906 109),(R (R (R Z5051 u12 12) u60 60) u76 76),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2575,Z6066,Z2575,Z2575⟩⟩,⟨⟨(R u1 Z408 1),Z3615,Z7207,(R u1 Z408 1)⟩,⟨Z1346,(R Z4524 u103 103),Z1346,Z1346⟩,⟨(R u109 Z2115 109),Z5259,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2763,Z6482,Z2763,Z2763⟩⟩,⟨⟨Z722,Z3773,Z7366,Z722⟩,⟨(R u29 Z1483 29),(R Z4700 u60 60),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R (R Z2266 u12 12) u60 60),Z5532,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,⟨(R Z2888 u128 128),Z6803,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u84 Z1027 84),(R (R Z4088 u12 12) u76 76),(R Z7643 u98 98),(R u84 Z1027 84)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4977 u12 12) u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u45 Z2393 45),Z5745,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3081,Z6953,Z3081,Z3081⟩⟩⟩,⟨⟨⟨(R Z218 u7 7),Z3455,(R Z7113 u7 7),(R Z218 u7 7)⟩,⟨(R u8 Z1204 8),Z4334,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R Z1971 u98 98),Z5133,(R Z1971 u98 98),(R Z1971 u98 98)⟩,⟨(R u113 Z2613 113),(R (R Z6130 u7 7) u98 98),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z495,Z3649,Z7257,Z495⟩,⟨Z1369,Z4548,Z1369,Z1369⟩,⟨Z2161,Z5301,Z2161,Z2161⟩,⟨Z2782,Z6578,Z2782,Z2782⟩⟩,⟨⟨(R u80 (R (R Z825 u72 72) u76 76) 80),Z3829,Z7508,(R u80 (R (R Z825 u72 72) u76 76) 80)⟩,⟨(R u29 Z1504 29),(R (R Z4910 u12 12) u76 76),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R Z2294 u76 76),(R Z5578 u60 60),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z2965,(R Z6843 u98 98),Z2965,Z2965⟩⟩,⟨⟨(R u29 Z1044 29),(R (R Z4108 u12 12) u76 76),(R Z7690 u98 98),(R u29 Z1044 29)⟩,⟨Z1800,(R (R Z4995 u12 12) u76 76),Z1800,Z1800⟩,⟨(R u80 Z2474 80),(R Z5808 u60 60),(R u80 Z2474 80),(R u80 Z2474 80)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z6979,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36454 ok36454)
