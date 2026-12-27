import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s33813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457359) (lf 57349) (lf 57349)) (node (lf 119309428007063) (lf 117657945423896) (lf 119309428007063) (lf 119309428007063)) (node (lf 4362575925) (lf 16845488142) (lf 4362575925) (lf 4362575925)) (node (lf 7852564549) (lf 135249460641806) (lf 7852564549) (lf 7852564549))) (node (node (lf 7305658333200028598407) (lf 918841536031588368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 96218610196615) (lf 139648580960286) (lf 96218610196615) (lf 96218610196615)) (node (lf 13758931077) (lf 1071941933532561430) (lf 13758931077) (lf 13758931077)) (node (lf 17248936173) (lf 135253084520516) (lf 17248936173) (lf 17248936173))) (node (node (lf 2080514063) (lf 13087637548) (lf 2080514063) (lf 2080514063)) (node (lf 91277957943850287122169894) (lf 8264961095818015064110) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1843409) (lf 138001057775664) (lf 1843409) (lf 1843409)) (lf 17248755897)) (node (node (lf 117108525703317) (lf 963862688898400272) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407855638) (lf 1130485978969063432) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1843417) (lf 114359612014672) (lf 1843417) (lf 1843417)) (lf 3522841))) (node (node (node (lf 1204363) (lf 3195235) (lf 1204363) (lf 1204363)) (node (lf 103914386137229) (lf 7895981168451274506268) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362592287) (lf 1062934733740933134) (lf 4362592287) (lf 4362592287)) (node (lf 7986798663) (lf 135249863294996) (lf 7986798663) (lf 7986798663))) (node (node (lf 9731907717) (lf 10939990040) (lf 9731907717) (lf 9731907717)) (node (lf 101716168319113) (lf 1008906383364194358) (lf 101716168319113) (lf 101716168319113)) (node (lf 14564253833) (lf 13959913552) (lf 14564253833) (lf 14564253833)) (node (lf 16577880243) (lf 16509747304) (lf 16577880243) (lf 16577880243))) (node (node (lf 783713206178758790) (lf 1008913531800387648) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1369129474381430800) (lf 8264961099116549947444) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 119311307530389) (lf 135250333057072) (lf 119311307530389) (lf 119311307530389)) (lf 9445881521099734106302)) (node (node (lf 47830836387863) (lf 8264961079325340647440) (lf 47830836387863) (lf 47830836387863)) (node (lf 31339772813337) (lf 137997836943368) (lf 31339772813337) (lf 31339772813337)) (node (lf 696397) (lf 138004547862632) (lf 696397) (lf 696397)) (lf 3211559))) (node (node (node (lf 9463472261) (lf 3162487) (lf 9463472261) (lf 9463472261)) (node (lf 8191210140077751713934) (lf 105563585773596) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325167) (lf 1130504671472320532) (lf 17114325167) (lf 17114325167)) (node (lf 7449976939) (lf 7674737329858134196246) (lf 7449976939) (lf 7449976939))) (node (node (lf 7453250302387237781643) (lf 878296495940796446) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 24741897609229) (lf 1144031964371599446) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388872717) (lf 828752501791981604) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023543) (lf 8781532974780047196196) (lf 2023543) (lf 2023543))) (node (node (lf 79724190736521) (lf 15033172035) (lf 79724190736521) (lf 79724190736521)) (node (lf 64324987297813) (lf 112162400469046) (lf 64324987297813) (lf 64324987297813)) (node (lf 1540279456911376406) (lf 891820488761327684) (lf 1540279456911376406) (lf 1540279456911376406)) (lf 2105537)) (node (node (lf 100615985488019) (lf 8264843990133075312664) (lf 100615985488019) (lf 100615985488019)) (node (lf 12953526453) (lf 10403020812) (lf 12953526453) (lf 12953526453)) (node (lf 140752589668568) (lf 76974940848136) (lf 140752589668568) (lf 140752589668568)) (lf 3424565))) (node (node (node (lf 1543626759) (lf 734170311808974864) (lf 1543626759) (lf 1543626759)) (node (lf 125905424130181) (lf 8264925058224903012382) (lf 125905424130181) (lf 125905424130181)) (node (lf 140750441922748) (lf 16845553686) (lf 140750441922748) (lf 140750441922748)) (node (lf 15906676941) (lf 13288128560) (lf 15906676941) (lf 15906676941))) (node (node (lf 112709673787525) (lf 112161461657676) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 7822338316140471222316) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449747471) (lf 1130512369261789222) (lf 7449747471) (lf 7449747471)) (lf 16577650871)) (node (node (lf 7748434236364146507923) (lf 6641530507245635469328) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 9371900864724097204300) (lf 134702322458773) (lf 134702322458773)) (node (lf 48934106603545) (lf 936857584546742342) (lf 48934106603545) (lf 48934106603545)) (lf 3227913)) (node (node (lf 31337759301641) (lf 95667712540696) (lf 31337759301641) (lf 31337759301641)) (node (lf 1548467) (lf 85221547245580) (lf 1548467) (lf 1548467)) (node (lf 1925351) (lf 118756651761676) (lf 1925351) (lf 1925351)) (lf 3440961)))) (node (node (node (node (lf 286727) (lf 3490135) (lf 286727) (lf 286727)) (node (lf 828746454143238280) (lf 6715326497336932417564) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4094074909) (lf 85221681004558) (lf 4094074909) (lf 4094074909)) (node (lf 15906676933) (lf 7969822180245194080270) (lf 15906676933) (lf 15906676933))) (node (node (lf 1188959098322862084) (lf 9664225296) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 127004935774343) (lf 11544100908) (lf 127004935774343) (lf 127004935774343)) (node (lf 8412670172895966150788) (lf 1130538756467507222) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 140753462198480) (lf 135253218738246) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 87420906365067) (lf 11678277678) (lf 87420906365067) (lf 87420906365067)) (node (lf 131403384971407) (lf 8265006131814288850990) (lf 131403384971407) (lf 131403384971407)) (node (lf 16309199059) (lf 138001997414448) (lf 16309199059) (lf 16309199059)) (lf 135256306548920)) (node (node (lf 99516339626117) (lf 7527046280379342618640) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 747682759421771784) (lf 101717107859607) (lf 101717107859607)) (node (lf 1827019) (lf 1130537660848177232) (lf 1827019) (lf 1827019)) (lf 3408159))) (node (node (node (lf 1597587) (lf 3260777) (lf 1597587) (lf 1597587)) (node (lf 846763051944411276) (lf 7527055294175667142684) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 8523341879) (lf 1098963530759962638) (lf 8523341879) (lf 8523341879)) (node (lf 16040911047) (lf 10066722838) (lf 16040911047) (lf 16040911047))) (node (node (lf 92919001391241) (lf 107213659275292) (lf 92919001391241) (lf 92919001391241)) (node (lf 101166412513416) (lf 963875884648546368) (lf 101166412513416) (lf 101166412513416)) (node (lf 14564335753) (lf 1269864) (lf 14564335753) (lf 14564335753)) (node (lf 1675403390463279156) (lf 135256305746036) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 44531361898509) (lf 1008918477656555596) (lf 44531361898509) (lf 44531361898509)) (node (lf 12282405043) (lf 7896125296833490157620) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 1130511270958104632) (lf 134704738771093) (lf 134704738771093)) (lf 2105473)) (node (node (lf 47832447049751) (lf 8265060158517142978576) (lf 47832447049751) (lf 47832447049751)) (node (lf 106115288719541) (lf 1130534357481406472) (lf 106115288719541) (lf 106115288719541)) (node (lf 17114603743) (lf 135250333057128) (lf 17114603743) (lf 17114603743)) (lf 3391789))) (node (node (node (lf 10000375941) (lf 3219847) (lf 10000375941) (lf 10000375941)) (node (lf 1368227) (lf 8265096193911231774748) (lf 1368227) (lf 1368227)) (node (lf 70922862583857) (lf 1130512368053829652) (lf 70922862583857) (lf 70922862583857)) (node (lf 16040943787) (lf 118758262374436) (lf 16040943787) (lf 16040943787))) (node (node (lf 42333143965709) (lf 819744752982736926) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926672416781) (lf 7527055302971760164908) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912724082829) (lf 972867689868099620) (lf 114912724082829) (lf 114912724082829)) (node (lf 69826975162455) (lf 9076870031144286797860) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 79724123619464) (lf 17047249022) (lf 79724123619464) (lf 79724123619464)) (node (lf 101716973740197) (lf 117659958689846) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1130522266879852612) (lf 135804250415255) (lf 135804250415255)) (lf 3187075)) (node (node (lf 118208171532423) (lf 783718704340123672) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288604825) (lf 85221546786828) (lf 106115288604825) (lf 106115288604825)) (node (lf 876645) (lf 101164197019656) (lf 876645) (lf 876645)) (lf 3473719))) (node (node (node (lf 4764917767) (lf 734173610343907344) (lf 4764917767) (lf 4764917767)) (node (lf 125906229436549) (lf 98966650126366) (lf 125906229436549) (lf 125906229436549)) (node (lf 581699) (lf 85222217875478) (lf 581699) (lf 581699)) (node (lf 1957999) (lf 15838576688) (lf 1957999) (lf 1957999))) (node (node (lf 95118293049477) (lf 117660831776854) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 7896161321232462676012) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 183625824469006) (lf 1130522264866586662) (lf 183625824469006) (lf 183625824469006)) (lf 140204310323383)) (node (node (lf 46731190542357) (lf 85771570872336) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002839869819446395028) (lf 117661971955796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1549287205854937112) (lf 108862053875782) (lf 1549287205854937112) (lf 1549287205854937112)) (lf 3195149)) (node (node (lf 48929945329673) (lf 7822239225953552613400) (lf 48929945329673) (lf 48929945329673)) (node (lf 1564851) (lf 1071941932861472780) (lf 1564851) (lf 1564851)) (node (lf 1925315) (lf 82472901722126) (lf 1925315) (lf 1925315)) (lf 3547567)))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1138821) (lf 1138821)) (node (lf 972878684850667656) (lf 774711505353801756) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 12953559197) (lf 891797947900542990) (lf 12953559197) (lf 12953559197)) (node (lf 15369543845) (lf 90169885884436) (lf 15369543845) (lf 15369543845))) (node (node (lf 84122371432583) (lf 107213659242520) (lf 84122371432583) (lf 84122371432583)) (node (lf 6715398561535624495238) (lf 1008901985317683246) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14430036103) (lf 1269808) (lf 14430036103) (lf 14430036103)) (node (lf 17181819088) (lf 135253889826896) (lf 17181819088) (lf 17181819088))) (node (node (lf 96217938927759) (lf 12080930868) (lf 96217938927759) (lf 96217938927759)) (node (lf 1071952929991475342) (lf 112161863598126) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 16309182611) (lf 138003205521456) (lf 16309182611) (lf 16309182611)) (lf 2056435)) (node (node (lf 6641530511650192507012) (lf 7084333429808762830864) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 828747552714588168) (lf 135801968320663) (lf 135801968320663)) (node (lf 2056403) (lf 138003205652568) (lf 2056403) (lf 2056403)) (lf 3522847))) (node (node (node (lf 1409359877) (lf 3244397) (lf 1409359877) (lf 1409359877)) (node (lf 157234323775510) (lf 7527082315773431414812) (lf 157234323775510) (lf 157234323775510)) (node (lf 12953575607) (lf 698140415546802196) (lf 12953575607) (lf 12953575607)) (node (lf 15503777959) (lf 118757322850326) (lf 15503777959) (lf 15503777959))) (node (node (lf 6198790635083801870468) (lf 810737553593761820) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11745468587) (lf 13691584588) (lf 11745468587) (lf 11745468587)) (node (lf 118760544960648) (lf 15973179502) (lf 118760544960648) (lf 118760544960648)) (node (lf 16443662549) (lf 828752495148138532) (lf 16443662549) (lf 16443662549))) (node (node (lf 26939175837705) (lf 13691805772) (lf 26939175837705) (lf 26939175837705)) (node (lf 16308953267) (lf 116560312827956) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109332) (lf 1130517868027969592) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1729453183866765376)) (node (node (lf 100615582834835) (lf 117657408552976) (lf 100615582834835) (lf 100615582834835)) (node (lf 106115288719529) (lf 1130538755527983112) (lf 106115288719529) (lf 106115288719529)) (node (lf 17114587295) (lf 1130534364192292972) (lf 17114587295) (lf 17114587295)) (lf 3457327))) (node (node (node (lf 13221666949) (lf 3408255) (lf 13221666949) (lf 13221666949)) (node (lf 10773348927599370608674) (lf 9371954881531346681884) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 96718788228421268288241712) (lf 1130522263658627092) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1639370194860933196) (lf 140748495257636) (lf 1639370194860933196) (lf 1639370194860933196))) (node (node (lf 81000834017446539126980612) (lf 963877533244899358) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421184014633310388236) (lf 6715425585324827770924) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 130305886822541) (lf 1098968479434702884) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114783987) (lf 1062950674377408560) (lf 17114783987) (lf 17114783987))) (node (node (lf 114358941237384) (lf 6420151563962208682000) (lf 114358941237384) (lf 114358941237384)) (node (lf 134702322573461) (lf 112163071557696) (lf 134702322573461) (lf 134702322573461)) (node (lf 9076798002144061571270) (lf 1130533261996294212) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3318163)) (node (node (lf 7895918115861830975622) (lf 1008898685709058072) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7084382990303170461848) (lf 882790748511567884) (lf 7084382990303170461848) (lf 7084382990303170461848)) (node (lf 843843) (lf 78074720927756) (lf 843843) (lf 843843)) (lf 3359035))) (node (node (node (lf 11208302727) (lf 774708755769425936) (lf 11208302727) (lf 11208302727)) (node (lf 8412526037914533249156) (lf 100066161770526) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1728707) (lf 891797948437413910) (lf 1728707) (lf 1728707)) (node (lf 17114718443) (lf 17180917808) (lf 17114718443) (lf 17114718443))) (node (node (lf 6346382602072256233604) (lf 783720904101576748) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941189316623) (lf 117659287601196) (lf 26941189316623) (lf 26941189316623)) (node (lf 6510223437) (lf 1130533259983028262) (lf 6510223437) (lf 6510223437)) (lf 16577896665)) (node (node (lf 86321931657363) (lf 7822131135164449013776) (lf 86321931657363) (lf 86321931657363)) (node (lf 31339772796967) (lf 139652339056726) (lf 31339772796967) (lf 31339772796967)) (node (lf 119311441764505) (lf 1071965573368102982) (lf 119311441764505) (lf 119311441764505)) (lf 3457297)) (node (node (lf 10330573028832560988180) (lf 105563317338136) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1466539) (lf 1107970729880502284) (lf 1466539) (lf 1466539)) (node (lf 1876069) (lf 9445408583757311688718) (lf 1876069) (lf 1876069)) (lf 3293509)))) (node (node (node (node (lf 1138823) (lf 3490145) (lf 1138823) (lf 1138823)) (node (lf 1269907) (lf 6641602571436743295004) (lf 1269907) (lf 1269907)) (node (lf 864795044384964764) (lf 972862741193359374) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 7047274567) (lf 118757188632596) (lf 7047274567) (lf 7047274567))) (node (node (lf 10268778631) (lf 878301993096364056) (lf 10268778631) (lf 10268778631)) (node (lf 8486322024707295297670) (lf 1008905283852566580) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564253893) (lf 13154607172) (lf 14564253893) (lf 14564253893)) (node (lf 16577896691) (lf 134154915053656) (lf 16577896691) (lf 16577896691))) (node (node (lf 711647915559436422) (lf 954863182198366262) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 26941189365777) (lf 123156980039726) (lf 26941189365777) (lf 26941189365777)) (node (lf 48933972254741) (lf 138004547862576) (lf 48933972254741) (lf 48933972254741)) (lf 1720445434923499582)) (node (node (lf 7822230220957683957892) (lf 95667175669776) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 891797947497889800) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021966727823514) (lf 1130537661385048152) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3260709))) (node (node (node (lf 4630618117) (lf 3195253) (lf 4630618117) (lf 4630618117)) (node (lf 855771350710796430) (lf 98966515908636) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12819292335) (lf 747682760227078164) (lf 12819292335) (lf 12819292335)) (node (lf 197919140266084) (lf 135249997512726) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 11476770955) (lf 10469531676) (lf 11476770955) (lf 11476770955)) (node (lf 15772016811) (lf 14228455508) (lf 15772016811) (lf 15772016811)) (node (lf 13758980235) (lf 16846340214) (lf 13758980235) (lf 13758980235)) (node (lf 16443547829) (lf 1098968476816900132) (lf 16443547829) (lf 16443547829))) (node (node (lf 10035244958226898321416) (lf 14362001475) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 29140480991253) (lf 139650057355316) (lf 29140480991253) (lf 29140480991253)) (node (lf 65426915254343) (lf 1071957876786708536) (lf 65426915254343) (lf 65426915254343)) (lf 17249067233)) (node (node (lf 118208171548823) (lf 6641530511643681980440) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416639145) (lf 698139315498287116) (lf 12416639145) (lf 12416639145)) (node (lf 70925010280529) (lf 1108016360619688046) (lf 70925010280529) (lf 70925010280529)) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3539327) (lf 1006706695) (lf 1006706695)) (node (lf 95119098552453) (lf 7527046288075924013086) (lf 95119098552453) (lf 95119098552453)) (node (lf 11806492703664571351088) (lf 1071941933398343700) (lf 11806492703664571351088) (lf 11806492703664571351088)) (node (lf 1639370194458083372) (lf 135251071254566) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 95118293049483) (lf 94569275613228) (lf 95118293049483) (lf 95118293049483)) (node (lf 130303739125925) (lf 7822239236948668891180) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 1130504672680280102) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17114783959) (lf 9445705851019532632132) (lf 17114783959) (lf 17114783959))) (node (node (lf 12013707411) (lf 5829873768000938803216) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025317) (lf 123158187999296) (lf 134702591025317) (lf 134702591025317)) (node (lf 9076798002144061472918) (lf 1130537660042870852) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3514795)) (node (node (lf 7896026205551422750854) (lf 7084324427007554584600) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 516147) (lf 936833944040112140) (lf 516147) (lf 516147)) (node (lf 1925349) (lf 9395634188) (lf 1925349) (lf 1925349)) (lf 3522875))) (node (node (node (lf 13355835527) (lf 878297594512916496) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912193109418018) (lf 116558836432926) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 11953940561512599404548) (lf 1130522263792844822) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17114718383) (lf 140749837434936) (lf 17114718383) (lf 17114718383))) (node (node (lf 7527046286980775231620) (lf 878307491996762156) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 61026049810471) (lf 8264952088618760306734) (lf 61026049810471) (lf 61026049810471)) (node (lf 1712333) (lf 1130537658029604902) (lf 1712333) (lf 1712333)) (lf 16577667257)) (node (node (lf 117108525670547) (lf 783718703803252752) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307581975) (lf 698136016694919176) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101272277) (lf 1107994370387132486) (lf 15101272277) (lf 15101272277)) (lf 3162391)) (node (node (lf 101715094462613) (lf 9371864807339775852568) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056363) (lf 1130484879860072462) (lf 2056363) (lf 2056363)) (node (lf 7047258149) (lf 108861181181966) (lf 7047258149) (lf 7047258149)) (lf 3260743))))) (node (node (node (node (node (lf 155653) (lf 3539279) (lf 155653) (lf 155653)) (node (lf 101715094446217) (lf 123155503644696) (lf 101715094446217) (lf 101715094446217)) (node (lf 4362575917) (lf 738675560569667598) (lf 4362575917) (lf 4362575917)) (node (lf 7852564517) (lf 140747018862606) (lf 7852564517) (lf 7852564517))) (node (node (lf 1122313) (lf 954842291477438480) (lf 1122313) (lf 1122313)) (node (lf 127005338443943) (lf 783720904437121068) (lf 127005338443943) (lf 127005338443943)) (node (lf 14295801989) (lf 1130534358420930582) (lf 14295801989) (lf 14295801989)) (node (lf 16040960209) (lf 140750642741316) (lf 16040960209) (lf 16040960209))) (node (node (lf 3154255887) (lf 819750800632234030) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122169870) (lf 100067235512366) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1712273) (lf 107762541953072) (lf 1712273) (lf 1712273)) (lf 140753999134936)) (node (node (lf 99516071190661) (lf 1008898685172187152) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 10402988040) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272217) (lf 138002668781648) (lf 15101272217) (lf 15101272217)) (lf 3375389))) (node (node (node (lf 1335435) (lf 3178857) (lf 1335435) (lf 1335435)) (node (lf 86321998758028) (lf 94568469331996) (lf 86321998758028) (lf 86321998758028)) (node (lf 8523358271) (lf 1130533258372415502) (lf 8523358271) (lf 8523358271)) (node (lf 7986798631) (lf 140747421515796) (lf 7986798631) (lf 7986798631))) (node (node (lf 92919001325701) (lf 10201096216) (lf 92919001325701) (lf 92919001325701)) (node (lf 828755251310133384) (lf 12215189558) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14564335813) (lf 16846028880) (lf 14564335813) (lf 14564335813)) (node (lf 9224480056519836713138) (lf 17180917864) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187857) (lf 12886237248) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 100067638165556) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 134704470319301) (lf 138005219033136) (lf 134704470319301) (lf 134704470319301)) (lf 9445881521099733975230)) (node (node (lf 47832447000599) (lf 100065222246416) (lf 47832447000599) (lf 47832447000599)) (node (lf 35737953558553) (lf 1062934733338279944) (lf 35737953558553) (lf 35737953558553)) (node (lf 696349) (lf 130852286480488) (lf 696349) (lf 696349)) (lf 3309863))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 303139) (lf 8265060165114212745244) (lf 303139) (lf 303139)) (node (lf 17114325151) (lf 882790749048438804) (lf 17114325151) (lf 17114325151)) (node (lf 16040960235) (lf 11006246948) (lf 16040960235) (lf 16040960235))) (node (node (lf 1155085) (lf 783715955963707422) (lf 1155085) (lf 1155085)) (node (lf 33538393350181) (lf 15033761888) (lf 33538393350181) (lf 33538393350181)) (node (lf 59928820162573) (lf 882795697320525860) (lf 59928820162573) (lf 59928820162573)) (node (lf 69826975260759) (lf 891802893152731172) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 114908697059469) (lf 15033983072) (lf 114908697059469) (lf 114908697059469)) (node (lf 93089501971846011145191444) (lf 9371864823832450269238) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1540295949653041174) (lf 1130512371275055172) (lf 1540295949653041174) (lf 1540295949653041174)) (lf 17248821441)) (node (node (lf 118208171532435) (lf 85772107743256) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973658265) (lf 738675560435449868) (lf 101716973658265) (lf 101716973658265)) (node (lf 140752589668560) (lf 78074452492296) (lf 140752589668560) (lf 140752589668560)) (lf 3359031))) (node (node (node (lf 2617368583) (lf 878285499884830736) (lf 2617368583) (lf 2617368583)) (node (lf 99517413499013) (lf 95668115193886) (lf 99517413499013) (lf 99517413499013)) (node (lf 140750441922744) (lf 738675561106538518) (lf 140750441922744) (lf 140750441922744)) (node (lf 15906676909) (lf 13959299120) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293082253) (lf 112163273637964) (lf 95118293082253) (lf 95118293082253)) (node (lf 846771849111306380) (lf 8265060173910305767468) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 7449665551) (lf 936839992360697894) (lf 7449665551) (lf 7449665551)) (lf 140204310421719)) (node (node (lf 1220629) (lf 6715317483540607893520) (lf 1220629) (lf 1220629)) (node (lf 6936804533563976614036) (lf 117661435084876) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 53332287348761) (lf 1130517868967493702) (lf 53332287348761) (lf 53332287348761)) (lf 3293449)) (node (node (lf 48929945346057) (lf 8264952076524132401176) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548459) (lf 137998105378828) (lf 1548459) (lf 1548459)) (node (lf 1990887) (lf 9396092940) (lf 1990887) (lf 1990887)) (lf 3473729)))) (node (node (node (node (lf 548871) (lf 3539287) (lf 548871) (lf 548871)) (node (lf 972861642219094152) (lf 7526983236581629083676) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094009373) (lf 1130504671069667342) (lf 4094009373) (lf 4094009373)) (node (lf 15906676901) (lf 7969930266636251168782) (lf 15906676901) (lf 15906676901))) (node (node (lf 1188963496369373188) (lf 13087408144) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 100617059360903) (lf 819750800967778350) (lf 100617059360903) (lf 100617059360903)) (node (lf 1630279) (lf 11007123492) (lf 1630279) (lf 1630279)) (node (lf 17181819116) (lf 140750776959046) (lf 17181819116) (lf 17181819116))) (node (node (lf 96216999387275) (lf 11677491246) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403384938639) (lf 105564793733166) (lf 131403384938639) (lf 131403384938639)) (node (lf 14295916691) (lf 114359611818032) (lf 14295916691) (lf 14295916691)) (lf 140753998905528)) (node (node (lf 117108525670533) (lf 8264916043329066860560) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1130494775062216712) (lf 135802102669479) (lf 135802102669479)) (node (lf 2056415) (lf 1130538760359821392) (lf 2056415) (lf 2056415)) (lf 3440927))) (node (node (node (lf 7158066364012550996100) (lf 3309929) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1302559) (lf 7895990175650529263644) (lf 1302559) (lf 1302559)) (node (lf 4228243487) (lf 1107970730014720014) (lf 4228243487) (lf 4228243487)) (node (lf 16040911015) (lf 101165136543766) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268844169) (lf 774708756574732316) (lf 10268844169) (lf 10268844169)) (node (lf 101166412497032) (lf 1008911880922333248) (lf 101166412497032) (lf 101166412497032)) (node (lf 118761216065732) (lf 2056296) (lf 118761216065732) (lf 118761216065732)) (node (lf 1675403390463148084) (lf 140753863966836) (lf 1675403390463148084) (lf 1675403390463148084))) (node (node (lf 26939175854089) (lf 1008918479804039244) (lf 26939175854089) (lf 26939175854089)) (node (lf 12148170899) (lf 112162266251316) (lf 12148170899) (lf 12148170899)) (node (lf 134704470204565) (lf 891813891691561016) (lf 134704470204565) (lf 134704470204565)) (lf 70927023611969)) (node (node (lf 84023517546404981246148614) (lf 112159850332176) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 101717107974313) (lf 1098963530357309448) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321375) (lf 138005219033192) (lf 15101321375) (lf 15101321375)) (lf 3457325))) (node (node (node (lf 11074117765) (lf 3416479) (lf 11074117765) (lf 11074117765)) (node (lf 1400995) (lf 116558702215196) (lf 1400995) (lf 1400995)) (node (lf 35738222010417) (lf 936833944576983060) (lf 35738222010417) (lf 35738222010417)) (node (lf 9224444023324234301610) (lf 11006705700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 878301993499017246) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403915789) (lf 7822203208151649861676) (lf 59926403915789) (lf 59926403915789)) (node (lf 130306155323589) (lf 90170356203556) (lf 130306155323589) (lf 130306155323589)) (node (lf 69826975162423) (lf 936849882931986480) (lf 69826975162423) (lf 69826975162423))) (node (node (lf 936828446616682632) (lf 5829855753602429288464) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101716973740181) (lf 123157516910646) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164759) (lf 107762542248004) (lf 135804116164759) (lf 135804116164759)) (lf 3195139)) (node (node (lf 118209782210711) (lf 918826693161484312) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526441) (lf 137998104920076) (lf 12953526441) (lf 12953526441)) (node (lf 942181) (lf 114358336749576) (lf 942181) (lf 942181)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 878288798419763216) (lf 4765048839) (lf 4765048839)) (node (lf 6641602578041397330052) (lf 7084369466302363254814) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1614019) (lf 1130504671606538262) (lf 1614019) (lf 1614019)) (node (lf 8523735147) (lf 15972810800) (lf 8523735147) (lf 8523735147))) (node (node (lf 112710479093893) (lf 1376291) (lf 112710479093893) (lf 112710479093893)) (node (lf 8707709974640019669132) (lf 8265096202707324796972) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1504262754050555918) (lf 91269867831334) (lf 1504262754050555918) (lf 1504262754050555918)) (lf 140204310192311)) (node (node (lf 46732801155093) (lf 9371648630159615164432) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857884217955877012) (lf 123159530176596) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1549291054346960920) (lf 138001997692998) (lf 1549291054346960920) (lf 1549291054346960920)) (lf 3244301)) (node (node (lf 48932092846101) (lf 8264961083723387158552) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564843) (lf 1130534357749841932) (lf 1564843) (lf 1564843)) (node (lf 1925283) (lf 675618012652552206) (lf 1925283) (lf 1925283)) (lf 3178821)))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 1204357) (lf 1204357)) (node (lf 972878684850651272) (lf 918826693429919772) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12685058221) (lf 1130512367651176462) (lf 12685058221) (lf 12685058221)) (node (lf 1892455) (lf 9932505108) (lf 1892455) (lf 1892455))) (node (node (lf 92918464454791) (lf 774708756306296856) (lf 92918464454791) (lf 92918464454791)) (node (lf 8486322024707362447522) (lf 11678318638) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15503777927) (lf 2056240) (lf 15503777927) (lf 15503777927)) (node (lf 17181802704) (lf 140751448047696) (lf 17181802704) (lf 17181802704))) (node (node (lf 96217938911371) (lf 12080144436) (lf 96217938911371) (lf 96217938911371)) (node (lf 1071961176664260750) (lf 116559910174766) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8929188018558074372242) (lf 10402725936) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 2056427)) (node (node (lf 7822122132367603810436) (lf 7822203192758487072784) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 1130504670667014152) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728667) (lf 1130533263338471512) (lf 1728667) (lf 1728667)) (lf 3178789))) (node (node (node (lf 2483101701) (lf 3309933) (lf 2483101701) (lf 2483101701)) (node (lf 157234323775502) (lf 7822230220953321111580) (lf 157234323775502) (lf 157234323775502)) (node (lf 12953575599) (lf 1130485979774369812) (lf 12953575599) (lf 12953575599)) (node (lf 1108016365720617126) (lf 129752439291926) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1006739467) (lf 918841536836894748) (lf 1006739467) (lf 1006739467)) (node (lf 11611234443) (lf 1144026466813460556) (lf 11611234443) (lf 11611234443)) (node (lf 118761216065672) (lf 16846274670) (lf 118761216065672) (lf 118761216065672)) (node (lf 16443662517) (lf 882795691481890852) (lf 16443662517) (lf 16443662517))) (node (node (lf 44531361882121) (lf 14228414548) (lf 44531361882121) (lf 44531361882121)) (node (lf 16308920467) (lf 117659824472116) (lf 16308920467) (lf 16308920467)) (node (lf 1098995421161226388) (lf 1130522266074546232) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2105599)) (node (node (lf 118207768879251) (lf 123154966773776) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115288719513) (lf 1153059502443986952) (lf 106115288719513) (lf 106115288719513)) (node (lf 1843297) (lf 1130537662727225452) (lf 1843297) (lf 1843297)) (lf 3506479))) (node (node (node (lf 13221798021) (lf 3441023) (lf 13221798021) (lf 13221798021)) (node (lf 10773348923200854310916) (lf 139648446742556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11806492703664705601592) (lf 85222084116500) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1639370194860933164) (lf 11140464678) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 86321394720907) (lf 10940039198) (lf 86321394720907) (lf 86321394720907)) (node (lf 90673421238059478307651596) (lf 7527082324569524437036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1062963875027697860) (lf 1107975678689460260) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16577880279) (lf 1071957873766367280) (lf 16577880279) (lf 16577880279))) (node (node (lf 114358941221000) (lf 6715299469142098378768) (lf 114358941221000) (lf 114358941221000)) (node (lf 103916265447589) (lf 7896161332227578953792) (lf 103916265447589) (lf 103916265447589)) (node (lf 8191327264458147414166) (lf 1071964473856475204) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3350935)) (node (node (lf 7896026205551489900690) (lf 11275534360) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 516157) (lf 1130511268005314572) (lf 516157) (lf 516157)) (node (lf 942187) (lf 81373255860236) (lf 942187) (lf 942187)) (lf 3391803))) (node (node (node (lf 13355786375) (lf 774698305241579536) (lf 13355786375) (lf 13355786375)) (node (lf 8412526040113556504708) (lf 8265006123018195828766) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 16040943791) (lf 118759604551736) (lf 16040943791) (lf 16040943791))) (node (node (lf 7526974222789667537028) (lf 878297596391964716) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 61026184060967) (lf 123156845821996) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436448785) (lf 1071947981182058534) (lf 5436448785) (lf 5436448785)) (lf 16577896633)) (node (node (lf 99516071190675) (lf 86871082516496) (lf 99516071190675) (lf 99516071190675)) (node (lf 31339772698647) (lf 139653010145376) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777879) (lf 1130534361642156102) (lf 1777879) (lf 1777879)) (lf 3490065)) (node (node (lf 10330573028832560988168) (lf 9371810764144247308312) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1466523) (lf 1130538755796418572) (lf 1466523) (lf 1466523)) (node (lf 7315726437) (lf 90169483231246) (lf 7315726437) (lf 7315726437)) (lf 3342661)))) (node (node (node (node (lf 1204359) (lf 3514795) (lf 1204359) (lf 1204359)) (node (lf 1269899) (lf 6715389547731715719196) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 1130522263255973902) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 9932963860) (lf 7047274535) (lf 7047274535))) (node (node (lf 11342520455) (lf 864780748853870616) (lf 11342520455) (lf 11342520455)) (node (lf 101716168335525) (lf 12080971828) (lf 101716168335525) (lf 101716168335525)) (node (lf 13356277897) (lf 16845930564) (lf 13356277897) (lf 13356277897)) (node (lf 16443662547) (lf 135254426697816) (lf 16443662547) (lf 16443662547))) (node (node (lf 783705509597364358) (lf 963877534855512118) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 35737416622097) (lf 9371954891426951331886) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327403610133) (lf 130852286480432) (lf 64327403610133) (lf 64327403610133)) (lf 1720445434923434046)) (node (node (lf 7822230220957885309060) (lf 9371729694952907980816) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 9076653869361651826838) (lf 1130512367248523272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794709) (lf 1130538760896692312) (lf 794709) (lf 794709)) (lf 3309861))) (node (node (node (lf 2483200005) (lf 3228021) (lf 2483200005) (lf 2483200005)) (node (lf 999886538786652302) (lf 7527091322972686172188) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12819292319) (lf 1130494775867523092) (lf 12819292319) (lf 12819292319)) (node (lf 197919140266084) (lf 140747555733526) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 13624254603) (lf 13087506460) (lf 13624254603) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 1144030864859971668) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1053954476615417994) (lf 17181925504) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16443416757) (lf 1107975676205858852) (lf 16443416757) (lf 16443416757))) (node (node (lf 10035389090457605750796) (lf 14362894422) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412517) (lf 7527136373262611120182) (lf 64324987412517) (lf 64324987412517)) (node (lf 48934106488855) (lf 1130534360702631992) (lf 48934106488855) (lf 48934106488855)) (lf 17249067201)) (node (node (lf 100615582834823) (lf 6715317487938654404632) (lf 100615582834823) (lf 100615582834823)) (node (lf 12416639129) (lf 1130484879725854732) (lf 12416639129) (lf 12416639129)) (node (lf 1585337444088873040) (lf 1130538762373087342) (lf 1585337444088873040) (lf 1585337444088873040)) (lf 3244337))) (node (node (node (lf 1543577607) (lf 3178881) (lf 1543577607) (lf 1543577607)) (node (lf 125905692598437) (lf 8264916051025648255006) (lf 125905692598437) (lf 125905692598437)) (node (lf 106115624304824) (lf 1130534358286712852) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906726093) (lf 140748629475366) (lf 15906726093) (lf 15906726093))) (node (node (lf 112710479093899) (lf 107213927809068) (lf 112710479093899) (lf 112710479093899)) (node (lf 130303739125901) (lf 100067101294636) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062963875027648652) (lf 882796796832153638) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 17114783927)) (node (node (lf 14161191059) (lf 756690508969115664) (lf 14161191059) (lf 14161191059)) (node (lf 134702591025301) (lf 9371954901322555981888) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 1107993270875504708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567)) (node (node (lf 1253401) (lf 7527046284777389129752) (lf 1253401) (lf 1253401)) (node (lf 417835) (lf 1130517865075179532) (lf 417835) (lf 417835)) (node (lf 1990885) (lf 101164465455116) (lf 1990885) (lf 1990885)) (lf 3350935))) (node (node (node (lf 11208417415) (lf 810737552788455440) (lf 11208417415) (lf 11208417415)) (node (lf 10847144907794593103878) (lf 117658348077086) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 11953940565910645915652) (lf 85222218334230) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 140203773485231) (lf 108864805060676) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7527046286980976582788) (lf 918828892922937388) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 34637770711055) (lf 98967723868206) (lf 34637770711055) (lf 34637770711055)) (node (lf 14027432081) (lf 1107976778201088038) (lf 14027432081) (lf 14027432081)) (lf 17248985305)) (node (node (lf 117110136283283) (lf 819747500822282256) (lf 117110136283283) (lf 117110136283283)) (node (lf 65424633159703) (lf 1130481580922486792) (lf 65424633159703) (lf 65424633159703)) (node (lf 1777877) (lf 1130538759688732742) (lf 1777877) (lf 1777877)) (lf 3408153)) (node (node (lf 119307280507029) (lf 8265096191712208519192) (lf 119307280507029) (lf 119307280507029)) (node (lf 2056347) (lf 698140415144149006) (lf 2056347) (lf 2056347)) (node (lf 7852630117) (lf 114358739402766) (lf 7852630117) (lf 7852630117)) (lf 3293511))))) (node (node (node (node (node (lf 90119) (lf 3359063) (lf 90119) (lf 90119)) (node (lf 119307280490633) (lf 139648178307096) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362575901) (lf 747682759824424974) (lf 4362575901) (lf 4362575901)) (node (lf 6778560549) (lf 828740400520232974) (lf 6778560549) (lf 6778560549))) (node (node (lf 13745036271623) (lf 963877532305375248) (lf 13745036271623) (lf 13745036271623)) (node (lf 100616656707719) (lf 918828893258481708) (lf 100616656707719) (lf 100616656707719)) (node (lf 125908377247941) (lf 1098963531296833558) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248936145) (lf 118760544075846) (lf 17248936145) (lf 17248936145))) (node (node (lf 3154370575) (lf 864786796906020910) (lf 3154370575) (lf 3154370575)) (node (lf 91277957943850287122137102) (lf 9371765740242601426990) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 15101206673) (lf 138001863180336) (lf 15101206673) (lf 15101206673)) (lf 140753999134904)) (node (node (lf 117108257235077) (lf 11275468816) (lf 117108257235077) (lf 117108257235077)) (node (lf 93696104730989123407757334) (lf 16845438984) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1777817) (lf 1071971070926241872) (lf 1777817) (lf 1777817)) (lf 3391773))) (node (node (node (lf 1597579) (lf 3211625) (lf 1597579) (lf 1597579)) (node (lf 103364630364308) (lf 9371720694350722990108) (lf 103364630364308) (lf 103364630364308)) (node (lf 4228309039) (lf 1071941932995690510) (lf 4228309039) (lf 4228309039)) (node (lf 6912794663) (lf 738671705970737172) (lf 6912794663) (lf 6912794663))) (node (node (lf 10268778629) (lf 13087473688) (lf 10268778629) (lf 10268778629)) (node (lf 101166412513444) (lf 918839888374759488) (lf 101166412513444) (lf 101166412513444)) (node (lf 14027366537) (lf 14496784472) (lf 14027366537) (lf 14027366537)) (node (lf 2007157) (lf 135255768875116) (lf 2007157) (lf 2007157))) (node (node (lf 9346855575561) (lf 12885450816) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 134704738771141) (lf 140754333728816) (lf 134704738771141) (lf 134704738771141)) (lf 9445881521099197104318)) (node (node (lf 30238650327059) (lf 8265006115321614434320) (lf 30238650327059) (lf 30238650327059)) (node (lf 35737953542169) (lf 1130533257969762312) (lf 35737953542169) (lf 35737953542169)) (node (lf 630813) (lf 138004682096744) (lf 630813) (lf 630813)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3449251) (lf 11074084997) (lf 11074084997)) (node (lf 319523) (lf 112160655638556) (lf 319523) (lf 319523)) (node (lf 9371810785588483047582) (lf 1130511268542185492) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 15906726059) (lf 108862657576996) (lf 15906726059) (lf 15906726059))) (node (node (lf 42333143932939) (lf 783713201077731358) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055082509) (lf 1144037461929738336) (lf 26941055082509) (lf 26941055082509)) (node (lf 7315497029) (lf 891802896575283236) (lf 7315497029) (lf 7315497029)) (node (lf 69826975260727) (lf 972867686445547556) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 114908697059465) (lf 17046986878) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337380) (lf 7896161326730020814902) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804250415303) (lf 936856485035114564) (lf 135804250415303) (lf 135804250415303)) (lf 17248821441)) (node (node (lf 118209782145171) (lf 6420178589958019465240) (lf 118209782145171) (lf 118209782145171)) (node (lf 12416622761) (lf 747682759690207244) (lf 12416622761) (lf 12416622761)) (node (lf 140752589619408) (lf 81372987424776) (lf 140752589619408) (lf 140752589619408)) (lf 3408183))) (node (node (node (lf 4764852231) (lf 734172510832263184) (lf 4764852231) (lf 4764852231)) (node (lf 125906229502117) (lf 9371729702649489375262) (lf 125906229502117) (lf 125906229502117)) (node (lf 140750441906360) (lf 747682760361295894) (lf 140750441906360) (lf 140750441906360)) (node (lf 15906480301) (lf 14496235568) (lf 15906480301) (lf 15906480301))) (node (node (lf 112710479126669) (lf 116561320149076) (lf 112710479126669) (lf 112710479126669)) (node (lf 1062952877763674276) (lf 112161729380396) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 183625824469062) (lf 1130517866820010022) (lf 183625824469062) (lf 183625824469062)) (lf 140204310421687)) (node (node (lf 15944596496403) (lf 7084252365015470014480) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759972) (lf 123158993305676) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 53332287332377) (lf 972886381565771846) (lf 53332287332377) (lf 53332287332377)) (lf 3326217)) (node (node (lf 48932092846103) (lf 98966247473176) (lf 48932092846103) (lf 48932092846103)) (node (lf 1548443) (lf 1062934733606715404) (lf 1548443) (lf 1548443)) (node (lf 1892515) (lf 135249326424076) (lf 1892515) (lf 1892515)) (lf 3506497)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211609) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 972878684850667668) (lf 7895918118056491204636) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559221) (lf 882790748645785614) (lf 12953559221) (lf 12953559221)) (node (lf 16443547845) (lf 972855591817641998) (lf 16443547845) (lf 16443547845))) (node (node (lf 1188963496839159814) (lf 734172511369134104) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 127005875364007) (lf 918829992770109486) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027736550504384708614) (lf 11141341222) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15973843152) (lf 118761215164496) (lf 15973843152) (lf 15973843152))) (node (node (lf 87420906365063) (lf 13087653934) (lf 87420906365063) (lf 87420906365063)) (node (lf 855780147877691534) (lf 7822338317239982850094) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16309215443) (lf 138002668585008) (lf 16309215443) (lf 16309215443)) (lf 140753864687800)) (node (node (lf 117110136348821) (lf 94567664025616) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 85221278351368) (lf 135802102669463) (lf 135802102669463)) (node (lf 1826971) (lf 1153035864219058256) (lf 1826971) (lf 1826971)) (lf 3473695))) (node (node (node (lf 1089541) (lf 3342697) (lf 1089541) (lf 1089541)) (node (lf 1288063580368977934) (lf 8264925057125391384604) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 8523341871) (lf 1130538755930636302) (lf 8523341871) (lf 8523341871)) (node (lf 16577781959) (lf 108861718052886) (lf 16577781959) (lf 16577781959))) (node (node (lf 11342585993) (lf 878296495806578716) (lf 11342585993) (lf 11342585993)) (node (lf 1400875) (lf 12886278208) (lf 1400875) (lf 1400875)) (node (lf 972891882010476680) (lf 15838961772) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13724904574675183108148) (lf 7305658340891777351716) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 44531361898505) (lf 13691543628) (lf 44531361898505) (lf 44531361898505)) (node (lf 16308936883) (lf 7896161325630509187124) (lf 16308936883) (lf 16308936883)) (node (lf 1098997070630109380) (lf 1130512370469748792) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 211114890608736)) (node (node (lf 84023517546408279781031942) (lf 9371864802941729341456) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107974297) (lf 1130537656016338952) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114587351) (lf 140754333728872) (lf 17114587351) (lf 17114587351)) (lf 3359023))) (node (node (node (lf 13221601413) (lf 3359103) (lf 13221601413) (lf 13221601413)) (node (lf 1466531) (lf 117658213859356) (lf 1466531) (lf 1466531)) (node (lf 70922862534705) (lf 1130517865612050452) (lf 70922862534705) (lf 70922862534705)) (node (lf 1941613) (lf 130852890460196) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 864780749256523806) (lf 42334217805837) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 8264925065921484406828) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724033677) (lf 1062939682415673380) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826975031351) (lf 972878680487821360) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 936828446616682632) (lf 756688309945827344) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 99517816152213) (lf 139650191573046) (lf 99517816152213) (lf 99517816152213)) (node (lf 122609976533143) (lf 138001863475268) (lf 122609976533143) (lf 122609976533143)) (lf 3219847)) (node (node (lf 118209782145159) (lf 954855490180513816) (lf 118209782145159) (lf 118209782145159)) (node (lf 12953526425) (lf 828747552983023628) (lf 12953526425) (lf 12953526425)) (node (lf 876647) (lf 130851011411976) (lf 876647) (lf 876647)) (lf 3178809))) (node (node (node (lf 9597689991) (lf 92369916657680) (lf 9597689991) (lf 9597689991)) (node (lf 8412526040113757855906) (lf 7527091324072197799966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1630403) (lf 882790749182656534) (lf 1630403) (lf 1630403)) (node (lf 69826438324271) (lf 16375513136) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 112711552835717) (lf 1376419) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062952877763625100) (lf 116559775957036) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 183625824387086) (lf 137999850209318) (lf 183625824387086) (lf 183625824387086)) (lf 9372058511608756486326)) (node (node (lf 46732801187861) (lf 756691608480759824) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424645268) (lf 139652204838996) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14564384981) (lf 1062958374113345606) (lf 14564384981) (lf 14564384981)) (lf 3162383)) (node (node (lf 48932092846089) (lf 100065759117336) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564827) (lf 1098963530625744908) (lf 1564827) (lf 1564827)) (node (lf 1990819) (lf 6789077437138304417806) (lf 1990819) (lf 1990819)) (lf 3195205)))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 1335429) (lf 1335429)) (node (lf 1286299) (lf 11275567132) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 936833944174329870) (lf 12685058205) (lf 12685058205)) (node (lf 7449944167) (lf 101165002326036) (lf 7449944167) (lf 7449944167))) (node (node (lf 9731907719) (lf 783715955561054232) (lf 9731907719) (lf 9731907719)) (node (lf 8486285992611741450374) (lf 1144009974139043886) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035945575395639430) (lf 12349300792) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990771) (lf 14496366680) (lf 1990771) (lf 1990771))) (node (node (lf 96217938911367) (lf 13087703092) (lf 96217938911367) (lf 96217938911367)) (node (lf 1071961176664227982) (lf 9371900848231422787630) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 16845176880) (lf 1744981) (lf 1744981)) (lf 2089087)) (node (node (lf 7822230220957885309074) (lf 7895990169053459496976) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9076653869361651925158) (lf 882790748243132424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 2056395) (lf 1071975468972752984) (lf 2056395) (lf 2056395)) (lf 3195173))) (node (node (node (lf 4630585349) (lf 3285391) (lf 4630585349) (lf 4630585349)) (node (lf 1288063580368977934) (lf 7896017197248293535772) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 12953575583) (lf 10403086356) (lf 12953575583) (lf 12953575583)) (node (lf 197919140266084) (lf 130851950936086) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1197980591564357643) (lf 954852741669879836) (lf 1197980591564357643) (lf 1197980591564357643)) (node (lf 15772000427) (lf 963886879764824148) (lf 15772000427) (lf 15772000427)) (node (lf 118761216049288) (lf 16846323828) (lf 118761216049288) (lf 118761216049288)) (node (lf 134706483601589) (lf 891802890870849572) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 44533509398541) (lf 14227767363) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929043885775664726162) (lf 123157382692916) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1098997070629994644) (lf 138001058168888) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17249067233)) (node (node (lf 87421443301511) (lf 139647641436176) (lf 87421443301511) (lf 87421443301511)) (node (lf 12953526455) (lf 698136016963354636) (lf 12953526455) (lf 12953526455)) (node (lf 8657838169) (lf 1153059509154873452) (lf 8657838169) (lf 8657838169)) (lf 3522863))) (node (node (node (lf 7231862348606289805445) (lf 3473791) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773348927598900822020) (lf 1008898686111711262) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11806492703664705601584) (lf 137998642249748) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 13429720636300764741676) (lf 118758396592166) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95117487743115) (lf 10603749406) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307602444) (lf 7822230229749414133804) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 936861435992506508) (lf 91269867372582) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16577880247) (lf 1098979471933243440) (lf 16577880247) (lf 16577880247))) (node (node (lf 1204243) (lf 7084234350616960499728) (lf 1204243) (lf 1204243)) (node (lf 103916265447573) (lf 116561118134336) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061571222) (lf 1130534361507938372) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3449251)) (node (node (lf 7896026202252887867526) (lf 1144006674530418712) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 499763) (lf 891797947766325260) (lf 499763) (lf 499763)) (node (lf 106994141370981130044981282) (lf 90169349013516) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3473723))) (node (node (node (lf 10134610055) (lf 878296495001272336) (lf 10134610055) (lf 10134610055)) (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 11953940565911115702338) (lf 936833944711200790) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 17114718439) (lf 12348883000) (lf 17114718439) (lf 17114718439))) (node (node (lf 7527046280383705464964) (lf 810742501865848876) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 61026184060943) (lf 9371954890327439704108) (lf 61026184060943) (lf 61026184060943)) (node (lf 6510223377) (lf 1130534359494672422) (lf 6510223377) (lf 6510223377)) (lf 17249001689)) (node (node (lf 117108257235091) (lf 9371657637358869921808) (lf 117108257235091) (lf 117108257235091)) (node (lf 65424767508519) (lf 698134917183275016) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384921) (lf 1098987171132375110) (lf 14564384921) (lf 14564384921)) (lf 3522833)) (node (node (lf 10330573028832560971784) (lf 7896125281440327368728) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 2056371) (lf 1153059502712422412) (lf 2056371) (lf 2056371)) (node (lf 7852597349) (lf 9529851918) (lf 7852597349) (lf 7852597349)) (lf 3162439)))) (node (node (node (node (lf 1335431) (lf 3539297) (lf 1335431) (lf 1335431)) (node (lf 1286173) (lf 7084324429206577840156) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 85221681463310) (lf 4362592311) (lf 4362592311)) (node (lf 7449927751) (lf 130851816718356) (lf 7449927751) (lf 7449927751))) (node (node (lf 84122371432581) (lf 954852741401444376) (lf 84122371432581) (lf 84122371432581)) (node (lf 92919941079177) (lf 864791195288076342) (lf 92919941079177) (lf 92919941079177)) (node (lf 14564335815) (lf 13288824902) (lf 14564335815) (lf 14564335815)) (node (lf 16443662515) (lf 140751984918616) (lf 16443662515) (lf 16443662515))) (node (node (lf 783713206245908618) (lf 12215148598) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 35737416605713) (lf 139649654702126) (lf 35737416605713) (lf 35737416605713)) (node (lf 7852433477) (lf 134150821412912) (lf 7852433477) (lf 7852433477)) (lf 1720444884563640382)) (node (node (lf 1237015) (lf 98965710602256) (lf 1237015) (lf 1237015)) (node (lf 1515577) (lf 1130517864806744072) (lf 1515577) (lf 1515577)) (node (lf 794701) (lf 1153059507812696152) (lf 794701) (lf 794701)) (lf 3326245))) (node (node (node (lf 4630683653) (lf 3277173) (lf 4630683653) (lf 4630683653)) (node (lf 999903581552459926) (lf 100066027552796) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325175) (lf 85222083657748) (lf 17114325175) (lf 17114325175)) (node (lf 24160051302) (lf 738672805482364950) (lf 24160051302) (lf 24160051302))) (node (node (lf 11476787339) (lf 107213659291678) (lf 11476787339) (lf 11476787339)) (node (lf 1417261) (lf 1008923975550238806) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 747687708499165220) (lf 1679437) (lf 1679437)) (node (lf 134705544077493) (lf 1153011673150652452) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10035389090457605750792) (lf 15033172003) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 8265006136212335362102) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426915254295) (lf 1130537659237564472) (lf 65426915254295) (lf 65426915254295)) (lf 141304358772929)) (node (node (lf 118207768879239) (lf 7084252369413516525592) (lf 118207768879239) (lf 118207768879239)) (node (lf 106115288703145) (lf 698140415009931276) (lf 106115288703145) (lf 106115288703145)) (node (lf 123710025179345) (lf 1153059509289091182) (lf 123710025179345) (lf 123710025179345)) (lf 3309873))) (node (node (node (lf 2617319431) (lf 3211649) (lf 2617319431) (lf 2617319431)) (node (lf 99517145063557) (lf 94568603549726) (lf 99517145063557) (lf 99517145063557)) (node (lf 1153027620231151800) (lf 1130537656821645332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906726061) (lf 12348489776) (lf 15906726061) (lf 15906726061))) (node (node (lf 86321394720901) (lf 95668787241006) (lf 86321394720901) (lf 86321394720901)) (node (lf 103915460010125) (lf 8265006130714777223212) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747527) (lf 1130511269750145062) (lf 7449747527) (lf 7449747527)) (lf 16577781975)) (node (node (lf 12013723795) (lf 6346382602065745772560) (lf 12013723795) (lf 12013723795)) (node (lf 103915996881045) (lf 139650862661696) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1130538759554515012) (lf 1777753) (lf 1777753)) (lf 3178761)) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 1414164371881738282) (lf 972862741059141644) (lf 1414164371881738282) (lf 1414164371881738282)) (node (lf 1876163) (lf 107761535320076) (lf 1876163) (lf 1876163)) (lf 3375425))) (node (node (node (lf 13355901063) (lf 864780748316999696) (lf 13355901063) (lf 13355901063)) (node (lf 10847144912192639614982) (lf 123155906297886) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14295867589) (lf 137998776467478) (lf 14295867589) (lf 14295867589)) (node (lf 140203773452463) (lf 114362363281476) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1171471) (lf 918841537910636588) (lf 1171471) (lf 1171471)) (node (lf 61026049777679) (lf 7527091332868290822190) (lf 61026049777679) (lf 61026049777679)) (node (lf 15101206733) (lf 1130538757541249062) (lf 15101206733) (lf 15101206733)) (lf 17248985273)) (node (node (lf 86321931657349) (lf 918826692624613392) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 698139315229851656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 14564368537) (lf 1153059506604736582) (lf 14564368537) (lf 14564368537)) (lf 3424537)) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 9224227824150015983770) (lf 1130485979371716622) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 7315693637) (lf 9530310670) (lf 7315693637) (lf 7315693637)) (lf 3342663))))) (node (node (node (node (node (lf 155655) (lf 3424599) (lf 155655) (lf 155655)) (node (lf 119309428007061) (lf 6346391615862070296604) (lf 119309428007061) (lf 119309428007061)) (node (lf 4094074925) (lf 1130494775464869902) (lf 4094074925) (lf 4094074925)) (node (lf 16443613413) (lf 1062927584633159694) (lf 16443613413) (lf 16443613413))) (node (node (lf 9739988966106397196292) (lf 10939924496) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127005875314855) (lf 1008900885806055468) (lf 127005875314855) (lf 127005875314855)) (node (lf 117111747289221) (lf 1130537656955863062) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248919761) (lf 130855172161606) (lf 17248919761) (lf 17248919761))) (node (node (lf 81604190059559036492267526) (lf 918841538044854318) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 96218744414351) (lf 7527136368864564609070) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430150867) (lf 108862053597232) (lf 14430150867) (lf 14430150867)) (lf 1153056760913395896)) (node (node (lf 117110136316053) (lf 6641602564839673528336) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015777091751) (lf 738675560167014408) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827027) (lf 1130534362313244752) (lf 1827027) (lf 1827027)) (lf 3359007))) (node (node (node (lf 1335443) (lf 3228009) (lf 1335443) (lf 1335443)) (node (lf 103364630364300) (lf 7084333436405832597532) (lf 103364630364300) (lf 103364630364300)) (node (lf 4228309023) (lf 1130534357884059662) (lf 4228309023) (lf 4228309023)) (node (lf 16577847527) (lf 90170020102166) (lf 16577847527) (lf 16577847527))) (node (node (lf 11342520453) (lf 92369916755996) (lf 11342520453) (lf 11342520453)) (node (lf 92919873962120) (lf 954868685393788992) (lf 92919873962120) (lf 92919873962120)) (node (lf 14564237449) (lf 16846094424) (lf 14564237449) (lf 14564237449)) (node (lf 1675403390463279188) (lf 135255903092846) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 26939175854093) (lf 13087801408) (lf 26939175854093) (lf 26939175854093)) (node (lf 3691421747) (lf 105565196386356) (lf 3691421747) (lf 3691421747)) (node (lf 119311307415701) (lf 882806692436803640) (lf 119311307415701) (lf 119311307415701)) (lf 9408965512754617893054)) (node (node (lf 47832446984211) (lf 105562780467216) (lf 47832446984211) (lf 47832446984211)) (node (lf 1405154423445291032) (lf 1071941932593037320) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101321431) (lf 138005084799080) (lf 15101321431) (lf 15101321431)) (lf 3375405))) (node (node (node (lf 13221568645) (lf 3187075) (lf 13221568645) (lf 13221568645)) (node (lf 1351843) (lf 9371864809538799108124) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 891797948303196180) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 114360215797796) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740957921293) (lf 878297595452440606) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416805) (lf 17047027838) (lf 59926672416805) (lf 59926672416805)) (node (lf 59928551661581) (lf 1130512369127571492) (lf 59928551661581) (lf 59928551661581)) (node (lf 65428660084791) (lf 1071946878650482724) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 114908697043081) (lf 17046683715) (lf 114908697043081) (lf 114908697043081)) (node (lf 93091568025198314593337364) (lf 116560447045686) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311441649815) (lf 972885282054144068) (lf 119311441649815) (lf 119311441649815)) (lf 3162371)) (node (node (lf 100615985488007) (lf 86871619387416) (lf 100615985488007) (lf 100615985488007)) (node (lf 12416622745) (lf 1130494775330652172) (lf 12416622745) (lf 12416622745)) (node (lf 843877) (lf 9127198728) (lf 843877) (lf 843877)) (lf 3424567))) (node (node (node (lf 2617434119) (lf 878287698908119056) (lf 2617434119) (lf 2617434119)) (node (lf 125905692565637) (lf 8264952079822667284510) (lf 125905692565637) (lf 125905692565637)) (node (lf 565315) (lf 1130494776001740822) (lf 565315) (lf 565315)) (node (lf 1067481769849749676) (lf 852016) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 112711552868493) (lf 117659019165731) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 9371864818334892130348) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 183623811121166) (lf 972868789379727398) (lf 183623811121166) (lf 183623811121166)) (lf 140204310323415)) (node (node (lf 29139004497941) (lf 8264843985735028801552) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424759956) (lf 139651667968076) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1549291054346977364) (lf 1130522267014070342) (lf 1549291054346977364) (lf 1549291054346977364)) (lf 3457291)) (node (node (lf 31337759285257) (lf 7527091320773662916632) (lf 31337759285257) (lf 31337759285257)) (node (lf 2056381) (lf 1130533258238197772) (lf 2056381) (lf 2056381)) (node (lf 1990891) (lf 140746884644876) (lf 1990891) (lf 1990891)) (lf 3522881)))) (node (node (node (node (lf 1106053) (lf 3277145) (lf 1106053) (lf 1106053)) (node (lf 7969822186296669536392) (lf 86871887822876) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12953559213) (lf 1130511268139532302) (lf 12953559213) (lf 12953559213)) (node (lf 16443547813) (lf 82473304375316) (lf 16443547813) (lf 16443547813))) (node (node (lf 1188963496839159812) (lf 878288798956634136) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 127005338427527) (lf 954858789789138990) (lf 127005338427527) (lf 127005338427527)) (node (lf 15503909063) (lf 16845684774) (lf 15503909063) (lf 15503909063)) (node (lf 140753462198480) (lf 13959495760) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 96216999387271) (lf 954862087988478004) (lf 96216999387271) (lf 96216999387271)) (node (lf 1071961176664260774) (lf 8265060175009817395246) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134419) (lf 118757658394672) (lf 14430134419) (lf 14430134419)) (lf 2089211)) (node (node (lf 117110136283269) (lf 6715398548333900709904) (lf 117110136283269) (lf 117110136283269)) (node (lf 135801968418967) (lf 137997836484616) (lf 135801968418967) (lf 135801968418967)) (node (lf 1728715) (lf 1153059507275825232) (lf 1728715) (lf 1728715)) (lf 3490079))) (node (node (node (lf 872488965) (lf 3195245) (lf 872488965) (lf 872488965)) (node (lf 157232243326990) (lf 95667980976156) (lf 157232243326990) (lf 157232243326990)) (node (lf 8523341855) (lf 1153059502846640142) (lf 8523341855) (lf 8523341855)) (node (lf 16577781927) (lf 114359276273686) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342651529) (lf 878297595318222876) (lf 11342651529) (lf 11342651529)) (node (lf 3154485291) (lf 954875282463555660) (lf 3154485291) (lf 3154485291)) (node (lf 114362498449544) (lf 16846258284) (lf 114362498449544) (lf 114362498449544)) (node (lf 1675403389523623988) (lf 8781397866791225835556) (lf 1675403389523623988) (lf 1675403389523623988))) (node (node (lf 44533509398543) (lf 13690830915) (lf 44533509398543) (lf 44533509398543)) (node (lf 12282388627) (lf 8265096207105371308084) (lf 12282388627) (lf 12282388627)) (node (lf 972894631594852500) (lf 936849887965347896) (lf 972894631594852500) (lf 972894631594852500)) (lf 211114890608704)) (node (node (lf 87421443301523) (lf 116557896908816) (lf 87421443301523) (lf 87421443301523)) (node (lf 12416639157) (lf 1107970729612066824) (lf 12416639157) (lf 12416639157)) (node (lf 14967038111) (lf 1071986464089030764) (lf 14967038111) (lf 14967038111)) (lf 3408175))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 11806208975238779568176) (lf 972862741596012564) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 59930162339885) (lf 135250937036836) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 80999653353768227677749252) (lf 918821190502998046) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 90673421238059478307651620) (lf 95669054717996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306155323533) (lf 1071946881670430756) (lf 130306155323533) (lf 130306155323533)) (node (lf 13798700558169410289718) (lf 101162049536048) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 114358941237388) (lf 6346364587667236257808) (lf 114358941237388) (lf 114358941237388)) (node (lf 134702322573477) (lf 8265060184905422045248) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116066455) (lf 1062957274601717828) (lf 135804116066455) (lf 135804116066455)) (lf 3285391)) (node (node (lf 6715326495144419672198) (lf 963862689435271192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12416524441) (lf 1130504670935449612) (lf 12416524441) (lf 12416524441)) (node (lf 942183) (lf 135249057988616) (lf 942183) (lf 942183)) (lf 3277113))) (node (node (node (lf 10134560903) (lf 107213659176976) (lf 10134560903) (lf 10134560903)) (node (lf 8412490009117514285188) (lf 8264961087021922041886) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1663171) (lf 1130511268676403222) (lf 1663171) (lf 1663171)) (node (lf 8523735087) (lf 16509747248) (lf 8523735087) (lf 8523735087))) (node (node (lf 112711552966797) (lf 1597608) (lf 112711552966797) (lf 112711552966797)) (node (lf 1433647) (lf 9371900847131911159852) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1062940781927301158) (lf 1712209) (lf 1712209)) (lf 17249001717)) (node (node (lf 83418980732527781374738436) (lf 6420178585559972954128) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499191) (lf 123159664394326) (lf 1499191) (lf 1499191)) (node (lf 14564384981) (lf 1130533262130511942) (lf 14564384981) (lf 14564384981)) (lf 3375377)) (node (node (lf 10330428896601853558792) (lf 7527136356769936703512) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 2056383) (lf 1130537656284774412) (lf 2056383) (lf 2056383)) (node (lf 8929278100447367282850) (lf 7674521152677973508110) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227973)))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 1597573) (lf 1597573)) (node (lf 1302683) (lf 6420241642551826022428) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 1130517865209397262) (lf 12684992669) (lf 12684992669)) (node (lf 7986815079) (lf 114359142055956) (lf 7986815079) (lf 7986815079))) (node (node (lf 92919001325703) (lf 810737553325326360) (lf 92919001325703) (lf 92919001325703)) (node (lf 8486322021408760414342) (lf 954862088324022324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14027382981) (lf 16845832248) (lf 14027382981) (lf 14027382981)) (node (lf 7986913395) (lf 130856380121176) (lf 7986913395) (lf 7986913395))) (node (node (lf 6420178585566483398790) (lf 864791194952532022) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 35737416622125) (lf 117659421818926) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327403610181) (lf 129752774836272) (lf 64327403610181) (lf 64327403610181)) (lf 70927023792239)) (node (node (lf 7822230218758660702340) (lf 8264925050528321617936) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925142) (lf 1130511267736879112) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1663131) (lf 1130534362850115672) (lf 1663131) (lf 1663131)) (lf 3227941))) (node (node (node (lf 2483134469) (lf 3482023) (lf 2483134469) (lf 2483134469)) (node (lf 105014031999119) (lf 8264952078723155656732) (lf 105014031999119) (lf 105014031999119)) (node (lf 17114341567) (lf 738675560972320788) (lf 17114341567) (lf 17114341567)) (node (lf 197919140266084) (lf 134150485868566) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 9597722763) (lf 10940022812) (lf 9597722763) (lf 9597722763)) (node (lf 11745452171) (lf 1008922876038611028) (lf 11745452171) (lf 11745452171)) (node (lf 15772262603) (lf 16510050422) (lf 15772262603) (lf 15772262603)) (node (lf 16443547861) (lf 972867685371478052) (lf 16443547861) (lf 16443547861))) (node (node (lf 44533509398537) (lf 14228676692) (lf 44533509398537) (lf 44533509398537)) (node (lf 1482805) (lf 9371954894725486215220) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1130533261190987832) (lf 1761367) (lf 1761367)) (lf 17249067201)) (node (node (lf 100615985504407) (lf 5829873772398985314328) (lf 100615985504407) (lf 100615985504407)) (node (lf 101717107875993) (lf 1130481581190922252) (lf 101717107875993) (lf 101717107875993)) (node (lf 8657838161) (lf 1130537662861443182) (lf 8657838161) (lf 8657838161)) (lf 3178801))) (node (node (node (lf 1105927) (lf 3506559) (lf 1105927) (lf 1105927)) (node (lf 99517413531813) (lf 11275583518) (lf 99517413531813) (lf 99517413531813)) (node (lf 11806492703664705568816) (lf 1130533258775068692) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1639370194860736556) (lf 130853024677926) (lf 1639370194860736556) (lf 1639370194860736556))) (node (node (lf 112709673787531) (lf 13087522846) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119232770189) (lf 98967589650476) (lf 95119232770189) (lf 95119232770189)) (node (lf 1062963875027697804) (lf 137999849750566) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17114783975) (lf 1107986671322202160) (lf 17114783975) (lf 17114783975))) (node (node (lf 10134659219) (lf 83572547584016) (lf 10134659219) (lf 10134659219)) (node (lf 101716973625493) (lf 117660629778496) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 1098986071620747332) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3482023)) (node (node (lf 7896026205551489900678) (lf 6641602569237720039448) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 499755) (lf 1130512367516958732) (lf 499755) (lf 499755)) (node (lf 1892581) (lf 91268860657676) (lf 1892581) (lf 1892581)) (lf 3506491))) (node (node (node (lf 11208351879) (lf 783715955024183312) (lf 11208351879) (lf 11208351879)) (node (lf 10846928735012479320070) (lf 112160789856286) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 11953868503918561476612) (lf 1130517865746268182) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911023) (lf 135252279214136) (lf 16040911023) (lf 16040911023))) (node (node (lf 7527046286980976582794) (lf 864785697394393132) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 25841409253391) (lf 139649520484396) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750395921) (lf 1098969578946330662) (lf 53331750395921) (lf 53331750395921)) (lf 17249001657)) (node (node (lf 99516339626131) (lf 774711504548495376) (lf 99516339626131) (lf 99516339626131)) (node (lf 30239992635415) (lf 1130480481410842632) (lf 30239992635415) (lf 30239992635415)) (node (lf 14564384921) (lf 1130537660177088582) (lf 14564384921) (lf 14564384921)) (lf 3195157)) (node (node (lf 84122774184073) (lf 112160387203096) (lf 84122774184073) (lf 84122774184073)) (node (lf 1400987) (lf 698139315632504846) (lf 1400987) (lf 1400987)) (node (lf 7047258181) (lf 101164599672846) (lf 7047258181) (lf 7047258181)) (lf 3211591)))) (node (node (node (node (lf 1597575) (lf 3162467) (lf 1597575) (lf 1597575)) (node (lf 1279055281468375052) (lf 7527046286976412385308) (lf 1279055281468375052) (lf 1279055281468375052)) (node (lf 4362592303) (lf 137998239596558) (lf 4362592303) (lf 4362592303)) (node (lf 7449927719) (lf 134150351650836) (lf 7449927719) (lf 7449927719))) (node (node (lf 92918464454789) (lf 963877532842246168) (lf 92918464454789) (lf 92918464454789)) (node (lf 101716168335497) (lf 918834390816620598) (lf 101716168335497) (lf 101716168335497)) (node (lf 14027382921) (lf 16845946950) (lf 14027382921) (lf 14027382921)) (node (lf 16577880275) (lf 15972810856) (lf 16577880275) (lf 16577880275))) (node (node (lf 783713206245908614) (lf 12214362166) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1369121227842879504) (lf 7527091336166825705524) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 64327135043605) (lf 138005084799024) (lf 64327135043605) (lf 64327135043605)) (lf 9445881521099734106334)) (node (node (lf 30238650343447) (lf 7084369458605781860368) (lf 30238650343447) (lf 30238650343447)) (node (lf 35737953558581) (lf 1130522262853320712) (lf 35737953558581) (lf 35737953558581)) (node (lf 794653) (lf 129752774836328) (lf 794653) (lf 794653)) (lf 3162407))) (node (node (node (lf 4630814725) (lf 3309941) (lf 4630814725) (lf 4630814725)) (node (lf 999903581552459918) (lf 8265006121918684200988) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 12819226783) (lf 828747553519894548) (lf 12819226783) (lf 12819226783)) (node (lf 24160051300) (lf 9445561710542689075222) (lf 24160051300) (lf 24160051300))) (node (node (lf 13624270987) (lf 774708756708950046) (lf 13624270987) (lf 13624270987)) (node (lf 26941055131685) (lf 14362673238) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162629) (lf 90170355744804) (lf 59928820162629) (lf 59928820162629)) (node (lf 1103514964915290292) (lf 8781478931584518651940) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10035389090457605734408) (lf 15033720928) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864341) (lf 105565330604086) (lf 64325255864341) (lf 64325255864341)) (node (lf 65426780905495) (lf 1130538758749208632) (lf 65426780905495) (lf 65426780905495)) (lf 2105569)) (node (node (lf 118209782161559) (lf 7895909108658213191704) (lf 118209782161559) (lf 118209782161559)) (node (lf 106115288703129) (lf 1130485979237498892) (lf 106115288703129) (lf 106115288703129)) (node (lf 1153045214564909264) (lf 1153059509691744372) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3391797))) (node (node (node (lf 4764803079) (lf 3244417) (lf 4764803079) (lf 4764803079)) (node (lf 125906229469349) (lf 7084333437505344225310) (lf 125906229469349) (lf 125906229469349)) (node (lf 1153027620231151800) (lf 1130538756333289492) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 130307900154029) (lf 13153894448) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 95117487743109) (lf 107214062026798) (lf 95117487743109) (lf 95117487743109)) (node (lf 130304812884133) (lf 105564659515436) (lf 130304812884133) (lf 130304812884133)) (node (lf 5436399631) (lf 891803996086911014) (lf 5436399631) (lf 5436399631)) (lf 16577781943)) (node (node (lf 14161207443) (lf 6420169578360718196752) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460773) (lf 116561923440716) (lf 134702859460773) (lf 134702859460773)) (node (lf 53332287348821) (lf 1153059506470518852) (lf 53332287348821) (lf 53332287348821)) (lf 3211529)) (node (node (lf 48929945346069) (lf 6715398552731947221016) (lf 48929945346069) (lf 48929945346069)) (node (lf 1564861) (lf 1130522263121756172) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 114358605185036) (lf 1876131) (lf 1876131)) (lf 3408193))) (node (node (node (lf 13356032135) (lf 878307490117713936) (lf 13356032135) (lf 13356032135)) (node (lf 100617059377319) (lf 9371954882630858309662) (lf 100617059377319) (lf 100617059377319)) (node (lf 15369609413) (lf 1130533258909286422) (lf 15369609413) (lf 15369609413)) (node (lf 1144045712696983726) (lf 118760409858116) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 25840603766799) (lf 11544059948) (lf 25840603766799) (lf 25840603766799)) (node (lf 91276186993368266130636814) (lf 7822239238048180518958) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 14027432081) (lf 1153059504457252902) (lf 14027432081) (lf 14027432081)) (lf 16443449529)) (node (node (lf 99516339658901) (lf 954855489643642896) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855654) (lf 1130484879457419272) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 14564368537) (lf 1130522267685158992) (lf 14564368537) (lf 14564368537)) (lf 3490073)) (node (node (lf 119307280507017) (lf 9371900836136794882072) (lf 119307280507017) (lf 119307280507017)) (node (lf 1548349) (lf 10403037198) (lf 1548349) (lf 1548349)) (node (lf 7315693605) (lf 129751902421006) (lf 7315693605) (lf 7315693605)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p33813 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x404280cc24506ea09f47d0863ca02f004c00781cea02b003c0e85013848a09ec7d5808aa023186c033827c86db09740c7836986da0f841b4500f885e403638c900b9de208c279ac07f1e6940260dc85af0aa9401e0c08530a00b2c9c801c40108062b5a0ebcac30e562b1a0e9c1d70036074a800c6db1f053ffe7558e510682388a7fec247009609aa7fdc15703213fe628085811fd13fde01080db1e1d1eae41b87aa9feb186431d4ff3855e0c0a7f8c61104e50e361c8838d05493fbe05b80f0853310ec21f82989fdb10e41c94feb82ae07427f4c73f0b893bf677e83029fcf1f6c4164253848600dc16582529fcb055c0cb47778c76090c16580370eed3f8e1e58fe18e82118a7efc18d06cd3f762eb85d90cfe1a327edc0b702353f6605b81169faf02dc07a4fd582ae02dc0154fd39e3e0ff435083349e33085c78c85989fa309247e7c62f05313f361e584628fb321641ee87e90fb13f2e2d785509f930e0442987c7908a1f1a7e3c46b0c1a12242958456844f08541134fc58796116a7e1c0b701e53f0610d821501e53efe28486a29f7b20e43fb4fbb904a20e642488389f7302dc08c4fb784960acc0154fb586ea09f27d9c43308b53ec600e85ee907b11a4035848c906b20d441e4faf849218ac2f74fad84fa3eae781875c9f5302243cac7951f4f21243af4843904e1eee42187ba9f4b18e47d1c27b1f433c0c41147b7908e1eda7cfc7f5108e1d727cec01b004204627cdc5ef0e221a7c2cc4451883e114223cc46708f13e6642387f49f2f090c129469b8e221a6a7cac4670bee11e234dc69b0b313e4e19e85f9007609527c8c5f70c751f361d3879f108e1f327c7c2b1017a045a7c6cf8d026a049c6fd4f8d9ba204bc6ef4f8b82ae064a07dc5b108861c9207bc0f7002203ea782c43b1e093e2623e84d49f0f1c3c2d686eb0e453d3e213819f04613cfe215810504653cbe27c86929cc310dc38786d10e6e1c8a11ec2170479397e2d4870f0e7a275621b87248e9b150c0cdc7550f1506560ca80130335119612380450c1e0d64150827088c711941ef84628e9700343a6874a9393191c25d411f80fa047a3bec70f0da21c8c2c386a2892b21143be411f88da153c3168494810b1104393400780be04c40038e60801717e41294009939219bc4ea40078262016c71480070262048c02e805900ae37d47298e6b06160022003c1310266001c73140099e9218c4236811f03961252003c46d0262021402e805f00ae394c1248631093a12547338e650a6e125c30a8e5f00123cfc00580071c86131c28a85171c2639a47368157009e182c1b08271032e3cbc0df8f4e9f0b0eec3854f83887a1c82291c5230b3111de30a863c8017002c00084769f030cc41fe4f7f8d761c227bec32907293dee0288196901f211c411474f8e9e203c2b44f7982ae0752393c70f0e4d1f3e41a87ce9e5f18c4236813100b2015c6fa830b092a39ac733849d0a9e39bc79784c7001239a4721829b0d0e1c2a7bbc46b048e014c0154f758a0e16627b9c5150ad13dc67b6863a907f0ac417147518ea220fa7b7cc27184a16627b6cf6b104905be40887f0800f1464003800102dd3dae4248794901b055c3cec04f06c2065a004c6150bee00240008f3f0c76032c3bbc82d04a61d4e3a9879c8183086c06044778bee18ec795847a82df15a423b880d109203243bb816e9ed320d44074f679e52302234ec34f0c1e1a7435f4f5784b200aa3c3cf570f0d3d9633483129ec7139c780c7570f19200678088009e5f185c7974f618e1e0a64315862f0e4d3d7e31782969ebb092414c4f5b82ae073a7acc41704491ffe3ff8f57909e204a7aac18b02f200aa7a9c175030a00aa7a8c2b106253d3e7308f491ca53d3623684949e9711b431884949e93092431882989e8f10442304f458e6a1cdc5ac4f438a0e14ca7a0c7ef0ed7210c3b54f3f8c2a3cba79ec5851dc13cce10a8f329e77213c3ff4831908620c279cc66515e5217e421885e9e6f21243f64f358c620a5a404c00b000217f432a84791062210c3f74805909e20123abc75710011ea642587a8900f206c40447558eaa201a799c411044d3cc63f888110f3511de005800108ee15a43f6884910191c8638787209e5f002c00085f708f23cb631d8f2b8fda21244124f29842e086c08c4f2785620c3a792c18f090e14d2791c3d507013c8607582269e3f092c12683fc9e3b0ac41744f0b883a3c2a3c2c7570ee204ea3b9c84b0f091d663f2813b0eb21dca78dc25708260b8a78cc15f04793c5e1a387df0f7f212c3df4f1586523c4e158841307f93c4620a817f08ad3c3e1138223082a065a786c30307b60e02785c32707013c261db82109e0f061c1094f05842e06dc11e4f03908e1e7a40fc0ff1be9047608e8019023d1f9e42c84510eb71d6c3f347b58eb61ed23a4c749103e175277ecefd0e353c0641b88549dff0c0c77ec8550f6320dc3d847ad909e1eb277dc157005508fe10b823e9df3141c2984ef780da046277ac7dd1de7213c3c34ef190ae1e3e40d878e909b213c4264eef87c20e52776c3bd081a116a775c41305c93ba622a8ee7909a213c3ee4ee5842a03bc22cc417044d089610a81810449115e10a822487a711641e984569dc710841184ee1815e084a76fc4b709a53b761d1841d08ad3b6e32583f70b31) (ReplayFast.packedGroup 6 0x3afe3158f5c9d6f055c84a8fea9d6b0c2c7d14eb388760e5a6f9c8251e6e13cc7ca46458bee3aca16dc06920e501860308df281730b6c32280b89d5f0cc47df4ead857217ba030d0b700c139162958488817302e415d40619c8a01840388f4a9c9710d4230406180c237ca712c6bb0a59018685b806081a317f40598039059203447a0847880c3391c0308ead00e63aba2b3c52d032d01860308eb709423ad2030c5671c8e3ad4039849b0aba392c0308e248acf391c75a80730936159a75bceb70c7e3b1275aceb50c7e3b0a75ec4bf1f293aee21e83fc9d730f8c1134eb39e5a40b2407c43308bd15ae3148f4c8acf018c2708ec71e9a18b43148ec91d82429475f406180c2186c31f8eb71d6617dc7c8880f04fa20a475d8f690de63ae428b86f71d7a16e42b581a30acd38f684d90709c4b18fc75b8e251d6518fe31f90709c4b186c03185f71f22420413e882306de3c0c8388e3d20863892864cf37218f209431e50c58886430e2d8823e9d5f13847a686291d5d43064118ff4a17f20ac31e463f9e0618fa763c4e11e9a18a476350bd9e6e20947c850bb86de075285cc17b02c140b601c902ca16f137c72350b58c0211ea859c1a3091942c62fb8edaa15f1bd434950ad8822115a855c43504714096812863c9c4f389c72250a986560582853c52f0b1e1352852c5f71091428e1dd83988c7f208c31ec63f0b8e18f2850c5ab0475389e724853b1c4d427e2d88240a13b12e40604cc7998a331c2cc509b9f423e42846cf910bee00f44128f3708f541c60319070a0ff186c13d503b9dde1172816c4c11f29407e38686990e1540762fa863ea027034c0154fb58b5608fa7d2c74308c53e8e31582949ec317dc7fa4f0f80ba404a785c2151e1d3b6e30d8fa4909f186c7d1484b8c3618f2424c61b20fd1f3602e87cc908f01ac7da484584923d8241bc7131db5206e03d908c90330164838481180ba40ea3fdc46b203d1fa6035902c8fb711a480e400b8486002a128c24304a10956121825488eb119c23a47d7873e3c2a13bc24504ed1236234848c84f7091413d4279848a09e23e5c7e90f951e463f487908f031fa43c047758fd21dd23eac81b10311dfe40d877e8ecb1f6c3b247d390221fea05ac83701691dc641b87708f8321143e0474790961d1a3e1c84f0f851da64248768801b211c00643dd8fae0f723b3c7d507b91d1e3e983dc816b1d9c05a400d8e8e003281ec06b20790a6612482989fe3091c7f84fbf8e223efa129c5ff04a5272623789c893ab1c3c4ea4459842a11620b0c21902c11a8e38886a28577092c15d471f8e1e1c7a391c70f0e451c963878724852b092414a44bb88de12ea111c215044508a610a822884e7091c1394271848e09c2136c24704d909be123826e85230924148448988d61222325c7130c950cd612683348a2711c4289426b848e09aa11dc2170475090610b82408473085c11c4f5f80f63d7a7c3c43d1f0d03ee38780fa9e9301fc7a4509987e20fac1ca5097835e00aa84ac10900550bb634c86ec84fb186c12287a504f90b9e17383e305d9424e3708708a12301cc7a6508f807a06aa407c6170f4a40423cfc6190f3e203c7fa4f1588723c52846c15721191fd619b81968f3f0914234879f0fea09f4246836f0a6e0752846c39103a9422e25c84d69f47091423b82f31f453e9612282f31f4942260ea90878042046a842c5f50c69420e2d68084a10300f47c88f2b035541fe3d2808e9ebf09241c88f5e852709241c5862f0525411e12490468357119c2fb81aaa0e711a483950198c36406283ec07d1e9541ee03f8f4a88f7119c23d5079848a09f283bc12501113f3e03d824907223f3a79ac2491e6941d601881e9011541ce29d848ca04709148114f3587123cd2838c61b207541be05d8598a0db01e47a6506b8bee41a630a8638a0cf04c404450658bea3fd2823c62f208d418e7958ff4905b20b43b24fe79fce1d92830cfab010d14862908598905f212441747cd86ea1f34047476d908e1db282fc2c90bfa131c32a505d8f6e0c7a82dc0210241416639c90578b52170a3e8c84f0fa20f7282ac4370e7611822b4c1e90a3615a281dc24520753ed629d84690c4a3ed41b9903ca0a7092479a50518dc20e62827c06b209d3ed67da848c8f6f1edc3cf47798fd60d56423877886970d541a583fca09f40d47da808f848a023a32ac6410ca941361ad8194a09702dc091811aa0930bbc08d502d88d20dec80e903d1f6b40b43fd47ed90921fb42ac48218da217ba3f8c05f2069175642488210ba90a5e12482968ea31a9c3a887f09083211c420408f8c463ed2046c08d0002023a823c38b052d4116233803508f5410e0fc8f78a0830ae41fe4fa79f4e1fb281fc0350ab140f6122862504f93eb612281e106e63eb4046503b85e209ea81cc2ef024140de0248f8aa06b11a43108539091940ce4118638a063110c817c5b104791e9641687a4a05b20443d1502b8b12134a814c5f30c75409e31386ed0bcf179c33f50259f32208a811c2f304f5156623386010a2e11ea2abc5570b0e1562810c5070aa9407e34c860d0bdd06ae28c847a8007016c0d58003011540461bd9010905b1f6c4168636a03b188429f848c8ec73fd402f882b01160e6e408876287330e641f4839aa03701040a08fd69f27090c7c95011848a)) (q (ReplayFast.packedGroup 6 0xac23685dd17aa09bc271829d0c722ed45ba882b006a017c1cd80892483048c794426d843608647bb8bd1005a01140278b751772423431c851f10562fb41cd860f247e079c5e6829b04d948fe10d8217011a0de40918119176948f62818f288e9f14e43a7903484db0d64136523b85020a0c7a6523984fe0edc1545237854e091c01582610bdd48d632d86610bdd48ce2d786e103961552918c6dd091e19dc917c2830c6548b620e837d08a648ae3e387e0a4531c4c3238598a44f092c124830ca44b02fc05b859907ce089a240c4f9090212d2911c1c3039200aa910c5070ada14ba90fc3612409487615b8312a4270abc0819212a43710ec2d781cb0479486621d81b70471485e2d781b9047548562d781b90479484e18c8efd885a19bc77e52118876071c11c4787820213d411987870b751dd62dd813b0eea2072907c48f09554836075822885ab163c2c4855485a30b541eb82d0a41715c48fb520984fe0c428fec403062e47f2903c0a902a548163078272a4071b64385520188820c5636c85ad0e450c4618a83eb062147fe0c08222a3b710548ed51fd855e0b4a8fdc27f07311ce639c91f98cf247c28fbc1810a5d47d613f9099061d47ce0de8210a3e3110439251ef820a47b63378302a3d7039411151e98e7e170277fc66f1dfe1c728f3c17123cb143c0b043c987923f828f1c32507f9471e1e691c6877f0efc22f51e180ee0a428efc42f0e3547762d485c0a3b705fc11451d98c1609ba3dac3030f6a13a28ebc15b0d3e144a8eac38900f63d6a82bc73d20ad3d9607e8f64a3a7472c18151d18782117a8e7c60b04d9473636d8722a3971e3c3d9505989fa41628e4c27f061d471e208845ea38b039479942bf87b60afc1a251c38c1e1c228e0c733237f19e480051bd81520f3c15551bb8b0617128dcc28b1fd946de331865d0bdd46d62118718a2db1d048b64807900e150a8d9c41701c608a40b8817d012202a47db9192a3631b642458550a35f037c8d745058b0614128d7c0d5005546b612b82a2a3570ca41b351a98eae13a28d3c58909ad469614283928a0b1cfc28251a381ce054a8d0c1870a61467e22c8457009203640b8802aa33b1f1c3c5519b8cf211041878077062546662858160a32f0a2c087830ca32b0f3422d519381c608a417482e302fa182c138519184ae0d928c7c40f22d546362838552a317038c11451898e82460a7d2c3cd1f49141628285c4a30f01dc0155185812e0aaa8c1c3cd08c5460633280e705d108d60828234a2ff3c04274517d88620ed422d517b8b563c123ecc6cd064e1f628bcc431076a117a8b1c43f22c545de21787191de208ca8bac66f0e3545ce38d880109d145c61f882e4a2df063422b516d8782118a3ecc7d90e3945ae2198460a2d310cc18951678d9a1c628b2c3270fa115e62bc85c0a2c704447da47b58f6a200a403c80710ad458625d8598a2bf038c113515d876a118a135c04f04d5456e0ce86c1072d439613f830c9fd71dc43c64f9f80ba18940458f9f0919254630290e68ecf2544082894a8e970114137437980b204ac04342c383ce43943ca808c834f055c0fd80491fd502d612184690ebe1d747b58f031f323e5c81e848d05860afc1bc8377034e1d9c05a874a9df701d477d5159826e02328abc1571eed4556312827aa2a7439c0988fa882b3056419a515184e603bc0ca505b80ee3b020ecc07520b607628a7c03302623ea4894514d8116001c046514b8c363d028a4c089073620ac7fa5147806241d47d381aaa16b147c85a5145905618e28a1cf37228300d48844eb580ee3ad289fc61b0c7544f630d8f9085f7104422d42f78bf200cc30d80590ebe1d747b58f030016095440c907f20f20c9c20382f705f61f443d382d2a27700c486a5139809609ba89bc5471e991fd630287f4a26b16bc11f513382a203da898c61100a64332897c07b07120a5a896c04f0c1e0d84138454d8a9a3d32895c02f224544a62fc90e6a24f18440298488a24b42fc0465123a17e0222890c6190066447e2fc910ca23b192415d511b806a022a85fc39b217d44662fc86151ee2439a88bc5f920d144564169077805e016483b511382ae0d5c0cb511185363cd2887c02f0c2a04cc886c82d0111442e1cd882b08ed44262fb910788f644162d08478a2070b1418f51018c06439a811c61f204543fe1ab8270a1fb187c40850fb8c0a11e2878c61f005e0494878464b896e192a87cc329072d43de03a8ec4a1eb146486850f38c3e017409690f185fa43be0448fab04f543b63188294a1d73cb423c50e980da050405b8ec4a1cf00dc1628f96a1cb00f419e8254a1c700ec12a50e180ce0dcc83c50df8c1e09c286ecf6d0c7941ce8398824a1b70ca421c839690870c7c421863ca1b3104c78e50d78366058286ac51908f5434e01f85f91e5a11ea7a5c61b1e9543463028f971e6211ea867cf710015433614b829504e23c5413750cb8c2209c285dc40f08b642de1f582e8a14b1844137509b85b614ec3a7c74f0ff107f603781fd016142562fc8f70a0e73dac12a4feb8a52065a7d1c41508ad3d2e01f85f90c72209479b8f6b08f23e5c25e82bd20353d062fc863a8feb00fc23d82550a2a1fd271ec61b1c793b2602e90749d8f3c0c762903d004242ea762c62500d63c0c824827a9d8719943464ec18616) (ReplayFast.packedGroup 6 0x23ce1778be90592210c6d14809843608647bb8809011a1d7c3b08f370f76017c18f82c917a22ee45ea85fd227611e45ee849d24c5202602d805f043608647bb821703b623cc40481d1039e24341c48c4703ce34aa486c05b10124444486854703ce07b462748098c822ef44048c6c921b19045e68d2710130b24263880891e7016c02f8c591ae232040f391111a711ef60168b8d1786333c098831f0f721ef4417839b20be330c0288c37229a230610c821703b6079c0ee8cc118c622be1c481ce84db09b44578c8a917f3f9c04448af915e09b46588b8d04a61e5c3dd87b70436085c0908bfe915f18741368cb1171a22ba459c05d204522be5e185ff005a3e5c7b5882520d22f823dbc2f5024e0c7a136ccb10b2e086c10c8f7709b21874027804507ca0fdc17487b711662f445ba8bb90bfa22bc5e282950c2609b45f048b38436085c16488b3098e2b2445f812111f922fe564858d07da0a5431787270cde2b9a459c2c9172a04c44598cdb052a18c46a08d4b00be17cc88789770a063512459c2f315051ede0278045043608647bb802d11660b2445f8b95188604c44608cdb05e6187c02e831f0f6e09ea460c21b04323ddc14d8d271a96079c30a90291fce453245fc4c70bfa20ce82f883302de11e2459c04f008a086c10c8f7717a22dd45dc85fd115e2f145f0861504d922be10d821705e6187c02e827b0f423cdc89d8bdd02422ed427184e117aa12745ec461d87ca0fdc17485970432086c45f88c1048e093c7bb88f9116600ac26c88f30c3a0b24925924917c11876236859709b20fdc10a83ed17ca36bc6a78d6d0c3a0c3c67782f3120e0334457461d8c3a00e414e8ba31b3e04c402f925491e732b41f283f705d2165c10d821911823ddc26c8247005622cc12788bf07da492c1879106918322fc1f283f705d208641f6821b118224345c688f3061e0924480802a91e72e3410c821b042e23cc68b91071b5e333417982f5006e33bc6108249022e00ac0919250a20f23cc10d82170242086410d88fd049200ac23592609a2f23cc10d821717d20bd40908bb4971b2e349228be4921b230445f83e507ee0ba42cb821907da086c26c846b0056092418788fb11fa23cc5c6890d17c92e3616282c9199923f647e82f505e233ca47ec5970b1a164c60282f31edd23ee10d82170241230645f83e507ee0ba42cb821907da086c10b8d171792346c65f88fb05961364235802b04920c3c66a88f305fa048460448bf87ca0fdc17485970432086c10b88c11a2e2f244598cbf059623ec26c846b0056092445f8cd511b249641298d070f2618940358f0304f60bbc0908105181123ee65f82cb0432086c47d84c3098e342c681846b0056092492e48b39792345c1f283f705d2165c10c82150436091c7bb88f900561364681846d098e17f401c8d0711fa22cc063888108f202b43f98b8d0eca493a486cbc5176a2f0c17882c711e523e610c821b11f1230688383e507ee0ba492682190436230416382c91786091c7bb802b08da17745ea826f121a2f6426f8bb51e5202b4257490d859211b45ea821b04320b1c5e18f7717a22f14486806b0c4a494c5ba8035246d24365e283f707da0c345da82f1121948de10d821702423ca4177812321dd3bb67d5808891f309bc12385dd005523061f283f705d2493488392370b2e136492f88fb24c613bc07e866904320fb410d8217115a496c123802b0bba230446d82731dda13a447c880308421e44119525b8432086c92d802b054e236a932c42108a523ee10c821b11f623f40155263a4c6130c25f8bd0a4c72f642638d44915b494c456525f87ee08641f6821b042e0c344799261005622fc92f88faa4c3085c47e88c124bf041460684c7176922b610c82150436498401588fd115a236c056925f10e9498610a88ab11f6498446c523787ca0fdc174924d0b2e086410a821b08d63ddc01588ab24ba135c47d88d9246e4986056887124bf13cc0648bd8a46f23642f585e50bda086410d9236a4bb129492dc2a711b1494e0a28f28a20f0f941fb82e9249a086410d8be5220e00ac1238ccd058a23649298d4f048e2f941f283f705d2165c92d88fb09ae1294153525b842a22ac2f585e50bda086410d80c910e202b491b525989360a9a929c3e507ee0ba41238ccd17ca0b1446c82151156165c23984d911f603244389145815a0a9a883c3e507ee0ba49268be51b3e33bc2368d6d08d6353c01c85f7228a05bc88351458c4a4512926c5970432086c124802b08d611b42ee84d9249a2f946a78d6d0072494c666826f053a2e8c6cf813124af017c30c92558bee4432929c46b1a9e00e410a82c511fa22b406492519b3e21d42368d6d0016236c3cd80ad07362e8c927c05f011149362cb846b09b211b492582c70bfe23f49278bd117aa00fc9268be0a49f11ac01b84c71a960b1c236846b1a8217fc926c619219d492e2ee846d08d6085492582c911fa22b426384c3019235142818874a497086410a8bd117aa2f0c2fe826f05360a745e68b7517c200d402f86190c7220944158f37073611ec045851503b6079c0c98bb8a4932fa45f285f307ca0fdc1748bc904320fb410d8bc5061e0bcc47982c71786091c015846d17aa491e0358eda91e7086410d88f311e200aa922c2c71785490e10d82191eee2f4430a824904da))) (q (q (ReplayFast.packedGroup 6 0x331c8a7911900ba016402d8d7119be30446388eb51d822e361c482aa971335045bc8cc2970f086410d8f77095d22be5c180c519220d6c45f8b7d0432086c4578b8719923ddc25a4b87a29e446402e80591b2a339c3b08c18915f0314648835b170622fc5be88f3170e322c45f80c519222e0c1ad8b7d171223cc5c3846d0432086c1238f770056013c4578d53188611dc017882510563cdc1cd914d010e076c3dc8b8c915f11b401788af104a20ac79b839b172240b48a6808703b61ee463a48afa0d63e443098617115e36e25c4c8f3217e2e225c8c2190436091c7bb802b009e312c8168c42971b086410d8c6318ea3ddc8168c6c971300bc8a690770112076c02e805b0f7231943b08bfa970f00bc1629129229e1e5c3cd805900b61eec1cd831f229a0bbc0ed87b911f62fea5bec8f317ba2df45c38bc3006642fc91f808903b6016c5c44b8796fa11b410c821b048e182c7bb802b17a200b40278bb9170e48fc04381db17131ee45de4b878ebe0e6c79b882b216a41ac7c88bed17d2185c30d864317e22f1434c8fae96fb086410d8bd516fa186402f8f7717a200d492a48f3826e04c45ec48bf9706324447988bf02622f0245fc0c50d0632442cb858d0b2622fc5be8b87198e44646b84b87805e017c5bc80892216333a5becbc317aa2de602f9120917f0314341821904363ddc5bc8bd117d22f5401a906b00be22fa5bcc21b04323ddc5be8d531ae218645bc4b7d843608647bb861519322de60178f9110560e6c5bac08900be3272479c35b093a3292457c5451e990d6e648821904360d6c4578b75172a3ddc4798b86915f32444578bd10c7a04c4017882510563dac1cd9129229a022466181ed03c6017c02e8d2718da35048888cda915f324410c821504363ddc4578bc30bf200cc31e882510563dac1cd8255247e0cdc0ed81e303d22ef45dc80511ff522be4798131043608647bb90bf005e086410b914d0112076c0f681e300ba330463188af19792a0e7b6877691e74374894435b86b63242439c05f09190d6e85f8a8310e6432401a85f708e6423c23d85590a2a32541ad8131229a02240ed88f300ba085467b904d187123ce1ad81310112017c8a681e303b6086410d824916f20a6c5be8c4700aa23ca5bec215042e2df21adc21517722fb41ad819503b607e4045805b17792de610a82170262453404481db03c6017c5bc8b7da3aa06541ad8c8496f3311c79a8c30950b086410a804f03252a0e4398b7517222a0c30986150c2e186c5d38baf17120e2c8238f5d20b60a6c1778b79170e049c1628842950700e42fb8219042a18ec840882516fa3cdc7b5847b0ab2254428a8bab170e0d6c027819890e717dc10c8215150618ec840882510563cdc7b5839b10e62dd45be803912a211ec2ac8b870a2a2eac027836103312a0e863861b0c32086410d8f371ed6423c31e882b073621cc5ba8b9917122df44a88249170e013c479c46d005521ce01a81ed229a48fa404c6431f5d1ee610c82170a8e07423c9c5f70bf2340c0298cbe8eef185c31d476b84c60b8a30ec1ed01150de62f086668593341c26e8d0a84db21cc12940c5818a3242068c13509822622062c0c51959021e02d81dd010d031630e83e507ee0ba42cb8593018a0344164826d06f2011c02184d90a5e02843bb88f30ed63514931813513111dae24f8d4b0ed635023bbc2c9098e2b844c48777024e04d45fb925318951dde28c8ca48ed717fc30c877686f303145c1426d87ca0fdc174861d018a2e0c06880471932165c02384d90592131c2548a850487027c4c48135194103460168b75008e01140218bd1171a2f0c5dc8be100161e6c0b78ebd03562f642548bdc818b2f04136861d005a0f941fb82e9026203141bc805f01a2059460e88fb061633ac312923682cb017c2f9914881a3017c2348131059200b405987b901a2352c02980511996314c12182530f261e5c3cd800d0ed60e6c0678165010d034609880d08f7317cc30c911486f300b44048131059235a45d1875f0f421ee418f82ef1506014462388fb182241c41bc8cdf03ba079c3158f5d18e20e246954a838b2e13645418d40974717cc2cb82190b1a164c10d8f371ed6094c6638f771a822b9e2638478901304c42cb849709b2202491e82c9181a2a0e26385031311202609880d11a96130e85f9076818b04c416480830c3a00b41f283f705d2165c26b88090986498c6c080531c8e090c89487930f2e1e6c3dd839b063e0bbc47d814d182a016406283789013165c26b81310592020c1f283f705d22022439c79b07364532404c1531311031601682151312257443984c324c60314028800d02ca312a3dec4791f4e02223b0c21b042e0c2c09040d1898e0342136c3f707da09b418982ef0c3a0f94174821b042e1d84404802d0f7a2a0c5ba8047008a2f445c68bc30bfa0c7c7cb8ac99ed61ee2541c2c9063e1ee44178f6b20be094c479c8f300a6011c5c348f3972a011466147bd8b2e2fa45d382c9008e13646a984c7150a027c4c4476187ee0fb4136830f05de18740168761171a1ef42ff8f970f2e1eec18f83f707da4904189476187ee0fb4136830f062618741f282e90436085c3b08809824604623b0c04f05de00b4404876111e524361c490168ec3086c10c8f7701121d843dd831f05922f442fe924317c1) (ReplayFast.packedGroup 6 0x3dcc24484cb096525de0fb80b09243182c170826e91f7133c7e048f982820312472c215043603147e0866501e1238600780410189236e0f48762917b00bc83b80b3001b00343ae48ad809a13347e0476d87ee0f9410a821b01e603dc02582e48ba3086410d824900fe00aa122c605007e3ea47cb41a583c20232083c57b09650036122876d1e0609ec13b81070ba2069400648a98c36447a453c07911f5224692a8d4490ff35c46408cf30356365243acf3f10df3bd4229486d82a60472433c50302391eae03f90ec8bd31f7c22743f38f561f8a1add0470aa90c860688984853f3f9c814424385e6417481141ab83c614ec7cf40d1818a32445e0812702622ffc0368b82818b03441ad80c519222f0409381aa81a30d6c06284a501a202b40538c9107ee08641f2821b048600ac12382e311b621c2121c0c506b6127c25280d1015e02b464883f707ca08544318867178232646548c9d0bee0a7c1718243019a21d214fc3e507da0a741508c8d08b63254035887f074609f2121cc8b12ee32620d5d25317fd0346062835b19220fdc1f280d1048e0b8c46c81ab058a494c1248bc507da489c5da82f111b906ae10a88a7048e2f0c06680c711c213ec43640d186b60344021802d1952031464882431782326461a91290f3605bc0d584a91949090e0228c8a81a3086410d802b018a0344281886e81a303141ad8217117a085445484f911c6494c0648101176903162f48d8106b622b4124897d0bd22f640688c910432086c1218eb5182a049c0628045005611b410c8215042e22a445e886f015612ac448829f11ca15b40e888e9034231d214fc51502d22a1462540c58bd22f6464888ad01a2090c75a8c15024e18ac14a82ef06b6031472391290f2e1eec190424386b622b4124897d0bd235142fb8bd90b2e135464883f704320f9410d829f053a0b8c6428e4721ce3dac4128243005611b47b08d608487391c69783e5042a0fcc021809f18960d8c121833d143203244c345e986b622b4124897d1922086410d8bc10bd20a7449088f91a96332c564c4c112ef00e4162860512a33e5c798847891f3165c2c6859311f240b432287f30c321d4c8948cc691f3350466186191103425489445e991f222b4068866906b609244be82750bd2350426f8be48bd3086c10c88ad049217a40158c9101a23ad45e081350b2e0d6c4be84d50982053c44045e9992222b42cb835b049225f426a8bc1026a0fdc1f285e891f33244456859706b609244be84d5178204d41fb821907ca086c236802b0bd30114171821512ed03461ad88ad049225f410c821501a20a7c14e85e917862f845f48bd1179a00fc2fc906b104a3cdc7b5847b04aa3e4c28a83371772010c0cc45e999220d6c456824912fa034414e88f912a217a46a38d388bd3165c648835b115a09244be84d501a20f941fb829d05c623e44a880c5184217a24a8c2490432086c490c46d014e00aa47ccbd91a8a36146c08e4712a218542fb8f7081a332841ad88ad0492086410d80d1008a00ac236892081a332441ad88ad11f2165c124897d09aa03141fb83e505c617a40218c5321da0bbc6a7813501a2352c6618ba3159244a26a7cd6d17a1314e2cb84d5184330845d780d1814203425d7cbaf1a8117a610c821b005617742f4866691f30af447c8c53190923e602288f898a709244be8c530432086c6a78d3908da00ac0218d6d058a332c6678d8d8c2a19126b6cbe117d22ee430a908d0a3212845ee4d4f891630846a3c2c509ba333a642cbd9058a391a629cc8517a130fe1dd81bf0dc20e5a490cca1193a137465848db92422f02456c8ad06b6236c24d8c9c91b732441ad8ca118a60f941fb82e3115a165c26a8c3f11b62f0269cc5970b1a164c5ea82c5198d345e60e82f119d5333665e82f11805313e65e9071199525f610c821b08d6011c01548ad915a3284483c4df17fd22b645683e507ee314c1718ca106b632442cb8907189e135446dc135042a236c4bbc0a70142256c4be80cd12ed236e09a82190436236a627c1350432086c02388db8056322c16288db015a21c2490c2c51915241e5e28bc317c21894035821b042e452c4118f03207209ea456c3e518a6328464880c50b1a0fb423588ad17a22f145e1806b0c4a00fc26e8be90d022f847c8882510463cdc7b58f031f2a002c13d831709e211842e18920915b241c1f283f718a60b8c2cb846b09aa005c650835b1922086c10b8119115a313c642c2c51985313e2608c4e920f0fdc2cb846b09aa328464883ed061a32144838ccd19d6336c677c6190c89333631282f1181a191460e4907920e1304660c4df1819321626f8bb498a7328410d82191eee165c26a835b19222f0410d8219048e01140158f77193204d42608881189f02b44714c3f88da327246dc2190436236446d802a86431a0418f83211b1a0af4162844d1c8e34bc02282a111f130865ea84dd17d12f966a98c0d1d6a336a5d7c4dd1aa52eae62781ed187d2e9e0448fab20452e8e8818cc297330174830902286b70d6c6544b95875e0d9a5c8c033005e2f0a5c3c04f243d2df629b887291e736548358d46917f016424e8c18915f3c0c40c435b99222e0c1ad80c50436085c45f88f316fa00bc4578b871722186402f8b791c8e137426f8ccf180648dc090830b19792e462cb858d0b26)) (q (ReplayFast.packedGroup 6 0xb8400586831c8d1e5665682150436358426788fb028603e460882bd05c2016466280890f2a002a3c9c2c3026e1e4c3af8b748f2704dc6568597042a16342c9821b1e6e3dac3c98c991f2a12f407c82bd05c2002c92b8cc68f2704dc2778083195a165c10a858d0b26086c30484d1091203e42598525057a0b840058cc719a2017c30c85f522190b0e656800f009a012402587f7058612f407087931e6e3e546a08995198622be09b8b788fef012c024800f057a037c3c98f6b0016322a3c9c7930432085c3af87f70112022c09581db193a186424685371e5207445fb81dd17f51e4e10d821700be017402c8cdf18220c2c08b42c3809601240268215042e03dc09187930ebe0224046805f00ba016c0ed8d41188e331466f8c710bee0b0c4868d2a8f272e2479b85f724ae311c66282c3216a423c6958d750dfe35920b7ccad042a086c683805f02de1d4c044875f07363cdc7b5882b10da22b407c87931fe922b625e84d11f2a340a436ccad057a0b840058cbe8ea7085410d886c82df32b410a821b024605bc016803501e61344681416f824632b410a821b02de03cc07884bd09a20af41708d031f2a32fc3f982c98ea6002a0b7c123042a01340258d03197e05bc0268d030c3232b42678d0b1be63e420d5c00d195a06ac09188ad1a0e346c164802d115d0b2668d88fb059122be6568215009a012c6818cbf09ba342c267816f81ee0af4005879b02de4422456c123195a165c2c68593025604dc45688af1ede361447d800f1e5122be30c8cad042a22bc4ca8fc101ee00b4026804b057a330c2fc90ce915f00d483588251e6e4422456ccad042a35c46b084cf11f622b407b802d0096350415e8cc520d63db400541ab801a086410a8217035609244c388af1ae218545d1906b0bee20944158f37073611ec044808d0a2a015c02d81db18e2073c1c48d2b03ce40dc6234ba3995a086410d8d4108d6013401587e900ae447a457ccad042a086c02f80890ebe0e6c7b5882b17462e9c7b08d53115e134400582bd01f12e9e30c804d1f22354a5d1ccad09c613748358b79173201340258b889733265410a821b10fe03cc07c814317230b847234995899e13446a24987849232b410c8215043600b401a8033115e1fa4271887f00ee00ac2358b8905c203e426784dd1a891fa62cb82150b1a164c10d8cc70fd23502457c2150436354c3f48cce90ff085410d8c0d0fd2300a436c02d10d9130e0a18f28835700341fb83ed061e06ac6838d1b09c6130c604486d806a00cc6818cbf0fd3134417080f88987085c1648143023906ae0d5800d098632c2379c4d1095d130e02e8cad042a086c8118edb04861e8c2fb82bd0736022401680f9099e13445d78d448357003465682150436337c6798b79197a0b8402580f9099e1374671400d818a034402b800d098601dc03a87e910da06ac5e28cdf18ca33cc017861909ba0224671875d07363e6441582db0166128c67341ab818a130c03b87e9001a21b403a805701a2186c0d5802f17922f545de898717d2491c7d685f5179a1bcc5f641ab8c36031403a805701a202243ae839b1e0620ac83f887f05e6341c63481ab0592343c2518f911a0521fe062805701a202243af83f707da01dc18780750106085c43f811d02a6128c8a18d5290db031402b80d11a262f846758da3005e2e9a3f4ccad0c860314261807500ee003402b80d10d061fa44ca886d05de03440628057001a130c03b8075115e2e445f08bc5130e186483f86991e062fb441190849723031402b80d1005e02243ae8f03018a130c03b8057195241fc6464995818a003400e801f010632b42f78609095d1fa631387e91ad22f5466f8c711af200bc77690108fd3261c017912319d631ec3f48da8930f2ef45e287e917e121b62618cad0d06020c10b886c915f35a48958bd4898700344578d691822130c5ea48af915e32b44c3802f176a138c26f8be90d062f624c3c0c500ae0344891496f897a3e5245ec625102122be60e898719591fee3418cac801b0314041807f00f200341538ba3018a01fc006807900ae32b434187fb19d632f466a914f17891fee06280570ff6346c6d18ccf229e2fa23fdcb91018a015c0688eed0c3e408c13d82fd18110036062807900fe015c656800d0d06125c3fd8d1b19aa30248788bc88ff71fec6128c1d180a42c460647fb97721d741cd8f03105602cc40c90fd1b4502ce6758cf320d6336a006c083018a01fc1f6807907ee0c34068814d0ff601e403e807f00ae00345f08c7b183a33ac68b88bc801b015c03f807d00f2003410b8bc111fa25bc2488995016630145fd8c25176a06840178b9881672ee4270875d115e33ca006cc1518ea2f646718bb9005e02cc178800c9783007465686430c16007c31485ef00f201f403f8057178230145fd8bb50c3600bc044875d07363c0c41590110c7230ac2fa869918512f0603f8bb90eba3c0c8388c8c977341dc5e047fb818a01e403f807d003a32b466a8c091a262f246348d0b0c3600bc87990771a361d7c3ae839b0c8618a479b8f03105640b48088d031a421fec8428d1c974705341904a8599c60bc460a498789c6137c6d186831b0125f63418d0a9243012c49047f98c1211ac66482490b2e08642c68593043601442e8802b198e01ec30c8c6303c614ec16d87f91ed2) (q (ReplayFast.packedGroup 6 0x86410d805685ef0d0412a42458ae61c2a0d5c47d096905be3d2827a80c30dcc13e400d801a2e0c030816f00da23e20b7c06111c232b404a80c505ee238410c821b015a05bc015846d098505be1f68249244e23746468bff05e23242030ccad11c223944708245195a16342c9807300e2026c04c806d00de154c23980d103563f0419084d102de0182239c3ed07ee0c3410b8979129a25b44c081a118d231941788bfa82df086c10a80f1057a3f0425e816f05871814161424588e612841224321842a086c17080f082df05bc6a042c3807e2542122c00d1706133c65684a709520c8402082c3048a35a46838cdf1a82050471e8c108643031404a809b06410b0e65683f707da010412280ad0282025418682c3120e2a1468544cf995a11cc03884a9018a010412288f9098732844838c9c88e700345c142f7828e23ea164c03f0c0a3e5a161c2190436237446f802a848b085410d80f10cca03ca0d5c12311f603420b7ccc11a8904b600f8fb081671fcc3b2808c80af091c025802a801b32a40068083195a085410d816f08da04b402b802d006a00cc01885d1132a06ac07c84971721015e096816f001a32b4122805701661d4c656846d0ba201343418d44816700340b7812d048a015c23680b30ba20134024804b1a061e4c091812b1e523032059c00d02de04b412280570432086c0598f77092e391c6c28d0b19c617e42cb40b399b6130c02e8d03181a04ac0448d0311fa02ca02bccad132a030c10a821b001e015c03f807901f23f043b082e10246125c661808919b60bdc6064245825a05bc0068cad042a086c23982c90586003c02b80790ec2133c34188fb01f2048c15e82e10112091465f8ccd01651d86685876119c50b0e164812d195a0b0c3a9c68319c601743a9861b0ff648dc3b0cc1502563bb440c475392fa32b2161c2c90bee11cc096816f08da00341618cd51a1601743b08049187a451c3a94761995a133c10c8215043623ec01580f90246091c15e8245197d0b0e26188fd05860164059863f82560222059c75d07363c0c415907f01650b0e60282c30b2f017476d44c381fa3ca4161812302861854671805d11210b26096816f08da003403f85d10092165c0918c9102560b247948bf6859318fc091846d0ba2012c03f85f702560b0c2618615104a20ac8468f6b073614643ca808b1e520b2231fc46d0ba2012c024807f0ec218fc3dc8d0b025630523dcc123195a0854267849d01ee0af43dc80590256451c68747b9980643d460c463f987a04ac5fb4597801a05bc23685d1009601242fb812d195a1ee42cb8c4b20d61a0c62c459782de11b42e8800d0092012c2fb87b900fe04b40418cad042a165c3af8f371ed6261c847863f0ec21fec723800b057a44ca3a9c49d1a1d18fe239906b11e612746c2459788da1744024804b0bee1ee403f8089011a01640f482c90ec2130e83582c28593016445f8c148587165c2c685931ede130c6c2412d82de003416482c3001e0134024804b0c7e04b43a987610f2617dc31e87b9801e085c412882b1e6e3dac1cd847b0112023402d81db0f2a30c448687b917551e563ca88c08f27085c6618c430bf2354c30a8639104a20ac7b5839b1f2602340438d2703b624346364753801e0134096804b009211b465687931986310c60685f900b202243af839b1ed620ac12a86390682185c30a8d571ab61d4c6a94793801e04b4025804909de11b40418cad042a1fa47ca84bd02a203dc15e87f70ebe0e6c7b5882b001641ac7c88c370c2e42d43c947f7811201645ff47e9842e1fcc79b8765104a02240468f9100b2016c0ed861717f630ac1c890168f2b05ac12a4793999e334c66887538c861a643038fae825b085c0918137025a3ee4604463f8586003c31f8123026e04b47b3463f801a0b0c024800f059205bc31f8089011a017402d81db187231943dc81e919cd18fe00682c3009601240268015059205bc1cd882b0c7e1d4c02e88a88ea70e6c415875f1e6e11b46568cdb016630e43218629216a3e4467b86170c0e33ec34c85ee8c7f330c89e8cbc85870b240b7846d001a32b410c821b0ba20b0c25e84d10f2618fc3a980890ebe1d7479b8f03115a3e546618cdb048e2064015807910fd1d4e10c821b00ae01740158247197918fe00682c905861e4c0b7846d0ba21d4c31f4793995a085410d8123026e03c44368f3111591d4e65684d1097a1d7c1cd8f3710563e548a58cda858705bc23685d10592003410a821b01f23f0415e81230586002c3cd839b0c7f022402e8c8c85873f040918cad0436085407c82e108da174465f8cbd00ba186c044875d07363c0c415881920fe3e4416142c982de11b40068083195a085410d802d006a00cc01887530ba204dc0d584d101f20af41708cbd0c7e210c161c87f05de229a0d5ccc31886182c49082e104e60d5c154416f801a020c65681ab02de0b0c0168035006600c43f482c909de1e4c2688c988f27085410d80f905c2330c61b86090912149c25942c9810632b410a821b132a2e6407c82e11c8e330c61b86090912128c29587f919a2313c7d09064858732b410a821b05861e4c3ca812301e623ec0788987057a0b843f982c91c8d1e563c982c3195a1e5402f80890ebe3cdc3fb8987897a3e544ca47f780be02243af8f6b195a085410d80f9057a) (ReplayFast.packedGroup 6 0x21fa68dcac30e660f1c7d88eb31a353ec64a1893f0ff23ec27e0c66505cd3ec658c831b1d151fe607d86710ff13eb60c38fab8b462daa6a9c1010f090fce1f991fc95d7058c0c3821f0b46031c5754ce385623d9433c8f672336354c67148a788262d945618665114d0dde07f8376982b2bcc6278c151509313e58c8c4f15e53ea6026852e9b47110c2d88da29f4301b403a820a98eb31d442c4f9f84ba0aaa7c9c1bd0922155a7c6c31d08aa3dce3ee8ef319413dc62108ca08e331c648ad82309edf093c1b44f6d849a34727b3c2b1088219e44108cfb0c5e3c9a7b2c67901f53cd68ef8f65046532466498c911e293cc638982b507f9099620982650d720d921bbcef30f5a0ddc3e84f29836a425a791c7331c053c8635c83689ddb1ccc80047858f0a1e32760c1af23313a2e6668e8a9d67095c75691851fa13ab612b82a49d17048c6d74e478ae2141c80342f987b60be41bf4e4584320cac7894d41822a35026f9c189241936e607f842b046536be08e8df49b5301dc08d4da399be476a6bac4f91d850bae07d84430b6235d41754d9f801e3f5a6cac47d2441337e11f80b7198d0bae33a86710826110c2d88217047e331c66f80b70826198c13282ea9b0b01ec14a4d818b623c126bcc3fd1aeb08fc05e8cc69ae305dc0c4802a825b10f419487330efa400436d8d1b0e163e1c338867511820e541cb8585025a3ebc01481d09adb3bd41164d699dea11526b2c47d09b5358620a8fde9ab7147c8464d578e66208436b8679200223f422082b119c633ec8cd8d539f723c6a6a7c41f084229826a5c4b9198d211642280772185313e1578c4e997f230436d8cbe9a8f0fc41f183f71a0535161f883e306c93506089802a9a7305cc0154d2f847a3c640ea4d2b865a1a8a693c36506ce013c137477f8efe1f923bec32d0d661df2690c6d921053476195802a9a371ae43824d179d26380c26f8e8a9a2711f4621852c993b3cfc21591d286ef0bfc1bb822c8dd3061c64e46e58dd21b92687c281022a0c42685c1770055341e18e8a8699f70c3c67d831299ef115c67b82269a073c7c75683fc94df108420e8a6e959b0c6c18e8acc9603107c5804cfb80ee0a5a67bc04901e933ce113845700923f5a675c257054d04a67c68dd91cc604a46fa4b01883a2c02673c1331bb1338e2208f5099bf1c3c2d88443047e331c78f8025017a17bc66dc32d07f93356235846d0955334e07f823299a30ff478f82b50bdd333e08e8df5199b040c0808a60999709941734cc990de3d3a663c23d047e331603a811a99873bd42274cc1809a122265fc5b10886230411e823f0db201d48444cbd80420752658c31b152132b625a909109550a460388290995311f42694ca5817a0aea650c1010465327623e857d0a6932661a483fc992b16c42218726991b06341144c8b882603bc114835705cd02160428c858cfa17ba372c6e50bdd320613f80af055131ee15a864a984b15ec6124c758eb6114a638c57d23ed31b620b80ef05d131a607e823e98cb03fc0cf822c98c719ec3254c598cf21a2a629c75b08a9313e0818302989710548b74c47835208c2621c58f09a530f6209818d187303bc1144c37830e14d261ac3a31cb930c62bd818d184930ae12f82aa98532ffc1874c2588fa14d2610c5ef183a0a341ca4c1d8daa1b7c2f74c19860630563d687dc98230ca47594c0d97fe1a2a604c0af0fe93016209826518070ac41724bff8ce619dc2f74bfb809245425fbc97923652fc630d902897db0854912461d80ba1872136c03704d90afe20382be97d300447fb4b918d762e425f2c61520511dde2fa877685ef180c17b4be18a0e482a043c031010d2f76017914c97b3104c8c84bd5807e43425e8c03d21a92f362149166917f15fc45f4bc9807e43ea5e2c06b22a92f0e01e90b48a9b18a42a64bc183f247525dec41722bd1f6e03487da977308547904bb5882208923cac60b0f29130e30684c2975f014c8524bab80a63fc25d3c43524292e8e220867d05063c9a5ccc457044e02dc7aa4b95831608a25c8c329031a2e5238cc42f0e312e2613f8fec97071b5436f923496eb16a421e87228b7f13f42df4a8588060c742274995904a1dda4c3c417233d2606158841705c603a406c802b05020a924bec96d0bde1c441968f1292f3038c8ed496d850619dc79349518e7627524a6c0e523fd24360cf8ee2920f1b6c1cb48fd8cf223ee39980fa91f32f7c5ee85988e9b1d34118413d84663fac09e48f3834208c2472c5630b752386791844e91bf16ac3a285c291bb10e487248c18b62110c39148bf8b0e22b635d91a0915306dc21d8392914f095c1724891861e0c4c05b918690ff104c1e2825722e24642436c3eb07be19941744821888219e439048198e461c7c20d866922fe08ca3fdc6d710411fe622185b101f61c8c33a88208fef038c20b8257078a3c6c15583f10126027c1b181771f6d1fd612b82aa8fd3110c84f437187b610741b8844e8f73107418b82af089e0f741b8c37105fd1e5602582e104e50f663038808870b00d42fb87630c3217dc7fa8035104a208c79b8f9908f615844394383870a0f641c147939ec608ba3b0c29904791d4e01985f90ec5174602e907e8b2717dc796903e899f3cdc7b587f489870144722447380d207943a7432180de055c0fb81d480af))))) (q (q (q (ReplayFast.packedGroup 6 0x102c745468f96e61a3c58c825108c6102c2168af3055e040c77f86c10e091a3e5b98b19085a0c14625825108c6102c3478af32186105410a893f12862d645018feb17d22ee422b835102ee00ac909866f182a0e8c0eb85cf16953fae157825108162d947b7c42d020619bc566c4f30f69173e21d85ce8d1f29f412884631632425c1828af301fe1054669868f0186089a347c2af08161e243c687a90ee21ec409d830309de19a4347864d23fa2d62205cacd08162c22693c5610e9933360c68ef887bb1e3c1ee4c6586ca182c6934add90ae1c723d3c2a5055601c47ae47839fd604e2205c31b06322b72182ca4f060a0944579909521ba2b3458c82af08161eb47798085083e1e9c5b98ccd06060bfc334827511f629f4632822d087a1e0a3d3c25115e60abc20587ad21491e0e0ce905e8817102c3c187a7043e3dbc1664ef98ade3be27b7c1631edd439603680b0a1c716bc12050dd9fc22d6286acf3b09d10c161828a4ea1a319a47764ccd81fa431466650c3810a2d6285ac2af214b10b408191ec839716bc0e58240a13f10ac7798232a07340e41cb5097885610b453f5007886e401a84acaf3018e293a848c6750e41313e3388c4ea1131644297508389e6040c09d4cb199622aaa00bc0170052064a22fc43508bd4036360819d201941fe2c480d9018141de0b181ee9a57143436986b31a55402e217900b23bd41862bb85568d9710bc365505f86520e4a82ec23d00ea08fa826c413031203a41144fdb8b0e08f27eccfdb04713e3e7c78fd905d1411e79281cea07318bc03b8294a06f03fc0d08df0a00f1cdc22f4ff78a2616627f6c42f179a06a4805434d869a0ff27e8c3290db60e52602c06f03a909461288b590782301276ac6c10e391b2e158830d1e4e03f433486cb04653b4e00981d49da30a341874ecf886a116a6bcc5b11af13afe189830d0c563ac60388296980b09445ac874104a226062318b5892fb0aac15280711fa11e5e0388ebe8d973bc48ef45cf838e4692175c6db11810946175821508260944158893f12861734561825705ca19744be83e9078a26040bb83628b9b198c60243d981d20b8a128c2eb08260af40428337140624fc4a18b1906362b0c12b83c51d5a0aac038825107461b2c5a542519d623b3c2fc82510f2e1e647b58831106a209431b85cd0b9e184c30b86150ca61aa47ae8ed71da63b4476a86d507b13ec62b085429f5b1b840e58396917f067c1c04749833a08f2365c329050e2f641b186b3031205dc8db8fb705c91b1636286cb0e9240ca453c32904ca3c5438888be85d7229c1754d1b883a0e8c22942eb85d60c6c58c42eb85d6229e1588a4f0b4a229a671c1a30d9a0e0a667c1c904750bae1758c91878a2b0a32bc1630cad0bae175841319220ca4667893f12860994671825717b23ab414386b3236e17bc15a82e499c739c438a81d6999f0bac2118729149e2c6420284550fba21348ba4c91810a280c61acc3516950bae68d872902462dcc1758c9119c50bae394812305d6333a6abc9d107462a8268dcd1b0246355c5b948458b62110c4224c6594062c6453e8c6516953c96195815706c53c361d18b4a9a37048c5b987331a361ccc1754eb38b6203ec460823d047e19a4360819d01fa3c3268dc123023a3334701465984ea0c4232bc0c3043d172632c85c90cad02167888084917f0ca478a84390e26308229ac3d7089d021604283291a360f1c29a8ac304fe2e240fb82a88a6b346c04288bf0a6a293a627c65b0c9514d621c8329078e250c49f85a50b462d945b586bb0afe14d41b483670a623c94242826f07c6142413f8c28810b346c45f8085149e108c38a8fad1586313c1ef83e3078e3f7c4a1893f0b462dac35d857f0a623dfc28385091d653eb67d68a4e989f2bcc18e83c7080a313c1568ac3078e3f7c4a1893f0b462dac35d857f06ce14c438483e9065a141c759c6ed17fe0a0c1874d1b810a22fc58c8d1b0846293c7d88729078e3acc7f68b6b1fe31aec0c383689fdb168c5274eb3878e0d7c386857f1f55346e2118a4f15e60abc18e83c7080a3eb4627c0c7189e0b34127830506d1313e3d387d1064a168c1b386bb16d52bae31386ec917f3acc527437784ae0b9a182c6bb1f5509562c2870c810b09541e38b730882021419486db072a09fc56142d389de020c25940859e222d2c20e825516e6293c20282d315e60c74042878919420b4647e8a7c810b2bcc0638943127e0f1c3b987a915d616942d18b6516d61aec45f857f0a6a14c41b486110a12093c16882cd0c9a0ab463187fb01090b4e12a8b730246338c3998b7284ab0f1c12a832916e62c6421e86db0636107c1cb8395036e09d453e80ff1b721e3477987b10fba0bfc18283d70cd21154394900084ab313c5808b4b1a3610540bf8af31fda2c64157840306362dcc19b81230e660ddc6d1876f0f4e1f7453e845501fe1cb442e8f6b02720b4c16680330bfe09527f6c0c30451346e1e38c091585313e5808b731696293c58c8d1b1f621ca458c8af3055e293c063831b080a2dcc19b872d10ba3dac1bb87830f4e087c16982cd0bfe438a1bbcb1915e60abc3d6837714fa03ec3348c4e9fbf1ae412f83689f632bcc15780c7063610141e384550fbe168c3b987a916d62bac16686bb1edd3ace2d28b650b4619945b58ac30d76) (ReplayFast.packedGroup 6 0x2c1a660c6091981049e09581271b813a5e20284031445326674b8de11d2a44647324a0b8196031c505435386a63262731c70f06523aea6efc06700c1372e7318ddf0262372a731c135026e37026e3c3f107c60daa673ce6319ce371a82fc07500ee417a964c59d14ed4b1e2ce8b50a58b105410a8d1d9e3e34741fe52c381ca089a960c02f0262059295fc86f04654af62ce92bb8b362d7a4bdc3a312f54ae6201898c997b006465e52b78036003c0cc4ed38d623b4a95ac0a902a129fe211842114fd4ace21588f2a563065470952af975e473c7fe84daa55b15fc7a9821287670ecc23152ab8f8e0dfa806c6a520194aa61939270a54f06ec1458398a54b3dcc54252a3833e37c2950c18104514a7e14382a8a4eb109c93a529d877209fc84c88dca537182c13952998d420ff27e9c3091fa52a865508a99073e2aaa922d24516693f7e1e28fde87b309641ec529781d205f4114529588860bac18a81d48d430e3c3505155883a4552092cdd91b8e04946fa4e8b80223a2a949c011001e0462948c04501611a860ae83358d420cd2947c3272293109c8a4526f820649ba946c3cf04214a060be9280a33b06c48ce47e78fce2f32945c1bd00da084261cc41718712e5620b80e9172943d621490f499a710b46695289881e45e2524c16714914a1e780923ea50b16bc810471988721c62941c401068d4a06075822297130cbc5c4527f836e083241bd229106d49f63608702a4ef1b4c93b527b8d4a1c0a93cc6d30dba46da93bc6dd24693e6e3168f9a9a9716246a543db8e3a1b041ed52758f161f1c45f5273a4e21e227b7c2af06323dba938c2af080e1d1a725c4111c9531b63328c6c917f0c9c1d088bea4df19bc91f526d8bae182c3d345e78bc6179a5c4c3b9171140360b18346867710e413f842f171240341ca42cf8f521d1c19d82cea4570c9c20e914d24560dfa935c1671c29330e1cf8cc2a4d315f4770526784b60b9a8aac39f22a9498e12d82a4a4c30f3c15441178046007408b525f8042006c08d4055890e015292ec6d92419496e1d08380a4b31cdc8bc5165884a459292bc77121054956394918ea4a710bc7b95251885e3322927c3310729493613f84390d95492e13f84391e4d442e211910a8a2314443514fc9885243d436681a31f9148b6193922c85db1c2c176870ca45b0e7c91652498e220ccc1fe4f359de6213479a41ab8af606aa524c16b149149161cf8b4aa487096405182aaa483091c12482a4a30b15dc370870a87b70f6c1929184a32b10d48ca523f89e613a291ec25901da0b9a91bc11b0481489e02080f2a44b068c81c521f865e0e5a906c56f2041482e2078460a2bf457c3ee51f78d821f5a8f6c1a103e11d663ac83d2a30f0a948c382a8a3ab059c70951d388620ec422e433987c20e5a0e5c43b03950b3619c82cca39b1ca47e651b3a366237281dc4310e6e1b6c81d51b98cd21a2a8d9c3f11711469639d8462a3430ec47f047af8f5e42928cfc73305d53b5676a870aa33b0cbc5c44df3883a2a12184c3091be546461d8846288b70c3c1f1845aa30f01149025185872a09d4180503988521b347e48bcc915348640db9039115145c62178ca0a2df0a2c186516786621ac47df515f9de630a238ccef3109a1c641f88f349acb13e46b2515ba23a163c7c451558fae48ac22751518d6e1c328a6c41d08a53cd62178f34988f109c62350cb80a6432a8a4c1a90702467411847c18f821e2a8a3c013003602c2769c6b70bdd32160278f8a8d5f012c02483628d57162411f45cb8d5e172c355467b8cf6321261acc351da603d28a1c00f032544ee7c591029b3f0d9c027836499230c4c18780771f7130d600c800f01e930a62178232877b0adc6cf8118810b32440424305890e063c297425189b2163c2994085a2762d641288af3063a250c49f8305077a10fc0428ac3065230a2042d13b16b20214501825115e60c7461a50978b0a12d21dec3bd16b229f4210825115e60c742019097073a3dcc2275097860a425c21c8329077a2d641288af3063a250c49f8ac3185309fc1ca86df0daa324c152825f1a8e30a284bc3bd16b202145018a7d08420944579831d08062d2c1d19096877b44ec1de8ac2a12f113c84b87dc9aaf355c555513b860a10347d951398b0e0902899c2b701b64272890c41d089d3bde1878311056e3bda88fc66901fa0c4288ec47d0a5d071e0e391b8a22b0624887c26906d1442e63a871aa213092c124830e93031054646818d1301441e8ce837ca2070d8c7f5826ea1fb0a0c18850fb8b0a12ca87ac6cd0e3943ce19486b90d663082820c713208143c6283856d21db11f429650979de6425a873c4ef0d1943760e381c10055430e7d6807b0619425e2138ca099b71c4466d50958092012c1b44fad86260c3431582969e1b110c66f4e8b801e046a6f9c0bd22390c1664883049af310546f94d6188061152685c78b092a07c2666cc4b082a08547888bb917d2342a182cccd0e660c12685cd0b1f453336182872904a22c64579921316e524ae21d8fac925324a4495802a982b1aec6b04b018d7633324c0cfeb22720d8a38cc42f1de6213438c468f887a4732182c46313020214347825108160c140918e8b01f619a46bc8b0114063c3460a4d79842a10543878443065235e27f5c3630c1e0d9a745c46304a2)) (q (ReplayFast.packedGroup 6 0x128c8388d9b2582306c8088143016e43dc63c4ec9906614dc30d82db1d921fc46448c5f185a01d4821504b9f32309c5f584a3092e050c05b8d971ae63b1416d807519053f56676805d1a2a369481187a30736419c5f1804b0fa6187c123846b0946125c6c88d6b09c60b6c60f8c7d209601d4017803117c63f5462a530b8e260fe41f7870f061a307c33f84df0c5235aa825cced00ba34541fc83ef061e369481184e30f46307c1cd807520ce02248258be2a3871c0434950e1857a4c4c02e8d150c52369424b8d83026e090a5fec1db1fc92f160ab81fb03a9159e0f681e718a1154e01780311775123603382a886e7186c84242779b223cdc81f412f99b234ec98e902280cf04bc13b80671ad509de09793191e060a746768d151f321c3c0358bc5207a20cc81182ef06de4c9c29b90271b49019e14e82a1025e345423693191e0634d4676806718fa1c4c2ca83fb0b16091c13b8da5093e187c179827906e60dd47cd8daa86e7182c3464277823e470a033c7130e1e019c87083732046184c13b93111b4904be98c8f991e060a8414e871307de1c3c1fa8c930c7a209479b812f07264c8c30d90710ace1234388858b0e1e16446358bfd18f201b49858c89264a31cc2a9806b0dda408c3138c82a64b1c4c2ca83fb0b16091c236862d1f364c4c305860f18de31fc64385fb093e31da985cc790b1616443608375209e155413c8c7305e615ac64145678ace31ac9858c8906ea40f42508c72a6171c3c2508c7300d62f14419902305de14dc8138c828acf186c389870f091b019c870901104f6408c69d8d3f05de4c52097c29d0c7a209479b812f0c26186c2b3930a825f4c646498f030e221c3c097932320f20dbc993848d0c5a153c376448d9f323c0c811907906de09ec17787110e1e1234376862719651236389870f0a6e123499253278542325c047d3191e06023c65c5323853a323a2b3c3f507de0a741509323072a11b402287130e22164412393130bde3374307825f19f22f0c61d832103ee055c2a38566a64711b4389859507f6162c123862d09423e6c9898ce9093e182c3078cdd19ca33c42fd8cf8825f04bc08f9322a64b4c546b95323853a4c82097c29d025e4c8664f806b191d4c76696806b19b1263e672806b1ac504be14e82a1025e263c64751c38542128423687130e22091c31491c30bdd263e64b8375197104be1fa83ef053a0a841ca931919263c0c38983f90e1e4c74186812f131e41c4179931f184d263e389870f180e0bd498f8cf4825f09e4603849f015a3394097898ea63b0a7498c8f03263a09e4647531d853a324c389870f05de4c7467e82f31b764c7e314867ea63b0a74647829d05424c6464982f305de0fd41f7839500de210405780ad08da1c4c388870f048e046c65e8537091e1b3c2f7867f0d2e183c6db531b83ee3f9298cc823262f18f465553158c4e19fa989c7130e22091c23586110bdd17ee2fd8517097e11d2988c2ef0cfd407623687130e22091c80e85ef0c2618a47c884771aa94c3e6d8906b1aa14076305860f261a186c80e8cf8a61b40a48428db2a617186430d8ce0a6133c0c8388cf509c63382600cc8f192641c4600530799d234448388c1aa60b17dc2fa8d58a60701ac0b74f97858e3e5a980c06305e205ba97fc72b2369203e3a083c1101d4bf631582a682df186c0b74add885a3cfc337878f15b94bee0cf8f4f0742342a97cc0350bfa11ea97bc0e509b5419e0179066907b017404448338c4a20f2263c4c7007220ca97ac44304794bce2c7852ca287006c8a152f1864e48928afd15f07a54bbe21f85b1218a08f40d78d40a5db1104390519d8af612aa8bac10522fd3f461d78fd09d830f3c12a4ead875e04b2640c3c51d59318e1db8c8098631aec6184be9842a2fa25c8c3b72339117e208845e8f7305d476042b98572318a2a6c42d22e9144620a8b9085ef00ec17b4333866614421fbc07d0a990f961fb800d0c9a0f9417440b580d602d23d9c7b30f711e7e035879ea1a7186c8694ec780ea3b1a448d10911211f6621487d8a327105c8c94eb780ea3ada1b5c4151ae23db41b5524984324922975c423083e107458252d388da092496952e98b3e22ea7f8c3c71fe1006600c800f01f1289e0b98a26a5cf183424452e5884223ca6e1c019001e03c2093c6310bdd049609281271b8604c46e84cc189a23302971c05d20314b6612392d8a5c342547e152df8b3a2ac205ec0bd07f94b762cf8968991b1054646432b8a160caa35ac32d0d694b6e6b88456a5b3092c1724b0d8b3a166c58652d78b3624da96ac60b0ccd435e326800c944f143c86b4a1d944e287418d8a16944f0c7418c8a26a5a718c491a52c19ace2f7c5cf8d9325823642934c59b16a9372e77a8d6092e325c44fe856316d125c62b2855f1401252e4a5856512e1339e6e58ce6a17310547b6836706ca091c6b84fcf8786061c93447618c5e3f3c3b04dc1848e3702478c0c9140d21de326868c90e321c443e8905063223da438c8f110ee0c5c43848f1863a0c6c47840e181c200aa195c32b21714b462cf8a148bd7177c2f586668e97182c3a550d78656435a1bcc5d706f14b3e5d78532a59b167c7dfc59d14891ad635a8fbea59716744d54cd18826334288cc59f0b36292a75dc3df0e4d34e60248d389b8309241514b078856) (ReplayFast.packedGroup 6 0xc3c5c782f31515019e5c28525034e14742a4848d048e049c305860f04b6098405980668acf016c0f0911a816732ac09180350b2a02cc098812b0ace134c5ed8fd7182d159e24e8cb5006a18f44128f371f2a40fc25e8bdf1fae306a059cd1f1a1a127431e8d110fda2092033c247091a049c12f82610c1e14940d3851d0a920a6c2c880671a2a340468685c7093a14b42b34067848e1234093825f04c2096c307807f0c6214940d385490536019c0598cab0b8e31ac02d8c0b0c79171e31e882b0736069463040b381662fe22a7cf2b178502ce2c8849d0a5a159c01a8d351b4e36442a780b30ab1159e01a85671a7a34cc86485588acf44942a7c1db1fca159a292cc9b034f069c24682470b8d14762a481a7091a0a6c123851d0c1e049c6968d6b1a1204dc2a78d430a4a18f22a7c247091a14743078127034e153c6b78d6b0a921c4c3de84bd0982199c1708bd68f7b17dc01a90c908f1153e24682470a3a183c09384ef00ce12bc2a4848d034e091c28e860f024e342409b8d6b053634b4989861320521496415839b034a023463981db03da079c6b38c490a4a203228ec549091a0a6c03382470a9e14745c28631024e4c4c2f88bfd0f7a18e4412882b1e6e0e6c3288d291a0a31bc09b81a48f7b34546a68c7d026e00d425f805b0f792ff603f8631226e13bc25a4bf9a26e12d25c2c1a7193d194601a8ebc8a3b069c24682470a3a171e3088127193d14762e3854f0a92123414d851d0c16098412f8d371aa234646d9930d026e20944158f370736303c5e181a5011a145462b8bfd18fd14762e3854f0a92069c2468713048e049c6bb8d43210a00d4322882517ae3cdc7ca84bd0a3a35ba093c7130e2211b409345c7834e12343898711048e35ac6d0846d0c6219422a7c549034e123414d87130e22091c30993130b8e153c6b58da108da194630585ee8a9f123414d81a70a92184c9898067048e171c2a784ef0e261c4430b8651026e1fc430585ef08da12ba3f8cd371d4a36cc31e882510563cdc1cd903f034a364c1448c7e8ca3069c389859507f6162c1238d091a463464236860b1f35171e2e3854f9a5235346828d430c2e04dc6ae863d10560e6c0d28c6f0a9e3b222e3c6130b8e00d425f84790fe63cdc3b288250c7a34d468a8d6b026e01fc04681ed03c2364489b8c7c8a93019c5c24529905e19420d3c067034e2e12144c5491d91069e655863d0a5212340d393130c5e0a2414382830e261c44308846b1f5e324c30c88231f3221cc29b882b073631dc5fc87f1197131de26e8cb297f3017c641803118ee2fe404681db03aa055c2b384a318992fe6091812b17f2329c25181fb189931de63b87db1b36128c6c54c83811602240ed81e703c2048c0958bf918ef31e42518c7697f332f40ea811b02ae2fe2294c48d034e4c4c31787130e2218442358faf053634ec69f863d10463e643f884dd1a66128c69841a780be123414d8c83034e34046948d3d0a52097412b8f61181700d4412882b1e6e0e6c7ca8089097a048c098812b179e3f5c60541a7834e00d47b087fd904a3cdc66245298c1e1c4435f85151ec23cac60741a7990635640d381db03da079c0f08d49188a31bc294880c834f320c6ac861900be1ff40d388728ffb1ff43e987651056022c5ee902900622f4c6a88c4506c21e520d3c53719063564246805f1d8a31bc7648d5d0fe235247f38bd30c7a20ac1cd808b006231141b081a69fcf42fc5ee4ec98e221c3c31783910dd93b1629d87db1a921bc46ae4c839936320c8a04cc5981e16847ca4c838bea418a425c04f222512366478067170a12347818823109632aa607c5f7208914761708666891b32ac246851d1906303c4254c83806a322228eccab19063314607851d1969303e02e848d1956320c649882b0736419c4118f99204641c430d907906de17441778d55181e2f4c05b8ec9202231bc03a8f791a8620cc76285370246410c044803118893de6389870f263d3b266aa87130e1e4c546ae451d9956320c66288251e6e4c1428e9044998b4c1489f4c898bee1c441ac860f0d7e145423d8f2b227d320e649805d1956186c2469023198a32246c3813719060d641ab8db718b617d40188ce78c723f9c41e4c8380ba408c8388c270c2211ac30d90790e2616541fd858b048e3b246dd8f9b1ae642fc833808d17d61e546d88bf110463e6441981a3190601d46734ec980ba408c8388c2726261b048088633190601e46738beb217e419a673c05d0f2a02dc6d88f7717e2055c4158c5b073600c40444c89995618f4655848d0c36017483c9071198a4c4c31390f70ba20bbc85f8c892022419c1b788231f3220cc7648537078a32ac246915719ce2edc7bc9306a2af31e47bc8bbe99cf019c2c583ef00ea076482191570246337c6735157811200c42a98c511ef31e548e14c8980ba419c1b78c2d1b162fcc09b8089011a00c40ed8c5f06ae1e547528bf110463e6441985370346322403a8f78a1ef4c4c313862920e2304c6bd8d63202204dc63990bf00ea0174833808917ae00c405b91571891331602e9023195641c498985d105de186c98b882310560e6c833904b0c52189c87b8c131af62f5c8088143016e331463950f7a62632ac30d907100ba408c98b882310560e6c833904b0c4e18a47cc907906de123403386831d92))) (q (q (ReplayFast.packedGroup 6 0x19c19f8db112422fac01c849d1b2e423c2ac87508a3f019c6c98ba5211e164c2e3433f8c2a11b438985950e220fec2c58247067e18b47cd91b70c1e36cc24f8ba50b260e9e24e8d92867f208c781806707f20fbc1d3830f067e33f41798a92874f11b403383f90e220f9c2c583ef0b22091c3d5863120a601fc09391b704ce3d341748891093a07142aa433f87f20fbc187833f0d0e33c424f82f30ba22e9219fc067191e1c3c17985d1152a1c5c24f8bb284d71bfc29242078e264b52030c061193501967cc8f03207a20cc3668ac680c3081c030803d02c6019428e80670b2209ac3078533067e18641d38d5b1b110e9e75e8f2b1ec10cfe6c18da7097e147c557426b840e17f43268061007a019413586190c72423441285190a3e3cdc3498ebd1afe1bec6c4426b840e17f43268061007a019428e848b00ce1c4c1fc871107ce360c25f88e308f212bc3f587ef008a20c413782bd0caa36947d782e9261643a4676420780c2019403383e707de1c3c1038d830c32423428c851f1afe362437f86fb04d509ee6c9892111f1081e1038065091612aa103c06100ca14742bd820704f60cfc6d0838580ce24845f1433f80ce1304557851f1b4d09ee030820719de3d842a78290840f019c1f383ef0e1e1bfc37d827b19de0cfc1038db4867f019c1f383ef0e1e24841038bf484f7019c1f383ef0e1e081c6d6406180ce09ec896859100c215ec296429180ce36cc4908bee80c301840328ca284fb00e4573426b9b1e081e22e82058b021d8a030c27b00c209f2100c4dd1b6101a626e8bea80c312fc260820100ce44b40278065091612ac2578205040e09ac7c58193228e0cfc5e78bef17c62efc300806900c213741488bc71d6a2faa19fc0671242050426f8c2284d7130425f8067009e09ac058806d05222484657429189be2eda135c067225a013c14885dd177a09ba103c04f00ce09ac0ca8197177a451a100c06700ca122c3de83570c1609ac5f384ab095e081c10080e3032909f6032851d04f90a461f380952172034c113427b80ca1474626827b04fb019c558427b80ce12fc260820398ae24845dd406580ce1c4438780650aba32ac30c82030c1e44b484486bf066e0d6464d85f7070a3e448408823105231045bf8f031f321f3c02282db18660a4462f8f5f187601ac13e827b10660dbc1778537204e316c33788490abe2aea148c61905b630cc037855d091611a438987110b161c3c2c886c10a7220342a888e91582239c61d85031f5e02c462d81db0cd61b141d3420399561864032855d0916164429693050be2356431d88231e063e6416d8c6f0406146c62282910961080e6ac855d0b2214b403383e707ea12c40228291188a080c19f8d2884070fe41f7820303fa051460045f1995601941c2855d0b2214b430c85f10a2e14645d68c5d05223e4464388231f320b6a2f8c0650aba1644296806715710cfe1b3833f152d14961ac90890d7d0a46037804500ce0f9c0fb92911f16051c113420380e207f41c481451f5a0a420f2c1e521350196653858100ca080c2928cab0bea17c42c080650952080c03383e707de1c3c5c28bb28ec7075c55645f18c3218ec4128f3700ce0f9c1f7870f0ec62e146af40658952149465585f500ca1bd46ae8bb11ec2209479b87628a4b080c03285250be232d23b1c0350ec517c603285f08fb7017c01881e7011517c63788cb88a4b019c1f383ef1a66366c6cc86ef1b3a344422e8b7a8407019465c86f90916364430c8d491b2217dc03385910a0612c4232852d1b3208044758c50840301141ab8203228e065a032c48b00ca08046c887ed09610806032862100ce1bfc25482010a4a2e845d685f70c6a20944118f371f322f0c3ed8b7f17021ef4103884b0a2a21ca292c0650402188403385250f7a081c2f88cab0c6a20944118f371f3241143ed851510963182292c06504021bfc5458da718aa180434b8524951700d431085f70c6a209479b8763a20a4112100c4a90dfe18846a68d59172e4c1431a8697104a208c41c8f990fb631bc1008a8b0a2a212c62280311a9a1d8c0b586a895171bfc6a693050c4218d441288391ab21a5c35348eb9e5a2f0a439c5f700ce175c305912f10e62eb46d98cf9208a3cac5f848738bee1a5c31a882510721a9a032cca719562a2c3108f91104a3cdc03284a922822e4a424c50115890196033870f00ca13e42bd8ab30b422aea032c6211f2217dc406882b0736019438b8cbb0c423e44415839b0bee203403284a908d2019c34388491f2220942fb8067174a23ac37d8bac909318847c888231f3220942fb846910e61b0c335884880cb2f6c0328685196501960338dbd19fe12a475a8d25176630bc03280350c7d2f6e394806707ce0fbc3878501170b075c22e8aac9517019c1f383ef1a522a2c6af845d1a0a2dee2268aac951735346a4862108d2019c34386851aa235542f99029104a23ac37d8d5891d7190434b884991d61752406c06b10911fb60228d490bee18842c884650a5a366431a882510463cdc7cc8bc30fb6314463c83572635019602f8065183612a45bd47bd809e43fa3a8cdb7225a316a2e3cc57225a36ca2a4cd5f1b3a40fc6df45259786147c3a8451d80ce165426a892109a5123626e8c26834f091c308812719da019c8708bae81672ea45c583f907de) (ReplayFast.packedGroup 6 0x1d7c1cd8f37105640fc3bb8d931d4a1be43f84005800a05560aa80cf08da018400184ef0a3a019c38882471242182c10391b7024e18a40d684c117c62fac5e58bc70bee165a0d6c247019e182c09380611a9a080c6828cdd00ba213a0aac0cf000613bc28e806707f20fbc12381551aa2080c3058669024e341418781ad19b90556067846d00c2000c277851d0e22091c01a81551b42182c10391b7070a049c68a86130c5233b46d2820585e614920aac061006a020c067800309de12d42fb8f950fe63cdc3b2882502aa41a413541558bee055489f8cf082ab033c0308247024e183c6d987771d4a1be4144854f1a6d0186067800300ce01841028155174a2e5c490826b1b1a2dda0aac155040632bc135c46d0006019c3898711048e248430585ef0c2618a43228bea840711b43898711048e35446aa860b0c5217ba0aac00309de1474033824702aa3544490860b040e2f4c0938d05057a337409a82f31085055630a800300ce17dc2508635104a3cdc816826b211e0554148912d040509ae03385950b16164413d41558c2a000c2fb8635104a3cdc8168073008a11b4277851d00ce091c2ac800102aa24843058127179642c45e3415587ce2f9c0aa84e118450816030846d000613bc28e80670e260fe438883ef048e36846a689210c162f8c09385ef1a2a130467686291b4a0c3c0d6c2f3151901860308cab193612840d68073048e049c307806720a618c47a6909300ce162c2c8911106b506b600184bf0c9a11b4277851d00ce1c4c3888591048e1a3431485ef0c1e06b467c84a119d214b428b8aae835b186c31485f30e261c3c31c88251e6e3af4000931102dd0186030864d08da000c27780670e261c441238ba117522e5c2f98629097e17bc3078bad035a40a441288231e6e210475e85fb00022e7c29485d3040a2e2c0b782ef1ef10816314905300fe0dbc7a685370a8a1b3c5d841ad9742185c5d890af096905560a080b71f8602c4015814582e2115a030c64d000b19a4873800380c2328c00180050b8e35aa002c00300c235ac00181451b4a353401a8ca3000a17f4236806707f20fbc1238d15098e2f8c025820504d61eac318905300fe049c18988911e9a0dbc30781431f72055429b81c5093a369c1158c7d1b22016c0d68779207d09ae69a8d151b4a33b430f82f31e1e12740f68d90840b328c0018d15028a36946a6826b098a369c676805d20461e8424e8276828b000c6a68ca308da019c38987110b22091c31485ef0c1e12746d3852d0a3e3642001cca3000a0184033871307ce0fbc38785f3000605146a18d55093e18a43428b970cfe357c28082ef0ec60cfc22e84c519b905160018ca3028a08122a4c06f12ed08160308c9f00ce1c4c388824708da127c5d486290bde183c24e8bad0b2214b428f8b9e828b000c651806100ce020c0a28d73040a12c438786851afa2b1c2c086f90ae61d8c6bd8abf076a1b34551420580c2020c2588d7300ce0f9c1f7870f0d0a11741028d7c828b000c65180050be6019c0a2826b0a9236dc2b48cf50c36159a2b4d053071636ec30b85678b2612746cb45498e261c3c314867f05de1314647833f80ba05ba0a2cca3093a000c6518067067e186c30b90c71e6e18f4415839b028a34cc6748d9b0ace3d7c63c433f800a0cfc79b8355904a40a219fc46d000a17cc03387130e220f9c1f7870f048e18e4415839b028a365c31485ef0c1e1a142808b850a91051601a903f211e0cfc30e81451969000e0018c92828b019c123860f225a051219fc0671a5234cc69e908f225a3102135c0670e22183c896826a8007328c067849f1946033c2368615000a19a42f9806707f20fbc123833f172e18e4411882910563c0c1aa8f690736177466e87ab0c62414c03f8127098a0dbc7a6860f1a52127429b8d591a9215a40f68c4517ba000c0278bd318de055c44845dd85e61742262c0670b161644318905300fe44441c58f4d093a155219fc33f20d6209479b8ca3019e185400280670b224be48468b7f225a2ae424e852c867f41ac4128f371946033c033833f093a2e7c847851716fe44b45d643bf85de0bcc3d58b8a867f41ac4128f371946001401a84c51f2905160938c3a819f018464f400580c20cfc6a18d6f00ce24845eb8d6b1a121a0c6b9800517361d2c15e860b008a09c41f383ef0e1e41ac41387bb0f6e304c03681450d0e02c46be8501077e1d8a002c06712422f5c6b58d090262001483586831ae500b67d3883c800b17dc033892117ae00e4412882b1e6e1da41cd802d08f62f7404482bd0a2a076c002805b019e31cc10e8169190a312219fc0670e261c44123846d067e35346d089210c162f8c09385ef1a2a00e467686130c52369417985250b8f127c5d0452582620174877433f88da019c38987110b22091c19f86290bde182c3078d511b6612746c9852d0a3f145c55c43a7a17a156219fc525067e0e9c6d884f9040d0e9e30a906b104a3cdc01683a7006a127c5d243a7805a019c28f826f0c1e36cc2ac83a68a9f159c63f451f808a127428f402d80ce4764103802d12dd14961238d511aaa3414305812719ba213c02e849f172d0cfe123833f261e182c093901c867f11b403387130b2a0fec2c58247067e3464490860b1796049c7cd803919ae1a1c24e870319121c2a19fc8251e6e)) (q (ReplayFast.packedGroup 6 0x1a46c3882510721ab434b8d8b0c5a18bc6b18ce5248e3432093c02d000a00246bf80670006432c19b93130c222ebc2c883590f7a36242988c4d224e146c6c185f51d8601a6314862b0c4e358c4c780691b15002603380032196002435d81268013019c001802d001218443de85910a62049a004c0030012049e27c9126801300b4001931300ce432c19b8515094a125c0048b931a6a34cc69e8d2d0bea017c0348d3f0c4e18bc69d8cd9109e3402004c0032626049c3178627094a00247ea8ba08013000c2529313024e18bc313849700ce432c1f383f506ce061c097863d10463c0c0048ce11ae622cc684400987f20fbc1878c9300064c4c309882300be20ac1cd8f03005a019c984800919ea419c82540098e1e408c67481ed001104be5cd8b8f17522e2c035884e824f000c03390cb005a3dfa047c1ed0e9d00b60168005194501967dd85ca805b128c001400580060194253808f005a001403380032196049c09986bb0e1a164445693130c5e189c31684ef175e18f44118f03192604bc76187410e7e355c2788aa5153e0e8c4e5413380064c4c36f8127811e00140aa8002819f123c2a8408f800a0194001861100ce1644232808e800b019c0018baf0c2211ac3898711224e0014059cfaf1ae90016001912700ce2ebc6ba8003224e0194253800500ce2ebc05986651b2502ce001861100ca129c9898627224e00140338baf0166033c093912d0f7a1c22059c00300ca126c25393130c4e449c01680050c26019c5d783f907ce02cc232870b23021cfc4bf84f5156d033e00180650936449c0028067175e146c06784650cca35bc69b8cf1209e3a92093c66518ad02ce05980cf8cca36ca059c5f50c6a19944118d6f19e23a947cc806b206901a634b90351f7a1ab2016c065000a000c0338611175e16442538da1005a11943de85310cca449a016c0650006129c6c882911ad64c4c308846b0e261c4469a806919da3ebc0164069a09e13746d586271b49019600180650166033c05980670006184403487bd21960d6403280052626184c5d782bd08d61c4c38881271ade35dc62489210bea00c45eb81331a1206b431b8ce1104e20ac7d787bb073635cc18f87b7010e0bbc6098c7307124782093c247000618440938c8f000602cc1238611024e04cc2c5846b0e2616541fd8f9b000a017413b91228167019c0018065000a2ebc15e9313174a2e6c490862916ee2e3c5d08ba9026a0efc421406980ca000c989861108d6019c389859507f6162c1f783f5048e01a45cd8b93024e3e6c3148b8b072a2ec41ba80b280d30194001931300d218c464f406980ca000c03480cf834e35aa034c13300ca001400193130c26019c0348921019e2f5c6848d2d19c200bc292805d20320bcc6bd86271ae5033e09980032626184c0338baf057a1844029846b0e2616541fd858b07de0fd41238f9b0c520e54101826b019e340469d820519b1033e23580cf19ae33d431e8843104e20ac17a87bb0736301c1918bdd034a076c0f3897b03da319c61d8ce90a8e3ada067c05d2032348c1218dba80d3019c0018baf057a4c4c6b78d1919e218a402e82431b610196034813300be000c032871308d61c443088faf000a019c01684dd1b6224848958bea80d31c4c001846b0e22184413d806580060194245800509de019c5d78da10cca033a032c065040e0014033805f217e04cc044802f00d224841004133800a019c09b81331a3224845e54065800a000c98980670c4e019402f828919e2335c490813704d6448a144c00300be4c4c313800504ee324c09b90bf107909de001861100ce00c413589211d4a315c80c87bd1a6d09ae001861100ce00bc2a987bd0405019600193130c4e019c865833717162ec4035901917260d645d686970eee01862fa882510721aa2002c4ef00064c4c326806104ee00145cd806700064c4c0308277174217cc309870f09160a245c5826b0c4e18e45d8806510450a2603082770006184423587130e2209ee7d7820684ef019c0018baf0c9a0fe41f382e926260a4413b862b04f60a246098d6b1a1233842f99300851309dc0338003175e19341fc83e705d209ec98986270c56184c26f8c07185a307c03585f30c72208c7818f99094e40d4983427780ce000c5d7864d07f20f9c174828904ee09ee03380032196014c23583f50b22091c13d428985220a246b942918936000a144c64d00ce000c5d783f907ce0ba4001849b00ce432c029846b07ea164412384e1182609ee0368141016e3ee40588f771e5234e40b0427789be1232135cb9b040f13745d4415580ce3dfc86540618c9a01840aa420397c62f1c5f992e3179d0556277800326260014169410783da1f32047c7bd0a610186001931300c2189c31584990c9a15ec8938f2f0e02325c990808f191d033e083912680c313bc43b402d89ba3692002c6290d19000e00184ef00c2020c06780050c6201fc7a685730969001600280cf00c2000c01685f302aa341466e805d067e3b6c1778f791aa90556001800500c200b43288f37104a2fc4647402d9a9a345467680350bfa12fc09b802d08f10016030800302aa35446d080350bee00146788d19035b186c09b8ce6800b055412387110e26033c23680051b6218a42f7860f1b6601846a880351b42000c0338eb51a32308c09b80590112) (q (ReplayFast.packedGroup 6 0x1a6e32186668c7f016431f45fd83ba17f2291c69b0a461afa468c6db1f09232e39f8690918f1c3c2218f18917706c40dd80e09167012c16e835f240922b60a18fd6802f005c77d40b3802e02ca453c01725dd229600b92da913f005c85c436b802e0daa44cc01719a1224600b8f6c911f005c956488b802e3472442c017258921e600b8d7090ef005c7694873802e4372435c0171e51218e00b9276909f005c93c4849802e43ca33dc0170cf5210e00b8ccc9083005c6a0482d802e340a414c0171a8d1fe600b87f8901b005c45346e5802e1b92404c01717311fee00b87fa8fef005c5c147f3802e20223f8c0170fed1fbe00b89868fdb005c8db47eb802e30823e7c01717fd1eee00b8c0c8f6f005c60e47ab802e488a3d2c0171ea51e8600b92348ef3005c7aa4777802e46ba3b4c01717ed1d9600b8eb68ea3005c7db474f802e3eba2f7c0170bdd00ae00b802a8d8b186c02e85f900661b1483c874f01160e84839913e8e9f17e441646c58c3617e43d246af8b5a1b6438f4699875e3df22ffc137224917f6019805b0115133e0ab81f70086133a2dcc39f22990bf61d1925080c70bf4031816e8b2f49c43ef45698c323d02163c5fd007e0b1c86741d1874a07422a7c01705d20b9405b8f568437005c21c82b106523c54722821b07ca1abc015905f22dd13061f883e306c5038600b80d701c111c600b80dd202503160628471156e158c55a44718aca158455e40c5939a27442af89ce80af005c02b80c488df004c80a446d8d32493a19fc54d1de23cfa0aac31d1ac1005e4778155002d0c7e0889218802f15a400b8ff908de250a00bc5ff002e0cfc2ae831e802f229400b86c5067e157423684710ac624544a4893b08020e9421184530fba21341ba92ff11ae1b047e5433f8ad2249c2cb84c11116108c19f8901063a35843f287d50b7613bc2dc92d6867f153c19f92e88e9721342a64713822210fc7a846ff88021bfa1bacef3109a3b8c1ba92fe8dff0e9422946cf8b5e0802362c569124d130626085fe8d5b16a438f44c18a9e130497446a989ba3a42335c4331e4d15a63a085688cab038c17146518a061a4231bc42f11e5189e1e582aa8c3f1d04385445f8e82117a30ec4370e41185e3a08e4a8c0310b4337810322e517fe7fc89428be34a1c79f42d38b060b4a2eed2871941174e208872922d5171e3a08126839704440e545c1815249822dcc57b19a911be00b846e8b2f005c4a445699f9a23ba161c2c70585080608882008acf1ca4797446f92921cac493446b883e1152135c00307f20f9c172420787d23eb2101c111218907469728ef524c9061e1dc91fa8053067c07f8de8804b105c237401f886e1cdc8e34017802e05544774017802e15a4014801f004a11ac2b381d10232061c101820710d6223c13588c70a7f040c18d8df484d71ccc33c882120021be446583a304d638aa103c567004a007c08c846b005207442368207034206a4431889902021b6c6fc853f1c01081e2368e2d1bd2138c08081051c6a19e443c4203802e159c012801f023215a4235802903a2227c44288d109ea04042108de9046609ac3c6891b0eae3bb433484e8830f335427c854e802f081c3998029003e16e42cb88bb040e22942cb820708d6061c00b893702d2080a0c3c57b030d16e62d8929525e911ae399846a8b2f13042a7448d888212322c9c503015605422c8c443062915a6493873b086e3d1c2b483cb25a115a68d289268acf1ccc014801f004a16c447e8443252a48da2a9c8c1071a1fa22a7c59d126115160b592fa8a77104482a4339887a0ed436d833922f10ea6206873b086e4742121c3a90485147e79f810509e245fa28ec0032199146e35d857f186d11be0718f1c88d70c54221846d0052007c23887331f0e16b436c81cf0ab50cfe237846b0cca0cfa263c317098b0abc0828c9c898311bc23584ff01ca135224ec3a11bd905562c28154891b19e418943c1881a0f04767447981ca08a222ec443242910c6194843d120d0fd62218cc6877f0ca41d4843107250e5621a91d0870b0f1412b836886eb0674360855686b71ca48c1433f81de1362191c43d1fa10c7e18f89370aca22940aa88ee863f11ac2388e2485eb046c86242d38e7e14042e242918d7e1c32144c1011bd109f621a913484f710fc90a4277881e4152135c19f03462342121c40d200d081e236846b0b0a02ac25842058aee4022101c93b114a00a400f88d703a206847074201887e08fa0f5c4dd1d4d069e206880e834b1ccc94a418788da11ac28184aa82ab11b423580af096104d620684608267185c840412f9e063e648599078824f10448b541078b561702059c411173101a62fe827c80cf38c471785b91c7500b60168e2d0a7a3a22016c53b0a7238e2004c4df1c0100162ff8f968007091c388871300ce000c2358baf0c22432c9898337000a00b40048d7f024e34c40348515224e34346c180b308d61c4c2ca83fb0b163394097849b1f362e740838d8a825f33946b1898f209e213c6c586271b0d01a600480051b06002400281271a6200b46bf80032626019c034912d189a07ac0978d870c5218ac3138d63131e1d3c6c5412f8012019c034800321962ebc33486bb1d86449a034c009000a000c98986131b124214002800900064c4c03390cb066e00b46bf8d890bea) (ReplayFast.packedGroup 6 0x1bfc3ee8ef3046610040e88abf0fca1f5442683a510de067497f91df0d8221f416a889789fe3e2243ec55d09c216ea2f2c1d70b3e28542cd8ab911da4b7c2f2898501ca47144a68c8d155a274c8f592c31536062c0bc83df07c621ec56384230dfe1f74426854d0e362a4c33489ca90f740bc4a190c4901f337c8ff45e583ae4b7c2cf8a150bca2b1c43d880f155921ee7728a892426171c549480f8bca2b1c0eb859b15724b7c2cf8a151006108c40784551ac210045448c3d1535203e2cf8a1525be200c0eb859b157223b43f187e50ee21f5427a85bb0aba13e423e84b50956020c039813f0186456c7c484b90ef1179639985e490070c6c18e8a93151219ae1588c6c8bdb107c27487b510060f5c62945e58b3e28540eb80fb1eca19a454984f5020613a4401875b1c962ab420f831b08aa16de1eb87b483af16dc0eb8aac8b6f16d42db87290b362ae496f859f142a2ed420891c513a626141178ac71c96295c2f28a9b101e323461e8a9301862a2418c887a8bcb179455f856f0a0e45e455192fb02c644722f2c42f03421d343669179154508be5da89d3045e392c52b422f886e0c5455f81a10bca2a8c8008669020213a4780822e8bcb10dc18a8abf084e311c3a6878d0d821d5c3908669020213a20ebd2df0b3e28540eb8ee51511075e2d981d7088e1ca42cd8ab911da4b7c2cf8a15080617b4335887d078e179455f8e470d5e1ac435b86750ce217ba43ec44718960f42335c5b303ae1ca42f68aa3083a100c2da859b15724b7c2cf8a150cd6274c1d18c4b153621f42278a85062e2614549889589fe19e4348487d864e10743ee87df1de649c44868a9311fa295a335c57f030230e454485ed154619ac54d86979fe22ebc28d466b873e39ca2f2caad1546107454d85e507a117b636d8eed05d620843348a57098e2a4a2f2c39d077625345518985064e0c746f988c30fbe295c9388f651525177e3a28e4a849b039c7e0401596fe093444a82470bbe4b641738417124622dc7fc89090636221c07380148bbf093444a89230496091c33285df0caa24b42d288b68bbf242418d8886805321f444d8905003a009c21e889d122e073c08b8029119909361268923112a0924335889711ee09aa126c8950d2e23642f285df0492092c2f6824d116e085420b92d911920c3c41688f78d0232ea464c865049210fc46988c90802244464088ec91eb22dc46cc59f1069005600a801d004e008c2d2859f1251232612482f71289195620b8654912b225446c42f785ee499244acb7f01ea23da446c88d1129230e2108cc3188d22ae1cf832725052196124824b10c9225e219889691270c6c43d488d9186067c481487b9b7203fc3c2486588822a5a430c733118120d67fc893e8f331d240f847398756274234bc39d11550d062d4873885ef1f74779884d171d03d65bb8015004e091c01180f50bd6490407883c503221a5c1a086f705ee1e6470f8e1b1c2238846e98603150644023ccc893063a218443d816710c91a5e01380150322091c7288e711c462adc6f345eb8492091c8a242f785ee39b21a0c6fd24810bde07a8027002a0644709888d0a2a091c721834105ee1e6441a85ca81eb03d41e2924081eb23242f5851501ea1a5c443831d11fd1a5e92082471ce239b472186f70c0639bc73386970d4e20e44ca48c996fe23d454a88ff1142244492083b9123a2324193914d0fba3bcc48688d3121e242415787d09193107420f88c9121e240a2f5c0f51ff209241239241054e17ac3808933015a221a499c8ff127e2284499831d0aca39922f5c027002a065c1238fff122103d692085df0bda1afc28a8015048e008c37e85eb173203d45cb4b998a2a11f412482471ca2396c75190d31d0517ae1248247054e2e640a380e50bd61a4a5ccc5df0bda1afc28a8247172f088c2958e511bce39c474182c5858a2f525c9c317089d227610b889c971f30a488f91de9193108420e88c8921f0924125843f170523d6200840311e922d639589449163031c10f489d8e1e110c78f488d9162223444e48b1916222d44874b8b879649025c2c4f919512dfe3a08b7e970704441864b8189fe054a44bc24b049a103c96c90d707f9223644b816d11192dfe7e688ec916b059c45a4b7b91da2dde1e7924091f30f3c47c4b75879e02a46e04ae78d9a4522560c5010d212af63668a8c916305a40b588b0957706844804ab7858a224a2f4c7470bd12ace2d6925c955f040c08088c291574904476489391ea224c0b388aa954b0c746ec4a9f88424a9240fc319103d2a5e33c830e952b228448883a512452a36193925a95170e7c94747278cf21c9a4e8c27f1ef9273618987f30619272e1899109108121be4378230931f0a74758498788420c6c6b48db892ff10fc7da497b994213d46a94977887e044411c43f58b620fd233ec6d70cfa4bb2483c43f120d25be18b845092931cd42c191dc9287042400b493b847e417440449378a1e070c2aa46e78042006c44f46e38dce1b8c2f749318e561bfa493c5a90e7a10dc391491b83ea1dfc229474b8e961f7248ac5ad0e3d241e2d58fb5002e08f2480c4211a1608c247cc0a9042523be8ba8f3e91d7068469348e985b20b7c1fe40a5814a026401548e7816e012400b48e3847e0f7c11345e38bc20ebc19485e30bae1faa46bc6db16e9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39dc72c88470c7a38e402d8822805b3a847448e9b0c32388402e8e39005a0b6c0ef87d3105642147548465041a273a02ec27104de01b465b8cb900ba07f420982470e121acc1a78d750cca1f3c7c7811b046e02f202ece9b01562744062403b9d42002c0188e890c32016470080051c9e1844029851500760a8423282711d520cdc2fa80650c6900ee28a8ea11d36186473b81e50c7a38e4411803b00b702b414e80af1d8e396201dcf7f04e100c624d800b9c42373c018800b00763a2424b8dcf1cb2017402d8ea08077373c0058e5900ba3a8471080310076016e7488137224500ee01d8e2100623a8425188db1d3500ee75080591c0200147278e210062002c72c803b1d4e17cc3418ea48077186c02e805305e63b6c29285f31bca3a9426882e11159002e7508e21006200ec75285f300b63a9c30a800b1d12059402f8639026e20ac748839b094641d474d400b9d42016c753861500763a942f980051c9e388424b86391d2220ac1cd800a80b700ec7528ea1000a393c02c8e011c423ad414d8e7703ce04bc30c829f0fb500ee0028e4f00b238047508e2100763a9c75a829b1cee079c34180b480773a8485f80051c9e38840058e91092e128c7448e9b00be41d2005c13709ba021c0468e891c72079c8888e76800b01647008ea11c4200ec01985f91cb201ac6e780051d4a18240a188251ed644a40058de5057a013426888ad0d363a4402d8ea682873a840a180331cb23a8412782970c6201dc1248eb520b60c2c32182ab070e3d3433f8681100500166e780331cb23a8401d824f000a1e6c7b5839b104a3d042fe86151c723a9c75a8b8d20b501ae750806b1ed6209424d81438ad23a22035d129001600146f282bd1d4a134480d4059828601ac7278ea11c4200ec02c863f229e06b43af839b1bca3a947b5882b0c12134400582bd0d360a5e88b8ea6835b01ac7278e21007600143cd839b0c7d01ae710806b0062050a035c06b0287373c24d8e8909be1294748406b9d423884095807503ce077473b8e3900d6396483887a3073620f2035c3890536444403d82971d1218ac035407580ea04be7448497016b17fc74840758256059427184df00e9022e2e585c9106220ea035c4e31d4d00de73780338066373c01b8e8900d6126c740406b811601ac748408b811638040198dcf15923a847a58de4811738f4750406b8066373c01b849f1d1100ce750806b1d021814019805d0c360b1c76d81ad00eb3a9475386831d2101ae01980371d123a842fc8497035a3a4201bc06b1d4217e40458dcf006606b401b80751d21022e75086250a8e3a444408ea100eb37942fc862500d62adc6e7803315823c0c45e85d11c020bbc0a180b7023601d471c812f016a022a560c5f920652ade2fc90c1152f3c0c87490711c01151e31284df1c023a842fc8ff51102208c8748de480b71854124813709ba443431c8e8900b620ac71c839b11ce023471081e920fa151c74d45498c323d8484088231c423e642a482db1c712a560f481e31c42239c71c4a838daa0cc41cb46578b12161c7c486572239132605d84c91391274627e8fe886b30d6486f49958a4e3302009c013001e07524bcc2190eee0f924a1c72b13e124de1738933a196136a496c675200124a635d82548e0f1ccc2bf8eed07761b6c338867510ee1c1a48bc4ff25ed236620088d890930ebc424490f92f2464a486c73f158123a62af8540918f000c474440d8b62231a0e8c40103a10e56206839486731cdc19c490580ba419a481c3a125e11526021854891af16bc49b472788821c9a373c0130dcd10c61d78430909707e442543f987d60fe239ac73511ad197e32f8c7a91ff109475942cf880e0b3a47bd05d1a5d1ece3f287b286e30f541b847eb88721faa46cc39f2455233665e8c34909310e442448a5882a2292464c40122a922fe200922c901b0ebc40642f9884a0be245bc42d1dfd00de01b9152913b4c4c898435380060d4a44dc427117d21f61dd918490530ed481d43f987f220a23fcc7330ff1200e2d686e30e451c6619886a28bcb494c6b044738e321f72117c1811871075e2108154800f167c2cd8a1525be2ae40eb85e514ae21f44c2822f158e10bc00389d303022ed461c84731559001e2f28a57045e2b1c2178007157e075c2cd8ab925be06842b188f30f163bcc3aa88130a8216ec24584ef08fa4672117c007157e179452b887d130a075c2cd8ab925be167c50a880313a6158c44d873709ea08ba44dc9d314ae2ab421092e518963bcc54d87dd0dfd200e00f8181155a30e421084739512023e2018f8c800f001c556808f158e04f621b87370629023e0038aad0bca295c43e898503ae4b7c21784f5020245cc334874109f21a42003c5e514ae21f44c281d70b3e28542cd92df0842226c563878709ea45c408080070f1a3bcc8bb88030eae1f741e9847309cd001e2f28a571dc63bcc3ee887d130a075c807842125be167c50a859b0f0e13d40808793100604f41e9897b000e023a44dc5e514ae10842cd8ab90a0e21f44c281d70b5a1e1c27a8101194215743c687572362139a43ec5e514ae075c2cd8ab925be167c50a80e5238a25346468aad13a62a6c2108401074a21bc0e8819d157e21f45598ac690fb179452b92df0b3e28548e28aad0842166c55c80e5191a2a6c4a689d303ae) (ReplayFast.packedGroup 6 0x1942f58b8b003a009c4328117121237d4014810510d100a607f88d2804f2194438401d97161c3c10a801d004e105c01f88d3008a21940e78117005201a4443831b155e22346f44069822e007401381cf1c5237d4082888c80cb23b45c592411ff20f3c1e283b9006e248c4a2891d11a62444450840105f9005600a82bd01e9008e39488d3004600da02fc415258501767a78ef51db9016e20088c280b30fb42c6872480a716042e240519dba067c6b640458e1e10f478f403f842a105c78f4037806e24fa01ec01d004e0692011c01d00463d9417a403b835237a201cc1a1051100de45a8922806b096c601403390ee00c63bc8ef8805f1cac4da400b8d22190c3494009822a044c0158873171100161548045054900060008dcf000a3a0401a80090ffa3a82004c63d1d41000675080051d02002472c913d00023a4424f8e891d42002472c861b1cde0014740882300622a5c01c8de4800300047528e6f001239640198e4f008a091c750861b000a3a04322800b1c7a37947448e01028202dc3ca82e100e622947f740019d42002472c861b1cde001474085f70c724c0441288231c023cdc03680691bca43a40a080b71d12127c7488ebd000241240b740099cde3a840028e81196e01c400486130c323a2424f84a11d223a6c01780371d4a12fc1618e4f053a14743078ea9219217ea01bcea100121864744849f1d22128474d86151d4e001474086430c7a209479b8f6b205a379401b8e4f007e2f241648559097a0af475486070ccd00de14e8920801300147408ea1001217dc31c90eb104a3cdc2d0847a806300147408ea10bee209479b847b0a2a208c7cc84a9093e3a6c74483a717a20b6c7548e211c7207dc26781570f3a393a004cea1000a3a0401c803f1bca393c14e89211d4a002425f8e910952127c0a38e9b0a923a22004c0051d023a842fb80391bca00fc727829d12423a9431c88251e6e00f4710912d1d5211d428b85291d36190425084a91d4e3a247488eb5001100be0028e810082010c0228de51c42393c28c82c4805b0cbc8f2400b9d42186c0028e810bee3fd44118645152e3792002cea1005e393c0058dcf094a3a442538e9b005a3a2430c80050062208c7cc82db09be38e470080371cb209244738e6f11023792018c02f1c9e17e40168ff51d1100be0058dcf000a00bc754852b09862e1c1b0912d1dca02bc0ca402f805a3a2430c800b1b9e129c74d802f1c720b6c3e9882b210900be0058dcf094a3a440168e89196e01bc0178e59053a227431581ea805f002c6e7800502ae07dc0178ea90bea01bc016879f1d1100be295879c805b002c24d8dce80173a84002802d1cb200c47448619005e130c754803b09463a6c0058e4f0ea641940f681e3104639dc71c8f9900f60e245be904280170014017803b09463a6c0168e5900623a2430c861100160164893807b1cee14540f28e38807700bc0168e590062020c0028e91096600ec29391271c9d00be0168e5900623a240178e910076393c0058077001100ee0168e5900623a244578e6e805f001425184cd09963a6c6f28ea5005e393c13681db03c6014c71c402f899a128c23f847d005a3964041800500a2002c02c801b00f608447858192805b001430d802f005a1d7c3ae8f6b1f3200ec23e805b0946125c26684cb1d363a246f28ea505b6094c71c884b1c9d016e01d847d005a1d7478185d105de00bc041800500a2016c7278357175639bc77291a320e2066495b90871c01016e016839b1056452a01dc02d073620ac00284c306e63aa2016c03b0059014e0ab805108fa13347858f8a807700bc002861106ae39bc4828de5007611f42668bfb1d22076c8ac403b848e001401783570f2a3a942f98e6f260238044738e3917e2208c7cc861b224e149c74d8a9505b604ba017ce6f1cee020c002803b1bca00bc72c82a90c361b144828e4f073644b4029402f805e00c4744805f229e393c005807700f6380471c81e100e900ee002805b007600c603f803080b7020c73b8e5905521b147278247225a3aa42fa8ddf260238e44738e0080773a2473b803b001601dc03d8e011c7204ac0f0805b00ba3a6a01dce891cee092401d8ea701060aac75a8e010256137c02d8e9109463a6a005ce6f00623a2402f86190492001430880591cee002c6f2802f026205940448ea5073620ac8428ea9098619945c3400b9d121864041800b1c72078402e8e9b096613340f28515224d017630c8005094626547488ea5053e4562005c00500a2055c473802b1c0204ac02d8e9b0a4e07ec005912680b73a2430c8083000a15740f684b3011a13341cd84c300a720ac8428ea88077186400280531d3607b423b882310563e641cd82db09c62f7471c803b1c01016614d87bc80a7128c3544031806239ba01dc8e71bc900c624b8e910062126474d86310bfe0924002805103da078c73b8e3902ae2f041c4802b05323d74420921c8063125c74884991d3618c400280311cee39bc2ff81e31c722f041c483f70532416c11f4031892e3a4424c8e9b03da17fc737402d806e393a005cbe91f1500167378ea100b238040028e4f001600c4744802d0a6e129474880530076396475a81ea80a70a7472c803ba04a20ca016c00b094e00c4744800b000a393c308805300b238047508e9b0076449c01682a1053a)) (q (ReplayFast.packedGroup 6 0x8948ff83e107be037406983be85b713e416d4483a3d6039494081710a4102460bf8a2723b607940de8091041507b60f6921702fa05c42a443e78cde442a05dc5af1896141c10a84cb1df2115c29782230d6e0f7c1f384830a4608f405d8068899716bc283817903160fbc5f68069005212441f643ef8b5e141c10a823b047e238c03483ef20dd0cf620b918a83db48541ef8456816702cc49c88b9067a132c28c81ed11aa10bc26f892f238a11d444444df8b3a14620f6c5af03da151a19ec33d0996146445c89251146137c2e5c59d125d137e211872b0b3624d46ca8163031a244c2008931074a1f743f087e522163bcc42684950faa4bfc0f885bb0d82067426f88d50ada4a122dec4ff02990cf619e87290b7a460c492433d867a14622e1c42f0f0d16f626585190e560cf645c80b3127216f42a385711c8e2f846258f591c323a745d589131c921bf419e8e728b7b06042a3458f848e08f2276ccdf1e65132e059894708d311a449c813d124911a649c86d90b5a11a439991f90d5e230448584cb0cd2235408284ed1e0208ca2c6c6d910c105de28781c302ee42a22acc6750d5d02ce45c80b30ab115a61e685850c3d15667fc892f0b3a25021dfc7b90a9205bc11c40b381663fe41df894d0a8e2502290c22707be152411c88e3036a14840b74549821a15222a7d21905f615260848028877f02cc1df822b0a922ed428c8889124a108423ac4f508e90efe2a48bb50a3223544448925044a4a048ff83e101b61ee40b7903109c613d44a383bf0c02242a293c181044a4a0429345498a32151e2cd89348a530c742108f731ac1149e8ff83e101b61ee40b7802907be15fc28bcfa10471138e21f811b047102ce05988a287ef0bec21d8239047e07042c481e5058e149217dc10d242108c6208917c816722e428c823109c602cc49289350342067417d88d520620efa17dc1a111aa0bec2ce819d0a4e08e449784cf1112145c1fb4527834610ec48f45178e66251c21186ff0fca1f54233c4f50b750fde233847d0af63b621dfc72b128d02ce20884570342145c1fb91c50166167446740b3833a145c20881a321560efc059917d1231145e2088049044d0fde0ce81a10a4e068c1fb90ab11a90fde23480fd077e02cc44184f50a2e16ea1dfc19d003601e403b83f7032e0efc48c43f788ce11a41fb45278e52151a1fbce7b0a4e3a12118c23111720fdc39485290a8f392c46a452987ee138c28c88b9046214a21b8c371070114a639484690a82202c3e589250e5624d446a8947189616c434788c1122647dc48f43f78a3222e423485410eaa205c2dd859d07ee24bc49291c50a8d0fde28c84690a821d5440b85bb0b3a138c45c823107ee24d446a892f0a52151e27a88888a53133c86243f789c624d423485411172202c3ad894708461bfc17dcc4b122508c6234854110161e043c883f7117208c420d8925215a058c0f8839d05f5149602282228a43162416344cf821a133a0f6c411086a07b228ccff91281145e3ff84e689c73fe42cd894089c316f48568f33042a1c3c72f84c90a41041e39f810689bf138461444d1896e00aa267c109008a47aa266c0650052121c297447588ea23520fdc41708b2036422b80e903f511d608084748997107c21088c4897f40c447b8cbd13910fde1fb819b25c9128e0d188c8893f105c22c824708ad12662419220892f1934344447f865224aa23dc745241511de2d585c288eb11a47b18232835702b40d544718156082a232c4b900c90fde23481a10a810fb62d7918c874f096c155439b820613d42f64363a1aa1f7216bcc8d031a10544c082d706c50e1e04289b286e7108c15784030bd10dae15883e1065e0b9478e804b00510d3e21c827f061e0bdc1f8839d06750bd612b897c85c310e48fa42db88fa15f40c08c71214e142c06d80a509690b2627c84b4858f079475c80c0858b16ac0c9823c85870c2c05b8da8853f06dc90c82090212043403240339f0600ca14cc02903220a5e06c822685130444188426d8e6e1872083c583020d00ce64a891503a5005600a8032806300540184009802a0022129c01512f1092e00a87068493005443d4247802a239a052c015014908de00a88ba8437005437141fb802a241a0fbc0150bc507b600a893a83d7005410d41e7802a153a0f2c01508e1038600a80e0802f005400b40b3802a02ca0f1c015114d078600a88a483bf00541b541ad802a223a0d2c01510f1066600a887683270054439416f802a21aa0b2c01510c5051e00a884e828700544244137802a19ea097c0151085046e00a8840822f00543fc40f5802a2032062c0150dc902f600a8808816b00543fd408d802a1fda044c0150fd9021e00a87ea80ff00543e74075802a1eea035c0150f6d01a600a87aa80cb00543d24063802a1e82022c0150ef100fe00a8776807b00543f74037802a1d92015c0150bdd00a600a802a804f231c1374023970a163c88e401d8cde131200ac24b11ea091c00a8655106a00744768b8b16ea008c01e9030804716cc01b80f51245005601388ed11ea007441a8015171608ac2d980230492092c12380f52482105c171839d054e4b640618e431ca639c473383d301061a042fc87e31cd61dc40318139110d009e4768b8b124500565c58923171608ac2d98023002900765bd88ed11ea) (ReplayFast.packedGroup 6 0x1cfc02c42c5962e01445ab82c514f60dc4394838316e200743748af087072d5c1b88b1713620b1453d80ff00a212f402c85b30e2a397c3348731023a2174262882f15e217243328e0686e301641628b17136229ec07f87450c310b1602c815d00a3280402c89b116c6014423d8b57058a0c74226831b08922bc458b8abf06822dc42648a7b020245c43c6878b0eae1f1c91f86690e2e492c5a4819f07062a3413a8c8116650b164d8847b16ae01443948b6300b211dc53d8421058a2c5c1b88b71020245c43c687570baa48fa1b8c5a923e219a408085dc858b11dc53d8a01136211ec5ab805116c6016416280ff08421ca424f843d16920e8c0cf8371045a1b043c68ef30d5a1ec43ee86690a69127e2d480ff0e521c9433485f086e310841d1819f045a1e343c58ef30f621f1c3ee837088ef014439480590a0211da23dc0510e521384231444b819213cc0808784858b2dc4669878d0eae49ba028ca0100b226c423d8b57058a29ec028831d06362bc458b8abf06822dc492687771692074c200844b033e1cfc59983c51c7d014623d8b57058a29ec2108a0113620164028834116e2127c2f28af0893f280402e876480a329ec58b8051067e2dc2028c0ff093e108402842c5936211ec5ab8b6300b20b14264c31d06362bc458b81fb09910b165b182c509931694526449f8e6a2d22162c9b100b228045b1847b16ae127c58b81fb12fe2bc416280fd01962ccc27983a50eb1127e24f878116e1127e2d28a4d083e4314818849f15e2032c6b092570fc511ee5b1857909922dc402c89b10bbe10cc3038a4d019211ea2efca7b067e2c5a264ca7b00b226c42648a4d0bbe0d0402c873d14f628044d88b1701fe0c645788abf081e474c08e8b4903a64a8a2efc5df06822c5a2efc0c9210603fc84f876e8af3280402c85df0af2293223dc74508f603dc6f347b78e223e022eac6691219031606288c0816702cc2ea47ab8566064a3a1c40f22f915e62d58743072a15e40ca8e2302ce05a459647a58cca1a4a3d1c43f042e199420982b10b9a436466d826b01da01fc72289ca8f0b1e14614462d895618b4656405980b22dba164c47d0af60b223d0c57b1a251e7e33280ef1ac91e763328d648e0f109454645b7823644ca273c0ef1f81016602c89b10dfa1c1c5ab84e716e216dc2738b71073623f458b439b86360e6c33488fa8b6f16c45ab8a010e5203ec46091f90cd21b6c58b8b49083e0c6c27a810307460d8c2db844e8a6b14d4181479b8636107c1578c191509139e3c38b1709ea139c578866b0f2316745b144e788461cac18e8d610fba1f8c3f2859b0b3a3cec3b887d516d22d8c2dd855d09f211f465684ab096a122c249808309ce04fc07e80c32266011485347878e561802383c70716dd1e0693788010a991de62bd875f89f211f4348867719591d768c3862f04fe1bb2383c70700b1180627a86008e0f10d437e84111f8a2afa02cc05916dd171e7b986fe87030e8c66440598b8e26c43838a7b16ae1d7c3878421140201642948af10562123407e82331de61f7437f875d1666114c209839d074607ac5a440598cf2110438784210e52016441086c11dda32845a4878b1de60e8c0cf863f0f8e1f741c08b33150a0c947898af08ebf29ec2e389b10e0e2dc45ab872b14021d7c578875d0eef0bf43b2cb49249a2afa3afcb570e5610845008403063a0bf46b08b490fba3bcc4268c2923be03f43349209157d1c1e3838b568ebb10142008a4d16663b943a9cc4b25791c1e53d89b1162e1b9607f831b1b5d171e5b786e50b8e1bf2372c6e50a760474383827713621d4c40f8a2b018e13d40808dd11bf613e407b47538b3e2882383c59f14191b965008b7114f62c5c19f86fd08221ca42319179073a074c37246fd8b3e2932374c6651e5d1b9655f8a7b082245f45a4819f13622c5c07f83cb023a37b2270c3cb157d13268568f33042a1c3c2d48e5f124e1cf482b91dd099213848eb85988dc71cfc2bc42c5882a089c7d18189058a33cc46690a0858b10ec16280b71f691b16044836a8d5319bc27891728d37018c349467b862e0072333cf3f020a19bc8bf463fa4ea3d3a0aec4fd11bd01ee0ae807a8c73108c201854d062e3ba231ac73b1c9501ee03d81d48c6301fc189462588420c5c6e58f3e8c3b041430cc11d1c05184619483ab0675182615884391e2a1b2c66d826b051a0222303c745024d18160bc911c8bff038424390a684d309a479045fd84ae46f22fdc19d156517e635d90f08bef066438245ef822e17b635c82548bd702d43914519878e24a2059c0b30b3e14622f4c6dd0da600aa2f1c2b70325163e1da8fe081673fe4059894084fb10d42d7858f04f9145e94080db017605bc28b40a381462e4404b80288ba30e9454f42218442062c1f78247017a01e41f645cb832608e22a3c5af00d20902297c6bb0dd111d638581651e5d11a623e82c8816722e405985468177036c0758028816702cc05d89470b3a24bc23482db114511a62b18468817702cc625891301762354217852f114611d41138f3307be0f8c492872b0dfe0cfc3ee8f35121511d646a842f08ea222407285ca817702ec49c8563114614be16d85ca8177157405d4523844a0f7c90a4499839201a402284988493110c1244521809a3f1a26fc7330e05132e2818152877f))) (q (q (ReplayFast.packedGroup 6 0x15563a7909889bf0f147bf446b856a313a03ec5070aa201f481040cf8ade1b6426f406f88d6033c03785f9259911ae0379118819f01bc96e859f00de033c5204221863611aa067c06f0aaa033c2cf840122324b3450790f1130e1adc3588a2f00fe35d2067c06f0b5e085c2b99119259a141c87887310442033c0cc46eb8b3e28e22aac59f00de28e2290c5070ade48ca1e1c59f14810d662b79285044315bc36e872481db121c07684da839f2db42d18a52826703b491e893682570f0c604406f844201bc39985770db2105c7c9812b0e1606cc0fc813280df08840e7806e86a313c44d5434b80561ae414cc5730e0507862b9855480df01bc11085ad0db21ccc3938591023a380c3b381e112961594082899283c315cc74e406f8442105c0378b951566073c0c0860501b208a20e7cab30ade1b642d685070aa201f45808b95082e055c0bc829882af105c22b413388f608a2037c06f0aee088436c84171f2604ac0d9847b045205f42ea8604825715dc36c85ad0aaa143c3af406f8ae60d4477282210db2105c095806f045204cc29084de82671b6400084f501d33a3473e8e1702663a3a037c5ad0db203a40ab81cf1ef607847ad849100de12ca0e7c5ad0db203a40ab870f082e0854255807d039e10f41a541e1875e1baa095c5ad0db203a40008ee5082e1ccc39388671f0e3a7448a87230e061c2c7518e03202e1a0c1f58fc71ce20b94741812b10960d6415081331b8903a62aa81e101d10d462c68220869712d40218751032e0d2c1fe83510e1112ee32380bf09751bae21e86eb082e08548268e6321f20acc0e681c500511d9612b8eea8aaf0c6c549447f88f60ba222cc3af08fd08861108ee5259507862ab849103c211623afc47b08b11d762cd89ae8eb319ac08e4745884624c21f6c56f07d91cf625c80448e6b432c25846f78dde1bdc1b3434d80060d32133c26705cd1cc6914865e8e4b141c0cc85e9090a14b21ecc2b107b11c861dc82a287270cbc1c946a38a1a1a8a010c0210a1e45821ecc41707b116e620085b88c0b06f4302447b81b211ea30cc59b0c3108867728221044b16745b34221844a088477287210c5e312c217859d13ee2cac92986fe81d3105c287845908ae03a40cb42259dca105c11292bc8e433b94963422184423b9496446cb8b362cc2356cedd16451aa61f5905d0ea11a7e2d7843f047e08f40e1811a84430884317cee5257915d62ba8f928c3316745b046078cf23482302c1b3005112b624884ac8be306cc0b8820c8bbf15d42ef45e58ea20ff22efc029014a47ca2eec42d0d51088620b856f08b2088422b45d581b211620f0c0d903c116fe3c089ee805f00bc4d345a98aee11dc90b81b920c2235c03c8029016e11622c1c01b001e065a136c0b50cea09b22bccdb901fe1e0a29ac27f076e493a28bc669098901ee03d830c89c335945c280231b861192166c7a90802107c15782cd24e111ee07480288683142c30241398d3e057c2894051875e436a01ec051231204e402889b116ae0c7418d8af1162e2afc158847b06822dc4211803d22f610e492583b711ba09fc53d866901fa1b2c61487290f1e215c2c18ed4807b0d042c1873f079e112c80f870b007a2bac52688cb09fa16945b1447b96de2d5c09c89b1063a11ec57844c9974619e4220873318b21c843688088893f10e48e44497879e407c386875d0e15117e31786ec88970a0404b926085730f3c92141e381121a2a0bfc43f0562105c23b814509c6046c0b7907f047d04e6028817f1f4a05fc2648af100a226c45ab82b914f6078c5b8845f149a031c2258b630b0645c4080878d0ee2168c09c8b69010611a222fc42115e23c44599801d162e45c477987dd1ac22a14394839d073e160c5a48abf04fe0c0e8c3870c857305fc083805083c701444a4817f80a246245b784c915e201444d88b5702fe2dc439584231ac21f7477981e30572328453d42b98b3a2d8c2cf8a4d087e166c22f8b6883c72d5c5b8872b24262c5a0bfc9b109922bc402883030dfa078c53d84210a521ca441086db0dae1b445a48ca112f63bcc06587dd16c62a14031839f05722ccc55f80b502fe3f7a0f1c1e325021e42181c6fd09922bc458b82af083e26c4028849f14f614a407f8db90e521e243c68ef30f521ec43ee8303150a19a47768b49073e2ccc0bf84150452030c44991fd09de125a264cff9099111ee23d879089932dbc37e8b6f0b3a3b945b1449f80a2110c2d88da320621ccc1758723166606745a486c1119111ee77286fc830b061410640a3814648e223bc417252d117e2bf8225030247fc1f087b90a2d11261e6845e870710441b8c3cd1f650b1633c84410562324486c415d904219e436b86d100a7018c345405193620164028805309fa05745ab831d15e2199439f869282bb28041628b1706822dc427e86070e8a05745268a7b22e21e243b981a70f4a2ccc5788167081222c2162c4fd06360c645ab8af10e8a1e92029c9b100b20144162837116ae13f41c18a7b08921ca4029444986822dc42118f7308aa35842028af10cd629321b8c059058a01443038a4d0e8a16043af85a316d10b1658b805913620b1420f838314f60dc42248b7119a61e3477987b10fba2b7485286c107ae113c2c0839d0e15112602c905900a10e0e02880590b560dc42c085be86e3) (ReplayFast.packedGroup 6 0x201a1a2c58f147907a617482e707e20acc12c8193072d07362b191ec838b0444028c43b00a208e209fc111218625da028c2fb07ee07040f28f0b0292010c11140418a060102023ccdb00fd00b62ce802d13ed00c607a83fb10dd00b62ce80471176011c30392bd038a16744538051005a108c20e8b42805b16740288b67114e16749668b01028600b43c1862108a61f943ea87e30ee21f7c3df87dd109a011c97f871b0d8219a401886a5168226ac5728b2b064e22ac18e84f5068a16ec0f48747058204fa0e2c59d005a1e0c4538621118a014695e859d114e00b43c18047259a0144283856f24664b249658ae50ba22caa016c0470c0e00b4023859d114e1b3c46586211189050e1d288b4805b011c966802d00a31b8421c8215082a0ebc0fb83291a5601440e69041005607140a18feb222a00a41b282b7069900b62ce88a7008e4b345b386cf16561d143ee8a77005a4af2465c0470d9e181c02392cd114e167401288c508022cac58092ba918b2d0453b82fd16cd230e20e842114d9062e2108380806316bc21f856f1df2235c03e818b0062046c90e48bd8fba3bcc7b848bb8e52480445388b98e562d9a45ac3a3163d229e2ce88a716a122c62018405143d22be2108403070122b62b9870c914f011c21987411e8e4b32451c6690ce6228a446c88d15ed22962b7870c91471c740cc927c91430f2c50a489d8a0602b40a9488f8b661d8a446c72b15bd222633b90fc910f10447e289849107140c147c6770d2109c6041814c809f0a3c18840258872085420b82b101c6009407a86550e9e1edc1148089009e25b4138410f8216043c0144881877209fc43dc0ad055121e6001805690ef0224012402d88723bcc4268f35171e0f8c15b828b008a00b4114487394ea1cac540487180fe1942437c3af03d501060a78151008203e2435c0fd0bb921a68bc8b4090cf1ca4432461f8ae6187a432c8490a3d218e04f82a68a8b15942a2484f8b3e283a425c42d2551187e370861e808f011c2ce87411f9a2ac2424c6690ca1187e1da861e8eeb040c3ba48478b3e294a421c54d1369210606588f08fdf1e5434647eb8cc6332a198c39707320fc41978331050e0a1404487ee8f5318ac6c246bd8d7a063c887462188062b922f0c7a90fd513a63a88620804f182c013435d89e213a2067c559019d0d361ae834c84db17841364535887214d241ec3cf1e791c7e399851885af0fc416b442988521c7a2e4c4010b9120ee3c1803c8ab31ccc2ac48358562237239cc4390e7107de21c81f681a3048c0684833888623fa3d9c4030f65205e210886e8e3f068c55e4351887e272a0f5c41303d501be20f841d15f9011e419883500de13bc38f872b16ce13d402383508e3f20cc40b8b11106a01bc27a84ef1e7e0cfc77987dd10061c7c0238b668e3f1e0c4c440478ae616b436c87330e3e1c0c3858f870ab219c43f680cf07a2011c0568491096a449c3dd480187462002415c73310561aba41ac06f09e22d42419c4f100df01bc963872b044a1ca435785590ce2033c95e4831874a10045c9482b8ab219c4067406f80de0d2a40fc3a50802442a3c9c59f0b3a28a2037c79300de16749648819867e2d9a016c02d03c91e4e1a588170b5a1b6495e8507156615bc0ce8551091604143c9481780de4b22406c9ef1e9e2cea3fec7331f0d01be963806f0e561ff41124785878a1e123fec7fd00df4b1c2ce858d162201bc572863916cd01be0378bbd259920265678b030806346a401c41f062e3582400c40522991ffe7b78ade8ffb1ca42c847fb8a061a4a034c06904791fe6201896e8fef010c0a543ef807e053a0c4c5af07de0374471417780860522069c5af02ee062406e80d30a9201a411d41898b5e05dc0c4854911c51fbe01f82e8831310540c482288fdb34ac35c802a826304c46e4476d975612c202bc2b100ad0f96006876d07c91fae4cd810512e91f6e7e689848d8b266c79f89748bcb123c3624335866a17923e9c1990e111b1636e8632853725b4158829b050220fc601847b2492022202bc28b0d8a015c1fe40d1801a03443b6c64d0ed91b16198828d0d891f3e1f881610ea11ef682d82a881031244040402d838a00b20f3c75103cd1eee15392fd1eb91ea6080810314c9011e255804709651d7e385875f0e19011e02392e68f2301dc03682a88f0b095c6a28f1a8f0701bc3a0846300de0f2c00347778b3a27da3b7c691001619fa148d01f05211d7e30785e88e9f0ba430582e2839b0a2c0e690508c4300a423d80c086971674588406f869601bc3948621005e156423580cf1dca26bc2d189688c430d2c03783518e5200bc2d691f90b221b641a889990ebe25ca2e4c40914810d2e037834b0acf19942b3434b86964b1a27bc3cf24c50d2e03787290dd20d2a275c0c31ac90d2e1a5806f06ab1cac112434b80de1ca415e85ad23f215642c886d90d5e0474338834b097a1994772800106aa033e0cc80ce86ab19a427b84f51ee204043c68dff0eae17242758dfd105e18841aa44f794f20d8e2d18a0e86971abc3388669062a106c36c85910ab23e1c2d691f906c634ac1a543638e9e0d8c27b810110310d8e27b8a6914e2298c200839f02060c6c1b1844e8e9f2d045888a7716563dc418d874e8ebf041440c474f8802330a398c11d1bf61c96080810314bd)) (q (ReplayFast.packedGroup 6 0x167c2cd892e8fcf166c5b646ad8636050c3f38929103a1d6c356492982861f9c494893189ea2392494c03d0b1a1fe63008b388fcf0c6c3fc85630b36167c49483a31dba0fec0d187e1092a24bc0f881170fce001a497cb6d1862294a494ca3d18622d1a3fcc03d0b1a18042cd85f916d91d2e3a587f88f4b13fc3d2417789fe039c3328933049901267fd804902ed249e77a92e48143085c387844301f6230486280a1206103e60a8814909fe03e2492c4ff01ca053a104c0a9036e08240b8817d0a9d08d62158234924713fc1dc89218d260234382491f8e661b6c77687050ce219d40cc491d89fe039490349198a06425a48acb870e11084e1098b870e19118628190fa827f10d43a0858f08c20f8c09f4913846e242c07047cf89fe4aba166cffd059913460d8921e861315fc1dd820e8313133c0c442bb89b6135c24284d082c30f840b042b3857610641fe40a186124a6204ac0a1012a00a2131c2e705d2098c1f582b302de08f411c8587021a05cc3e7402ba53e00aa488d217144e1522487c33f16b50ede20382af076d006600c80f900ca3ea2486c10b2439242e1978175233124265d582aa8f833d3c3e088aa8beb13fc2fa48dd84fe044417d897711ba070415b8029013e052402582a68beb10ec17d82390bea053a483c42d23dd23c60548f088b9710ec2e545f5838203822dec8f100550d1e05685bc859f17d498142c1883a100c22787df02ce0c9c16042cd9756473c26c42cb8ee60b3410f42c18f7e1dcc10f8343068e0b2c16082ce920b472c7f948ff874a3c5c46d47d9815248e2239c47308a50ede33787d8853f02a41db829e91a7234c79f4535856214d448747e782c63f7a29ac41708ee038c11488ff02e2043a170c17d04450a8e21187e6826f0eec36d92a701524a7413f8b91054614d4170810b026e00a247fc0a9029105ce0b98183005123de0818101138923d64db81a9137520ce15783171df9114622887dd0f5a1f0c41940698b5e01a21f7c1c307dd23c621c827f077201ac92748ed8b4627f2304c4130c11239e331869291c70f8c15b8cf691870c9c573488582062b32437cff9140520363668a8a8b2f107c1cf83270b2e1ea21b9c317073e0c9c1b948059e7e0e7c469475398ea46d237bc31700b517de9248350897f28040e6ca051fda27b20a1c1cd028601bc394874d01f600b42d884430e1e12fa0a1c59d259a050c3a98b2a8287167403786f714ee07345a0802d16c6050c77987dd0f161f1c2b192cd0e521d3444d92fb07421b040b1882102ae2d4458887a915c90736016859d00de1bdc5b187290e9a0bac75690010db629dc59586790cea19c4476878b092a20140e6816b16be1ca42fb83b9156120161d28b508def1d34310c53b2599050e972880c80df01bc437874d0b3a00b42d983a900b2158c0a18b410dee26ac5a884f50b7620743ad8d1b1562188447e884519011bde2d9802d075201642ce886f02862d040d1856303a64b1c71d8e3107461c0471543a980de21bc3a6859d005a050c9668415075200de20a870f088616c401b903120ba431465e8013112222140d2830901f61bdc64a43a996c6158c96388c316820e8c53b8381157618840b1918a828701bc1d4874c80df00b4037886f0e9a16740a188e3165600f42b18b4103462d442dc87dd100a150c360886082874b343a6863511c501be3a688e30b624b345de820110de1d342ce863516a2050c801806f08a60d2c3ef8b2b16824aa457248e390de00b40e9874d0b3a2d8c59588f111c6239c96348f18346068453648e783a24b22471c7371c7521be47388e310dd23b69728b0711e521be2ce802d10de2d8c96492c703a22caa437c86f0e99239e8cf874c91c73ab43a648698ac60fea3a6c59d16ce00b42ce8b630ac64af4966874d14ee21a45a8872b11c62cac2888b4107f72f340d183fa91c71cac016859d16c6158c3a289030fca2d043ea80bd0b7613d44d54869a59a4af462588688e9b00b42ce8b630ac6068431b842f1de61d343ee86cd16821444595874516a221a63a08e4b0b3a2cac0168b63082229dc31b878b0f8e10a443448df856e00a246dc3a50802113a46ac3a30f51234e77a87a98806107c5c944318a060542191d00106461ea421848cf881e401a466c59f141114960cc85249197068c0d08a6a8a4b15ec38144c18cf21942237c4c108dd0fde0f2822681bb068c3668fb0817b0bec1fb8109017a149402283e101ba07940c99198918b01ac382436b913a1d8a02bc43b082e085c02b43658826085c21d83af065246ac6cf83651e6209941a6806b06d522ee33482e0916b2bc44018b16806f105c07180368fd316c4393867902220a241c887e8858b123416244c98e6619e42648eed1ecd229e39988fd197d1c1e0d1870690531c9408e8f22826f098409b46278df23a72237c3b510521b6c77683390c5620842378d850e0a4814056862690df1cec8ae4037a062431400980370451123638784411c8a0ac4209848d2336042c129803f0ed6222a3d5c7330d1d13062079258850b038c1d582571e36130415981a501260a148d645e387e20f8c1b3436b8f563042004c3b904fe001400488dd0bc646ca02bc2b100ae1edc331808900fe3b4202bc2b10876105c10a8f1d05ca09ac06c805707fa0c3408a836a900f1b0439c43fb8d9a) (q (ReplayFast.packedGroup 6 0xb42bb858310310b9e34c87b905ce2d5c235872b16e23cfc77987dd0dfa3c447728a011d5a2bc446a8b4888d700f45ab84ff067e3cfc5b88ef30e661f7445a866501ce1f2c3f5846b234e17aa2f4c585015643ec385811f041d13162cd8b6885cf1ee434c87f905ce1ca43f684c485cf0b9c1e144f18f7a1a42173c2e709e213166958729085617a444682af062e041479f84c50f1a19a43d882ff04ea13e42f280630d111fe62fc87b90d3217a43fc480b867e2812173c2e710751fe62cd833f16d91fb63d2883a8f970fac1ef918110751ee601b8a7b0bf200dc19845e98ae6160e399858285cf039420a84790cca46043f582e7056a322c2b983610bd21c22198c59b14f106fe07384ff02ee0f3c05485c110da3b0c0a6905b0dc206fc61f83e106611e4e0558b808d5315dc90140918aee024234cc80b15f50ea61d48b0a8b071b642ac86af0ce21fb438143c18e4a2642134d189161500de134803707822bea01bc269006e2c2a289c2870d3106b681881af0b62110c82e90c50e1e085c39b8e61079a27540d684bb1fed0ff62d884ff12a219d439d8e610d35092627f8248854321ac90b417989fe05dc12682a12345056605e84cf02f208e4602814a8257085c23b8417028a3c1478686a904520ff4095815888eb3f942c18fd8800b0a94002929a84d300dc1348b2708ea0f2c54d447584d200dc7f08b2680ef01dc90844598ae611d21fdcca506a509a61fd845907f609a428945bf9122440a2a1c319055e150a289c8a707f70fec01b859f07823c4452043fb806e167c1fd83c10a261d3402f8a4087f7167c01b83fb0e520e5401b84e58b3e1ed452043fb87820fec4de89f312aa16fc4aa8ee5242627621fdc3c109ca1e4c1fd84f1960249a21fdc06f007a158c300812f07f6267c21d83af09e11ed62cd8c4b16a91e4e30089648eeb13d43ba44f1a0be484213ed0ad04fa089a272c3c116b90c0635d836480b3158c2af89fe806f016401b8afa849303948f5824902e7010c0a94059806e01640b983011b0221143c94485883202821fad031218a04240b7809d035e110c2d8905d01c22e02180c03707360fd40b9803700b2167c59c854d0cde21543ab8301177a121451843018a9a21543ab87b10cde0c04569848589e21394245850309090c0620f8317055e0c0413a87938b822a6a1fac037073600dc02c817307ea13fc073920702ed17fe08681090f7201942ff854887eb2ce431c8ad682e700dc0b981838b3a2caa0b9c1730a5e01620b9c03702e61d344f24173806e0e6c2cf803700b22ce431c854d10b21d6c0c184470b3605cc51c8ee5017a401468d8ad0830726e477289d682e728cc7728ad4806f05cc02c83f5006e3c443c94037830600dc3a689e08307060c0164485815643ea1fac05902e6167c02f8a2e82bf0cac0bd815f0a610f1e24284d287531cac58e4263862e3fca0b9c05904c616c4221817304d309a40168037a33e00dc966426984d21ca427f83f5022d09a62d88443075205ce862903120ba04240b9816f022e0f1c13443a98a5e0ea4016919f006e1e1e2cf89c28f0b0704195452f89fe045c39983f58cc21a4a131c059088e16cc1fa82630e521cac3d286d50bfa1d8a131c3f500b214bc1318f112599098e07384130cca098a36ac143140914be1fa80590b3e2ef44e183a901ce166c5258a150d761e1228dc1430eed144e4e1841518964b0c95e43f580b2111c1fa872b111a0c5c289851b257a16142978e648a370f1c28d8ff10afe3c1c0548bae830715dc0c1452f8aba060c5b8855f0a5e2db2289c72b00b228140a1859f00be294a1fac3f51e22144a2f7c59f1445060e4888183122206e404e820a87eb016428984152586050c1fa81430c722812289c59f144618e45294511878a097c3d343f58b3a276a05fd031035e431422e85b10e1e085c29383f5017e1664289812b8bb6045a02cc05902562bec2cf8f11145d04ae02c8511025617bc4ce46ad8daa459a2f7c5ef022e467c42284f7153517be3fc839b8e562ce2095c39b00b2144409589848bdb16945b345118a2226742888059078e111c2f687290bde00ba2f6c0591e2201642f6871f223117b62f68317131917b620f92b908aa1f7442688428a230e6c18d841f0a221cac56b8b39055e23ec334854389ea040c3da4511888e401418d841f00b208843ee87ad0dd61fe422185b111f6431466f866901fa47fc2cd8ff315a90e6e02c839b08b30f1c08b87330bd90e6e02c87871e22211a1c2c6bb031a0e1202cc05907361cac4538a048737255c4f0839b0c02281202cc54300b2267496e85110eb901662a1919f00b21cac59c872b233e167c2cd8a530a222db202cd19f00b21fe457d4059828616cc22c80590d5a1f2a405c80b103b166c589480b989620262cf8a2e8f97166c2cf8b13186228ba356d19f126220743ad8221100610143008af7158e139c52945438a86111c4cc89a30d5a229c01746ad8d5a229c4da46ad90d220ec31c898c8a87150c356872b114e2c72356c54315f6050c58186ad103a1d6c4048801145e2a4c273c25709cd1ab60a185b30d5a2c742c6893100b11ab6434859b007a17e45894543883e0c6c35687290e561f2c2d98b231672163446080590d82158c2a147cb8286229c49445438746068c2a1880b0eb61f2c47049298e56) (ReplayFast.packedGroup 6 0xc3948337011610fc00b84151af223f40138061065a0a0404d82a8804f1ca409a85b30d721acc03f831307f222243b1401780061ca419b808b087e04d42d990c5047208fc01785af002e00243b14017802632f407884f90251000e19b808b00b2005c0278047005a085c07a841305621aec21f802702260454001835305c601345ca81de809b3f0c0c78013009a08f42c38532800704540898003172a227a001c41305624b843b58002804f085c07a8027078a0d1a013c02d042e03d435d8026809f0cdc04587a3002d000e20982b1087e085c0138113022a046c445832b00063c92013c2b1087e08e4273807b17b1005e1af83370116016435d843f002e0ebc1e280870222072427f84a7004e0cac2ed804f02be11f4070415f8e021be434986b500c5009e10b843f0d760f141d781110392129c27f80271896430c65e8dc7064203e2070c52d25e606342694087802e0f141d78059066e022c35d843f010e038487282c881c3121c0c78f430a66004c7ed4087866e022c21f8239066e022c02c86bb002e0ebc1e2808703fa0b22043c487031e3d0c1994017866e022c02c86bb002e0db4043811b02f63092043c337011610fc11c83370116016435d80170bf2002421f823f0b0e038426f815f0a62301440d82a8802f0cdc04580590d7610fc00b8111010e09042c390ed01c315ec02c4087866e022c02c8017087e1aec08884a101c2072427f807b21860f8c63287a0802f1aec21f8017065207dc3c281a5023608fc2c384e3087e064c15b84b9243a0c3433983910e321c1403180870d0a0f1a0d2c487031e0944299818d8a12018a00bc6bb087e005c0c68d7905ae06941b490c3175e071a00bc6bb087e0c1400b832b047a0c8c2714017887e004c65e836301e20fc41f18d45220631945d780170d561362182c56f060a1a7a1a4c47d09f612aa013c34906ae009c5d78c430a65129e243818f0026071e89c853281c304441948785038e038401444a1890e063c35e877f04a214cc28489cc839315bc18281c886c7139c08d850b02f60d8a128c487031e42541284361931e053202cc05906bf01bc3bb43478562139a199c43f002608e20eac3c50b7e13fc1a380ad01ae30ac15481d5050248ec01484b30de61a4c34686f5066601fa02cc05900be4462183c07f0d210b3e08884ff02a1097e1f883e31a8a1d9c6328baf0b99075627f86b90d660a3c03f86fb06221a3496984b280b30cdc0458007060e026c097805881d313d44d140618dce16dc44f4059866e022c02c828f1d461a54359863d00c23aaa02cc3370116001c18380a70d3e00f427c83c500121e8c0ea84a11fde046c02c82832476263c185868d00c61acc19983691036389c4b88c9880b3001c19b808b060e029c04d84f90942044c44887a31fde075434f803d078a002417782a504be0164384862d093625c474a8e851caa0b3c74c405980060cdc04588fd087e085c35986ef06be0d8403f8001105a184c319849b01d2016474a8de10c8a39fa250c69f078a00243d1843f111208e411f8cbd0b1203c426b868100c60c4c18886b3131e35120eac0a7013613e400487a30942129c37a86fb03aa3fbc08d84db06661a04917806283ab1a7c1e2843f04721dd40ea4307878a10fc10b82a9185614541558281000609743768415060e44cc448889f0d6620b2376c4f90f720f14154923b09660aac12e82810a2a30ac00486ed09e2345a376c7a30dea1bec0ea811b06160ccc031868c83ab10fc11c823f197a1bb40ea80f107c60ccc4e691a6865b0a3c79786b3065a319202cc0590abe158c36689e88f731a7c2a3c5730901139e21f90c304710726088843f21c607240e1854701c3038427345bf813e3e7a0d2c415022604540d285be8eff0fc41f18d9e88bf117c3854775878a3f7c61580431f151d9e6cf913a8de713ec05686f3068d1bb603d8bc506cd17368158240808f10fc10b82b10b9a104c0238712851f13e414780631e5d176e46f8fac809f19dc027407180e202c228ac283055101ee1f8807a860f0454089843f042e0aac154830704ba222a273c2b721390c16283830489cb176c2eb86ec897b23dc3b3437789ea255a1b1d2cf06d10c8e2c3818f090e14ca045d16d0116073c0f8cc4b0f0d073e2cd89fc81170b9c29b8699006e050c25e83770e52139439581cf0a2a312c35d81f1057a199443f83630342022c0e98323108d022e71b808b1c650d8e0e781430d76199443f8a5683e300dc34c82e706ee13940e78c4b0e5607c442382e70d32107c4798ef30fba3ab42cf84e683e314dc4398ead03a629c40d183a31c560f1452b41cf8e56107c0a1872903e223cc77987dd06c61ba40e78ead09ce168c5a388d515d9139e51188d514790d8e0f8872b0ac63e8c0b18abb0746166c5b68ead168d07c60a1856310e629e47568a7103460e8c1b18fa31dca058c52e81f10efe1ea21bbc5630286139420f87cb11e6167c77987dd1006001c2738c4b0bde199412b8377049a030c4b4831b0ee9139e3dc84e722311f2e1988c4b109d1ef60e988cb1c751ee621588f31de61f742cd926910062bb2344c9e71fda27e22f5c0e70f3908d6779823485cf45b41734543885a19bc2a1446b80c63b7a173c59d05ce11ac5b1458380de27d2235c2e70d3200dc2ce802d0aee160c5a888b914ee))))) (q (q (q (ReplayFast.packedGroup 6 0xa0619383dd188d09a61939272841f2eac8de420d877606ec1074201815624645d591bd1421057e1cf815e83ff200c34c41fd8d8209d446c41f78032283a0f6c5b90e6628bc8df8a3c83bf1fbc8de414987764a9c21c84d10051006602a81ed003215fc1e681b88033015422185b1003207b40a4880f003201540d38419029207b40fb925f03be21820fbd0c500a9077e221870f042e092c7e988fa8373045c3999150829323f402ac1ed00aa006401e8523259a07b402a8019007a02760dc82170a0e16bc1ac865b096e20da02ac055013a05240d381ed176a060c0c0857f03fe4b1c12881b58b3a2d020d6c327073e40e20a4c225013b07b4293805480cb167450f4055a59a167c511918900ca13d403281a70dd6211c0f6859f00322904211825102aa28f43ee87e5036e10ec1dd884d0faa2a0c97f85bb0d8214e429e839909f201549698e4080cb006496e40558afa1382026c4e302ea083200cc01920624314084816f013a07b402683bf034e01540d680a080ab0fd400c404da42e04340848065037215c4238401983da15fc08a805515b6013402a814903da15fc08a801923122cfa00cc1ed0afe045400c86391605006600c81ec822b0c7c0ef4055809a04540a480550b3e07b41df8a210d9e07dc10040558b3e04540f683bf03fa013408a8149036a0dbc0f6839f00aa1d2c100c3bf145d06d60f683bf034e00dc3678a350b4a2ca208ac1ed077e17bc0a48bcd10a204541778037064e1094938414983da01342f683bf14a504560a48115036a2f3442c875b0b7209a20dac36f009a07b402a8036829307b42bf8149036a2c140efc3bb03bd06d60f6804d003310fc100897702220c7c00c4149963a04561b7804d03da015621f820112ee044400cc26f022a161c0da81af0afe05440a48019002224342ed86770ce61a141e781990e1901360d381ed00aa0132104c57f015611a202acf0524320bec0db829f0b120424489890b059a00a4032809d00a9013624181ed0afe013401b8209231213fc150829d16ba2d5c1408b3e853b0a745b88b4906e62bc2150d215242e0fa42ff429d908e094431c8ada83fb07f45204281876e2b7a104c57f009a120c404404d840225dc0268587036a06bc26641ed853a44640f6859b1b0208245898aed080e18d4140429d8b36069c598428195da2d545a3839f062e1ccc228420991fa07b205fc48302c202fa0f6c7e703da0824300881c841344640b092bc83db07b43ae41ff877649fa0b0d28102c206bc2db816e82c310fc271823d02e205142c3816083db07b42cd918916a907b688c820904de00dc24181ed08024bac2cd828115de2b2c5748ae115b2153436685dd064e0e7c0ff885305e24aaa140c1ed16d20824137803705022d1c18b840103fe2db2140d2eb162a2bfc5e686cd064e0e7c42987c7151e0dfc13a85c0841309bc17d843b0776082445483e1065e0fda137c20112ee04442c481b5035e079416382e10051097e47e803683bf10ec0ef4251979a3b9c2dc4241822204542184205862e07fe1cf82a283fb2e9c52641f7943e0a8451040a188321ccc05041f189ea25a20efc1b711e20844454809d065e153a0eac84b167d0726287820481c3178c07041c79e2244620d3c3370006069c7e78696834f446419b8f11000506962cd8aec831f140c2f4418d863a28420bdc841141629620afc1a9102d04be27a8972822b25dc0da81af063e044421f809d0152176a085c1ff206103867ef830d0c620a74359836880f715fc88c4003811601ec07a80f10006069c246804e800701ec19b808b006203c403d83370116123400182b10826460401680f501c103c607880f500f60cdc04592550992013a078c07b066e022c01880f500f60cdc04584c90f0603c207ac143021616cc03d80f5066e022c15884c90cca1d943b1410b81ea1ca403d8337231e022a07ac06f00f60cdc04582b10cca1d94003407b80f6146a078c00301c312fc4e340d780c60fe4325407b80f607c403d81ce80b301645aa407b80f61ca419b808b01c2312c06b80f10e561f9a078c3370116069c3da40e1866e022c0d3807b0e52026c06bc4410cf203c203dc0e101ea167c03d83370116042c08a8c4b0b362db475680d682532d343038b48822b108474b8381147a4704529410b81ea038403d83370116042c62580d70c22001a085c59f1d2e0bf451e8611142903d603d87b500f60f0a078c8210efa1b5c02940e180060384625833081c3000c42740d78b3649a457688af168d0186037802d0d12160a026c2b7021612e406b80c0802f29346238a3c80070cdc0458003002e069c47e87a3004d005e0018017066e022c47e81a70b3e312c043401780060cdc04581a7002e0132013c143009d005e19b808b002e044436781d5066e022c0018729002e017c27f8111087e03841d780271d7e0b3a013c7290222017c27f86cf01c20ebc030897700263e2c0138dc681c3018421f825f12423eb40079143004e0da2030c6b90d660c1a00bc0030e520cdc0458061066e022c00b8115025e000c03d88a70137167c043ca530e56290203dc337034e022a030c395009901663958b6c809f250c502401780061ca419b808b087e04d400b804d8286250c47e86d4802f000c3948337011610fc09a85b3002e0f1447e8762804f09bc3058f2e802f) (ReplayFast.packedGroup 6 0x66e0cd88e883571ca441086c1059a47040a189ed138e2a2c0018182824f049c39484c0824f1ca409385370356013c055850321f6220c8368592835706ac0d881c18e52049c07a8b2683630cdc0d58247004e1ca4093887316ba18dc3c587c7085209320d5c0f50736009c3948127074a1cac123856310e6068497289010f1605ac24a8b6d03e6069604182c8804f1ca4093826f040604cc013415989f606aa050c1a50142005c0ac80f504aa29a42cf8a390a762c9c9728ef30fba1ccc16687a50d32200c56b41a58142005c07a8255034a471459380a1002e056407a856314d22ce40d092e520161e2c77987551026150426e88e4834b028400b80f50dd5056600b80370406095400b80370382069c0508037167221a459180091535052e96183df23d603940ac40178142095427f814b002e039429d82490e660b343d281a5161629d456f842b1e7e49a43c481cd036106960e88a6314ba0cc42cb81cd14e1005e29b814b066e028412a80d5034a167c50781d114821cec166846f0f4a28bc51e8017144610ac13441a5829609541fe814b0b3e095452081a5145e1ccc8cf87a5147a165c51141a58b6219e43f48727051207f451e414b8142095410291c5029604cc0f58255040a052c8e28337014221a40d2824d967e08f455641a5814221a412a8205029604cc19b81d114e208f4003414b84aa08148e280a1029607ac0a58255040a47140d28b0b067e29d20d2c0a102960e9420081d1221619bc531414b84aa08148e280e50142158c27f91eb2586058c1ff81a516ba2c741d2841f1236166c0418b6d099e052a0d2c20504aa4714050856309fe21a40d28b3f017a49a20d2c25525860ffc8f581631dca03941d284231236020c0a584cf103a18e40d242058142167c1028a4114a621a41a242058142167c29b8255074a10040e88a53141e442c33491190cde28bc2bd828920f60d220f5cb5d03a22a02050c0a101aa09548e28786827f3f8c09f40a181aa000c4f280d5014227c20e6c7331dda1eac36d892d0ce2469c0cc8eaf00c502860e6873304aa0b3405080d50f4a271c4f0862513b9073605081eb04aa081406a8003138e07344e9823d8cd609fc1dc82a5000a2eac48b420581aa271c40589e083d703543c341c1822210fc27f87130562039c126829f106a19dc1b0830c82a732f435082b28143095427f80a1049207ac099c1111249028606a82550a6e0284101811112ee17d40a940a184aa04cc06a800309fe0814050413381aa281409981ad81aa27c2099c133035a18e406a89e0835b03544ee413381aa000c12a84ff0a6e039c3328133029e469c4368549047a07040a9c19d035901b607284ff124a01b40a941eb84aa035477291eb01ca28144ee89f113c207ac41980bd01fa2fa43fb85ca82f3039c33281792175095606a835e841703544e342058e66239c08b41eb83d628120d6c9ed140a27c40d68a0083d727744f689f1080608120c7c4fb031d06fe21c8b4682eb1ccc0ba418f8156039c3328461029a1a3403c856b0a6e0a6c0df417582ea0952047cf49011d05d605589190986063a06ac59f01a905be295830881ab006406a876901c6132a084c3ad03d5035600c80d50e6602ac48c85930b0a140c25986510ff6002c0a980790cea15ac66081470a49037e08b90c5206204340848663035e05bc01f826681ab006416380ab1232164c2c2850308c2054c03c80e701be035401f8121035e082c0ba848919823f72163c0190156164c281815301ce0b842fe82c685c31674509429f8cca093414f80e721b10b5e210844e853f05dc3e741c5863e071213ec41104f9050e0ed814284db175c136429d8d322be207ac1db01e9022e19b808a80070cdc001429b866e0b9a123c1db0e9901be0ed806e8433048c3984201882e0a6a010c219004107fe3b682aa83ef481c12392b483db157c7324019a3120062032ca4b0abe293200cc59d003201945a84019803201942ce8ae48033167400c408f8b82295a00cc1ed0032019453b8421011e26aa0f6c065034e02ac48c8bab237a2ac20ebc9ab130e2c420c6c0ab0a061184836814a80cb01940c682db24d1063603282db034a075c294818d034e26141e784f9015e242484b41d78032019416d8330836349c41938b3e831b0194072879280cb167c0328a4082f702a494640658b3e019209bc1b11215019614f80fd0032069c0c6813702f610841198ef30f1e1f7442b81d700c905ee07b817b12b104de0c6829f01fa069c0fb842104663bcc3ee813705c2080209bc0fd084208cc77987dd03da16740d38a310b72284c09b8a3a83db1084119878f10ae3bcc3ee81a70b3a22c45188a4724ca16e48bb91df073a284c51d86c11175063614f80fd034e07b414e842104663bcc3c787dd10ae075c4ae8a19080216e422a8a1b143a063416791c11449075e20181d712b6200c932896112be0e7c4b182cf238225aa0f6c29f01fa07dc21082331de61f7416b8e9708aa0b340ff81ed062e288a0ffc1a703fe286216bc0fd084208cc77987dd05ae0b84512833f142d0b864018a2e85af03f421082331de61f740d38a390b7228f43ec8a14859f477c334834e859b1ccc44a41df83be481a163c5c1240e0c2c0ef417b940e05ec55242a18c0e00f214fc3c30b3e17bc14e85290b2625a214ec019109d)) (q (ReplayFast.packedGroup 6 0x14e39489c700a6050a0b9c12701d213d410c89f109f2050a093c02101d21ca40b9895712e6050c0ba8999240220848e0803d0d82049a0bac3a511a6263477292dc82e700840b991c1023a05d46fa844d063637dc1dc8a9282e70084074872902e613249008821007a1b040c78a8b13da174456d418f938e29c452e81a3063a23220b9c021023a13d407481751bf605cc27c802c82eb040c0808a6282e713d401080e9007a074c29f89e114c6050c0d0810109f237ba074c729066e001c074810b879e1aa4264867d08963d342c280af03fd03a60038729079e1aa4074919f108a0f3c0b9810b055105ce08b9263066e0c0a074c0e90e2a16d42c28021134e008408e87251c1a059631e882710be1cba074c729026a001c1e785b501d1049e010812681d3008401e8021023a1ca42c2870b0d8205940748127824e2a2c4b9416594c62a2c58140e98042059453880e901fe06d427c8e0a82cb0e7c0818e08826b1614468412988024482093c021134502462c28ecc80c712ec2cc402180423f8c0108063231200b48e292d080c700848c4809100c6280412391c50df902460108091086e04f4031872909fe0b3409a858f019f1e940d58abe8123188401040278c0a479c01440218042018c39480cf02e600b427f869302ca0a64048872b00c6049c01080cf02e600b427f8729031e1a4c330800b0d2219dc2de812900fe013c00180ab0d6201642d1854514a6009c439417380421ca403180cf0aee05d4048802106a90246048817282eb13fc0c783cf237a002c3af4091824e00840318b5702ea07040558091009d05d619b8127004e0084031872916ae21cc0ba802d009e13fc0c7823d0d262cfc348866102ca151403f80590ade1ac438141758042018c5ab81270e5216cc2bb85350ec60f3c8de80a90425049e01081270e562c740b98127083e0084031829b0e5205d40cd802d0f4a0e6c027888d074a0c5c46d87dd0fc23bcc24a81b31e7e21ca0d9c5af031247ac961805902c60f7c2b28798824f049c3948063053605d40cd802d0f4a13fc010818f07721a4c3488005035f18ac3b74127824e05ce010809a824f00843948063053605d40cd802d0f4a013c0558b3f111a05cc4398f4f024e1e220b9c175033600b407284ff0312088c5f492c307be05cc034419b8e5205d443e818f0b8202a47a48460831f0084447417580c60084067cb570e562dc2010c72909820084031829b0e52033c34c819b166600b435787a50cd22c9c2638ad6819f00843948175005a164436c85590ffa1abc18a87a50cd219c41f4841b019e06340c7814f035e131c5818545162506be576854515b5063e2008729005a1e9427f89c714ba298c5388a79062e0c9c0b588ff0d4a1a8c34d418d94ea2cfc5aa854513e105d601080630e5228042ce8b57074a2c5c5b187a515e21ea43ee8ef31e7e167c53d824914990086031829b00421a64394819b166610ac3578669164e041479f851f0f1a2cac3d8818f04c62b5a010c0210e5205d43578671019e44620bac18d0376018c53d8b1710ce2d8c0c78174831b0084031872916ae1abc33880cf1482168c5aa40218e52008407292c307be0c540c640218e1e00840d7417595e20c5c0ba8b490a2e3bb20bac80515e100862d686d90d5e0c540ba867107be41840108227092207920bac31507be06cc0de81e5045207e40ba41bb80c61ca42c883f5233e230407d90c520622114360866901fa06742e08b4915521f5c5b187c90eae0d72036c06d151906c60d08a7083570f2c3498691000a18ac00740678e523f3400340638b3e018c7f18067142904864508462801f1e9c002926d04e6003c7ae40dfa56a416c0ef40ab87362c9a031c06300ce026a031c06300ce02ac11580030e520f0c21081ab01be1e9409092e51de61f742cf8a2f147220c45114121824243440a740ab80c6019c39481b10116167c50780ab259906c63948f65059a050c4e3419b806e29a2055c7a50909023e1f18cfa80db46a43e4406383aa13fc0338729059a063c0cd806d077610f412587ab0db624b42c48705011e06ec11b84d509ae018c3be846d041e0a52047d0f915061afc031860d205501b60368421059a07643c5875501560824230848b1e9217045518ab9035223a2036c2cd00da02ac2c2846111a2023a0cdc1d50e520b340d880ab0b0a082423088d109163d242e08a9d154e06a40cd8c46831f0b340c741b18e52019c0ea82cd0361075639484c103a907666238233020a2c0a0eac7290156161423088d11e92170496f41b180da29d20d7c0ab0ca211842c9867520d9037e03392cc80db00dc06f83370909019e033806d238a03942d9836a824f2d740ea8b0a80db019c123806d009e3f8c4e9406da312019c2d9806d123a1d8a036d18900ce16cc28180ab212e01b40c0883d0ec501b68c485b3224e46f43b14067835e0924093806700d9053e4f084c713b904864f689e113ca1bdc4ee406d836213fc0728be9029e01b409041b189fe0394164847d0af63e241a480730e7a429a0c6c18d0dae42420d7c1270e52019c0d78143138e278443289f6835f019c39488fb0b62110c81890c520ba4a5425d840c80cf049c29b8729035e02ac281858521f623447a485c114ae2a8c0d4806703b2164a0d7c53711f616c422190310cea41740d781e50319) (q (ReplayFast.packedGroup 6 0x53c50086690d5d019e036806680fb3d6400c406780ce011400780f1003201f44e381a500dd01f6007801900fa2774294895681e3011477284c92592003c200859d03ad01f620083a503a2205c2fd803c80cf0cdc00780670b5a1b643c1802d00321ccc18a83df1772115c7f2819702b60782033c733007a0114007862f00324af400784f91d260ddc0e8812e808b003c033825501e200542c6812a802b1b642d682150e1e141c7ba856f0aa212dc25c807d002a01143148ebb08f104ae078800f00ce035401087fd031904860078021002e2d5a078c02100ce003c0508b5680db03c4453406780ce1634010806701e216c44d388fd0e6623ec3d588c10cd21b0403640f1888616c419b870f001e00640bf812a80cf008403380f10e66470441086c10241019e010800f00ce0062090c14314e9041608e8e030782041453a40f18042033e4d3800f105102ae0078ee50031026e00c89f0811f225c25c808e805b003c016878300310256007859b14f2062c5a3408f9b2a15b423e8341012a12b40224067a58e49a411783c280a7003c8e28254807306a44f640218a76003c01c802107fa0952010c0390042229a01cc021027a014c39d800f00720954050846f09fe0b340674039804204f4136873b001e00f47e6808f007204740e98e031c7612f40d081a31199014e13b81a68043003c13b8018801f019c0a2812100ce003c0a280ab004203c40298873006e058404d4145828a014c0078a69004203c438f833080a70084033800f00a602ac07887290a32071a029c02100a603c438f81c680a705cc27a8053001e060a029c00f0d9605cc007805309921a64332815d09d6224a0aec067001e2c9a029c00f0e52014c0ae869880a705cc6dc878f01fe019c0078b2715ae014c3d986691dda2c8a0b9c02102e603c438f875c80a70c640294173801e00844ce408f9f9a09b421b86792382023c8b54145801e1ca47b28036810f0a1c36f839880b30ee4462404f879e15fc0c08ee0805f02ec113400f801e00bc0ba87291f9a00bc3949189009e1044725917913a62ae452b85451545013e88c802f801e0164043802f0356013a017c00f010e016401781450cd604862ce8120828b0164017833700421ca40b9803d17c2391c5d5860d0d6201fc0a283cf055612943484173801e15fc01783370e5214dc24b8145801e021c447412191722d42043c02f0ba601660078059088e026a02cc0590786495401740598786008402c803d010e1ca4017802d051e1ac48784087805e008401e83370e5210cc1b883e1187e0f8c1e68571174e15a48a886d30dba01fc67d91690d1602bc949929b05550166966802f0a6e1ca43bc402f801e04841d48173001e0484017804f048e3b940a2402f805e021c18d802102e620ec090800f028a3d640cd8058810f05cc09080871eb249a2043c121001e021c0d885a516a106c6090800f010e06c42d18058836305cc332857f05922e14011809908c905ce090800f02e60ea20c7c39f025105ce090800f111a05140c781730e56048400786d5034a05d20d5c247034b13e4164847d0af60d04255807301763e2439e915a831f05cc395800f031e08920cdc58503d9063e0a28121001e0b6c0bac59b00b105ce0b98543005d05ce090800f16b90516007809b024347340078121048e1ca48c189d282431ca4090841102e605140ba91d31f8a0f2c72591830836116400789e114c6008401e81d3034223cc3c587c7031e10a4581418f823a178424e8b0482eb05cc0a28a9282e73b9409041458242104401780210e5205148e98e4b0796460c0b989dd15b60e840ba83cb0a6e068c0e9811d020637b20b9c1450e520f2c010817302eb116401e4173855e00bc18c8407024210440a2872923a63f1420d91830796392c29b81d302e6150c0078021023a17847028deb074206c20b9c9c7050227b20a2c1210e52392c544802f0632051400e8a56828b003c56341218b3e1ca409040eb82c6365206dc08d0e1500be0078021005e036c21a88870335036e0078173004225cc0a2878b092a066c0d58175048e0084007802f037606cc27780db007a187c4d183a1033e15140f981a5031d036e010800f037600bc2088537037a058c0b58229031e03ac06d857b068211f40148cad092646720dec021001e00bc39492fb1346474c4c241bb804215742b28563031e00f427c90f108fa483c0dac6b108d606620d9c667136906ae007802106b600ba0cdc02125b9063e01089ae82eb00844ab4173804226620a2c02112e61b1461480b5820a266203dc217082e417423b81450669014e6dc80ff08562412007c00f00a6008401dd189114d003e0108053001e1ca43ed400f80a61ca40079191001e014c1368729238200e636d83b5086e0ce48bc8d851ddd003e029826d086e1ca4007867920aa0f8c7e68cfa801f0084029813d007a05cc00781d302ea008408e807b007200ea03dc0ff1bd206842cf88f4801f014c1368173066e1ca41e688cf031e003c3d3868b0ce201ec385870d0c1e02d20c7c17325a105d60b9884e8077047425e803b13bd05ce0298437082203a67e2800680a703a401088a700a501b601e8b0b13e22cfc081842509ea068c03641278636128a029c021024e269c09380e90e5205cc4108679238219f436086d100a6050e4f8863f167d) (ReplayFast.packedGroup 6 0x1f543ae80370aba235c885866900aa001c6878029014e151a033c0430042005c00a8247008a04cc03687450fca1f5400789310eb90116022833080c316bc24c920c80ab044c8994045802a008412381a5002e00840078043074a1004932859b0fba21340c581d100aa01b403081bf008901862008b45059e2ad202ac043001e00841d2840124ca1f747798f710eb90116007804300420e942008015048e108495f80fd01ca49943ee884d236a1b043f287d50fc2125440b819d002e3cd41f1847902c601142ae837505aa13ec0a6849b09a9011600785bb03ea13bc138404380860112029cd95201a43c2022c0150042091c0d292688087005c208843301d1008601081cf004216740d289f68043010c0558017001e00640bf92c88023492c793802119220a2c1468011107e1d3c28e4043815600b4007859d008a3fb45a08045002e003c00c924d000d00e615884390f6e01fc010c2b108721edc793828d10f202241724017802e20240108015048e069400b881c805b003c00c80d510750086010859f002e28ba010c017004200b44f040218042005c00780191dca2c32010c9e1002f003c0108601002d00de0078466802f005402a82470042005c01b8337001e00e402192dd014205e42a688510b3e17bc37e884b243628f2021c0550072005c21a8015048e076c010842d006e0cdc10b800f04fa3b948e284111e6626c402984ed1a96158c2c5854d10a2215c3ea85bb09de263465492710172478a01cc0550042005c01b800f0072023c1e14039802a015412381db002e010c01c80550042005c01b800f0a9a21643ad8745134d010e00a8055048e076c0108017006e003c3ae80a1258647ac5f483df0b36033c42c875b0e8a2d4c03480430a8d0156010800f0c02015400b8037004201844ab800f0142095419b8179140227742a6921b10a2212c4f64061a3120156010800f0c02008402a80610136022c00780b501e217ac03340f180aa026c4ab40b580aa026c47680b4819f003c2a640b580aa270a04dc00f01aa4b72030c0610b3e26f204ac1b72145022e007825512ad018600780d5134d0156010800f0c02005c30b8021002e003c030805501aa095477289f100cf18e44ee405590760152030c00f01424b2c055895680ab00540078055129e18e44aa4053886a104479990ad177211d2010c015108e01b400a81ab004100e60c484ff029500860108015007200b45024039802e00e400a800f1dca01545024039802a186200bc03914c6005c01c884e802f005c00780d5011600e4534806700c200e40078017011e014c53a408f8cde207a033c039002e003c105406180c200e62cf8039145e005c01c881d001e095403e8067162d01f600780a08073167c007833f007201be00a8a528073003c19f801700a610ac00780d5011600545ae8a0500722ce2033c0e509f6023a01cc401074a21d200bc01714c6003c01c8601002e018600a8a808073005c4b9402d801e01f200bc0171012003c00b833f004300544234017802e00840d2834a8043005c010803d034a00b2010c017001e00e400c833f034a008201cc537002e00540078067176a1d0c3a081d300de167407f80610eb240dc01c8df080df019c3a18017176a1e7c007806f00423fb44a94067802e3b9404a806700410256007806f082e10ac95080c3013636e42ce80ff008a1e348bb8fed0f62025418d898722be15e41eb84010f9a0bfa04ac417254203642bf8181012a2cea04dc09b001e3fb42bf8417254206044d18985026e02bc106847a813700542ce89ac812b04dc23d80a5041901162ce801516cd005e40e8045002e01b600a87e6808b01144cc8067801e0cfa022c01513690086007806f002a16744fc4017801e180200ac01504be003c01081a7000603542098017088219e416282b10cca32441f2883f069a08a49664017808a008400b81a71dca213a022c00f0042000c06a80150d321ccc30e40178042069c2ce859b002d008600a825f002a29a404a800f008a028412a80d5002a008439987a5200a2794599818b0ffa2c8a022c01514d20254022806d05420054007899d0992108456b89e5124e0552022c0150042003c34c8095008a401403382210fba3bcc6dc8a68812b00540108b2680db003c00c8045802a1bac00a804480cf00544ce40459dca060a017c3e1005d005e2cf8a4516be0e1455840158e66003c00b806f00ce0e9400a82cd0c0e208401e8e790ac6189a00ac00f002e01bc39981db002a0cdc010870f008a085c22188fb0b1a467c45388c1206219c43d28152808b019c00a8021002e17242cf8045149a1ff4415809480cf1ccc007801700de076c0108067059a181c47e91c10f7a00f2033c01703b6008403381210b1a1ff4415818c80cf1ccc007801703b600844538104808b003c0e88a0e802f011400780670b1a229c00b8a0080cf01140078019022e467c47e884509ee00549684045808a003c03380d504aa005c16687330f4a01b2033c0150f0e1ccc007801909920474701806712e6040c5314067801e1ccc00c84c9023a380c08080b4808b008400781ad0042033c010800f0992026a00ac0f1001e019c12a8017049213fc0728045080204ac00a81cd14f6062c5a4412b880213143fe809481e3003c03382550e661e94166801704920354022806d938e)))) (q (q (ReplayFast.packedGroup 6 0xbf47a783d5220d0036006924b087225b433985bd006b198c933400d906a02dc0258215082e003401a8038809720d413f804b05ba1c84055c0b70282489a025c835016e492c1588439001a0b9401a804b00fe03cc924810e801b1934331800d0071029603f83f90625028e0018ff916b1028672e81311bb5026e394825081330f7c85b40978cca48f204ac00316e5024606f85c080f3000c03c8505149e02160018faa80f7000c59a806d11862d2a03cc505000615fc561850311f207dc0bd407780f215aa032c0031366014e00a803d0aee01940018b590037005401e857700ca01dc3998015007a01dc2d6845d0036480434780270d520e741e7805300f501de00a803d0aee021490b921504f6497c1ef8091044e02ec03b928a8123006c00a803d010a09ec040808b80062d945b98f6f1631021600d8015007a000c53e800314fe0214001808a811f000c53e408b9ee23bcc3ee815515e502160018a7f0e5221f40368081150a1f747798f7114f902060018af280fb000c6834027804e000c205407b8006295202ac3f30f51009e00189a513160c5c4cb401ba312005401e801b00aa05fc1588477082e15dc03d81471e3a0b9406c807d079e02040138119040d020624880990e6901f600a803d0be2177a03dc015007a105c0ab8171044e15d423d405588ee105c37082970291006e00d810700aa01de1e7806980062b0a02ac015007a015400d8147242a0fac90b925f082e15dc945847e8037005401e8577003601962d391e88037005401e80550dc21b642228477082e15dc08e85d50c0a01a41e782930036019422b401b802a00f400d80a5010101a60018015007a18142f882110052025c550806880ab005401e85a9023a005401e84770baa18142bb82d5082e115c2ba805480d3005c6588019000601a2037c003155501b6001924480d3014c53e406780062c245398add16b5019620b821502fa05c402a8595066901560be817109d1014e0018b35169622f4094404f80062c244878a72802b3c4400a4021879e01148c3901f08bd00561698003166a00541c18020809b1ccc0854045879e1c3201bc679088209fc18782b701450086001801500421c5400c8401136600bc5a5839f0d9a203453e817f15e60c741518729158614dc1e7804f1dae0244272855d052100be0018c6315850086001801500322dcc1688003080247045a58a8b02be1b043948820802b3c4400a8afb00423e940108107005e3c4400a8a690dca2c9a017cf11002a2672016c0030109008600a801d003f000c1c3401d80062cd200ac015020e000c58c8015020e000c00e8015003e0c6c0108b73005a2bcc1578037020622dc36086cd169610ec0db83bb012a0e5c2688077005d00de001801d00422dcc0168af31ede2d92016c0031dca3d645b285a116d50086001801d002a007c18d841f066e1c3c05f8d810b62110c5b288fb0e6619a4391888500f60abc579401f800611245ac401d802a041c00bc003136500567fc800316323fe40018015080226cc53e831b130e36e402d878d16961ec43ab801716e6007c00e8af2803f000c937890716ca0ab463640178e5204d200ad189002a005c772801909fa2b7c8dd87291616484c4d3401980062d6200bc015134e2c2c5a880171eb21ffa00bcb510b422d5200ac003002a007c7fc8b72802b000c5ac894916b9003e08d830c800f15fc01b4003802e001c00a81a700061e8c96640038b3e01140038a0f001e00540d38017000600b40038fed003219941358109147900660078015000600b47f681a7002e035400383e50c1228f200ac59f002a001c51c40158b3e006400a800f04aa035400389c30ac615945268a4b21e213ec23e81b5091e467200cc59f0042006400a855d000e005c4e185630aca00f4525847d21e21adc35884f900fe483c06b81988043146c00cc59f002a15740268021001e00643c1847d059213e404c8ec30ad612aa026c0071f7d00de1dd804c8043003c00c8783000e019200ac59f008a0154010800f002a001c00b8053006e019c43480690d9e283a034c007002e04fc5064067800e005c09f8a0880a700540108055008a003c06a8007002e1724033805310d20e84034806d087e0444871819d0786442c45f86690cb101b60038a0e80d3001c5264067800e28f202ac021001e005412a8007008a167c02a9119147a21a497d80eb149901562cf800f01aa014e00389c28043167c2c78020806f003c06a8007002e26dc05086cf137d008600a8007002e008401b81cb109d00de0078037000e17240228017085e014c1d2847307722852029c0070785008601080070df900de007801501aa001c3c3402180fa00562cf8045006e01540108007001e270c51e8869107600f4511840700d20e841938015048e20543df80528043167c010806d001e0064207919500cd01b6010802d000e003c5208251147901562c7805480cf001c00789690b86283a02ac59f00aa0114003800f00ce1e1c3a287e50faa01a60f885ba80cf001c52040558b3e005c0078019008a001c50a924d0012283a026c1b7030a0132022c59f0041010e33985bc806f001c88c402180de001e01b8007004203d43654007800e00de00a81ab0041001e00a8021048e005c022813300ce00f4007804300da1d143ee884d236a1b041d284010fca) (ReplayFast.packedGroup 6 0x532041c32707461b344818fc909461ca4334831b063a05340348081087e1a2c4b682b102b6022401fc14b0b4a0522005c13700f600641d18033011e024c01f81310016052404280950106007419388491f91020e09b81490746168c09986bb109243d4041885310b210fc3e3875b0132338a041c13703460e8c7e490f5064a214c42c84950f8e1d6c67182750132044418683e300d20f141548367010641da04cc275029a01a43d4809e810b04dc098844301f623047b286750d82053404287070132007204fcc81010102662d2814b09fe1df434d408587461f1c3f087a901021e940bc400b80d2002c02fc503015a22740a886910d26044408687950f75002e02f8bbd042e140c05681510d221a4c00584f10222416c0d6844302f500fe019808f007e1b3c0a680d3003a04dc03d80190b1a025404283730101021601f80e300d100fe0a48033011e024c09b86cf013200fc28781c3013e1b3c0a69031012a19bc04280dd0dba18a40008e3506f6395a06ec5030edd02161f68084813f16bc3b08f490ab502662d7810d199d00fe019808f00f6024c04f85490ca24314367814d012a19bc00c8137074616bc034823f01ba1ea4040803f032e1a0c04c40dd8032052409b841d0fba213438e85a30d8204cc2b7818102b21c2a04fc033011e1b3c0a6807b0032024c06e80950cde01a40a68123026e027c06f88630f7639347a48e9f1b9a2de474340df84ba09640cc801c81bb1b3c07d88c10ce2086c034809f04c21eea049c07b0066023c06f8729026e00641d1809302621b3491283d50309024e394813700320e8c04986c101ba03fa071c0e3113903fe2d7813700320e8c0a484050b46442c09986690cde141c2b7814d0aa20444144814520a6137c00e40dd81a61b3c00e814d08020f9a049c729083a46d442c875b1002052406986ff003901ee3a0805a80bb1ba40a5403981fe185c5114033807200cc02dcfcd00d100ce01c81db0282028c09b83a3033e016c02e8069098205340de83c519021fd417a8797006638aa02ec13701460e8c20e8f4f1de61f7403d844f080a017203dc0a3026e025403d8f4f0f161d540cf83a30456024c0408317029a1d8c1e2814302aa04c406e8ae702660c9460a4155878a34ac45686b910e1050e09b83a303b605242d18e2b0266074c35d88a48127028c09b807b033e0e8c11581db08261d8c12b83c50fea024c8238e2a80f73d3c77987dd07461074229880100bb100c0a480810fe201a202dc141014600742008137033e0e8c01c805d0e2a016c03d8143102d016e1d1816302ce05ac0a4813310560cf4098808100b64a3c18b86c11042053203dc85b1e06217441c801d08020c9c0cf83a3083a01ec3bd87890f8a1f7c0f7822d11360df4311881105ad01ee00e8401064e067c1d187bf11560d0c127860302aa04c4900807b029a08d43ee4155874605fc94786c70d4d01ee9008315105605341f581330f52168c040865502910176051801d080204dc19383a3083a02547a7807b0f123bcc09887bf0e8e1f7416b805d02c6059c0b5814902663be419e86a5057e02020a0c039026e109c00c8017003e0e8c00e8f4f1de61f7454280810dd2052c2d28149082e01740b1845680bb18fc36092fb0f82157493d403984561ca43a0803900ba04f40aa815f005a171c0a0405d8e52006400f801d0802062a01cc7410e52028c09b819f0e66025417e80391fda402c20284010806017413a81310cd2052400e808105e634ac0a685e510ed06f64698080818f1004063402983260e4c01440c7818e0b2a0ddc54d10b21d6c1e9801f00d906d604a8081029a005c00c806d020619bc3cd41b38872465a021c069003200bc082802d003a0e9421c827f0772397418e8081249625b4931804283630024034419d8cd219e48858094831b1ca42d7801f003a09d421f818c811310fc20b83d90bee02220c6c749117d051621f90e3062206740c640df8e66025206bc02d0039033606f8145019a035a06fc0cb018e037a0d6c64306f219fa0d5c3a3074a05020d4c1a9017210b405b41a98846107c05a41a7853a0c6c08741a182520c6c05f41698d4a23fa08cc1690231066e06480cb144506662cb8080819f058406741978b5e0fbc11d418d84ea22fa0acc1db07a205640bc41899c6a077470e418588461d4a0c1c3ab065210ec10b841306ca3cc413286b300d6144c44c4181878a1c2a0bfc561074a05ac55d417d8636101406382cb003905ee67583fb054d05e62d2814a8007000c6a74175800629220b9c00310dd05c60018a7e82c3000c658415f800629ba0aec0031e89056e0018f3882af000c49e4155800626820a9c003132d053e0018a60829b000c58c414b80062d920a4c003149d051600189a88287000c396414180062c8209ec003167904de0018b4a826b000c4fd413380062daa098c00316dd04be0018a668257000c539412980062d3a090c00313c504660018b2e821f000c592410b80062cda084c00313d5041e00189c0820b000c50140ff8006296a07ac00315c503ce0018a9881e3000c54840eb80062a1a074c003147d03960018a5081bf000c52140d9800628da06bc00312cd03560018ac4819f000c4c140bf80062c3a05dc003145902e60018b08816f000c5ad40b580062c6a025c00315e900e621083a3033e)) (q (ReplayFast.packedGroup 6 0x79a01cc6710189004627c850300021404006800f802e047400d8df48003140c280801709f2034402d80dd001e1ca4000868b0022492c32e8663077201ac38584a90fea0aac015879505b20b7c3db843b023a0492008c05b001e1ca400080dd0a06140427c801101ea012411580470b4a00e2024c68b2322009c00f843904fe482477b929301390046000800f0e52037402d84f90a06140400b80112322025c013801f0196127c90483bd00d9004600b8011008f002401340118632011c05b85a5017d00062818501002e000403d805c8003003c39480dd00b613e4281850100024a240674001802e034400080570021000600f82b10e5210e47a88f27002e03640b9918f01be01bc64892931f3a01c40c880a107160e24776800100921c5c025400f8a0201a4281850109f2016c06e804f013e01d400b801f249603dc007806c80eb005c0d08eed0b4a01d204fd1a100d101d605d878101c9013e06e8231009d011e1d8827f008d018617482b5077201ac04f404f8a06140427c80dd00b6005c0688061009e004402e80b1093d004621c841705620042027c01701b205cc08e801b1c0601d418d8eed009d0186281850101ba005c06f800901c2006202dc0610d0a140402d40b78c2e08ac05d831900710186342866909f2140c280801709de037403080b90cf2038c05b80f301d204aa079c00901bd03a6080917f22e1038e00b831d0ec6003404040b98a06140400b80b901c30c6c0a640b98a06140400b84f901ba13bc3428027019e068433480b911de04ac21d80e10ce216c40628cdf0069038628080b90a06007c3428669002e179c0d480b724de1d5c42a871d0d820ee43858705095215ec1d386be816b0ee43c840618cd2005c06c817300c219e47c3803d002e007c0d380b5017223bc175812a816b0c6c0e882eb029d0186334801701b205cc07081a900c20c6c00f829d103e02d2070c01701b205cc00f80e100de00640048043074a04ba070c01d003210040ce404b81aa0034025406180c245cc05b404b816e0c7402540df955a0c74544806901be03840fd85a31429038603485ab0dc62ae206fc55715590376280800a81b34624063c00b00320c6c063407f80fe127a069c015007903360168052815321343d683db0fa1018e81880fb118243140548062818f00bc0a64029887600a2058c2b111c50196223806480a3486402840538246014a054c54b0271029e2178472814b1cdc237409f887607a204dcff90135027694d82a6808306ac020409b8b5a02663d5800a812f04a418e80f4809306246e640478872116a020c109073e0482009c13f0222164c02080470d9e04444bb8049197a004c04b8049022225dc36780411f460c84218409781f20c8404b4049a2c623740344041a2c6026446e8241022205cc0378977038a0124020814924d60072020c43f022225dc04c81c50bea0e245c182b1056e010204cd1630015025e088843f012e0f144448fdf014a1acc0704097a2c601a2037c06f074a03ca049c091020e04840b68134812305d408c80d8811319242aa4043888e048c0448043028102261158447024600b408e81010112069c6fa408988420224080822b088e048c08e83a51bee05841dc800a81133dcc46d4073816201cc25540838e66234203ac72902a6053c016829d0e6602d42178c291de61f7437f8741017101b61b782ef04fe378c6eb861b04f23c0c4118f411f2237545d58ddc809b0134087840501b10136200840901d1008605a80c70095006e0808103029d003e091800e8017020c005810500d20f24044802d003a0f3c09b81230032006c0368401029200840a6831b031e1f7442687c30b4a168c0a581330afe02740dc813122ca025436682f921e9008601681230032006c0a4806d026e022400e804d012a01d42d285a3029604cc2bf809d0262026c0104075812a10fc1e7813705720ac44b680910e5201d42c282ec812310040c28251033a1b0409881c906a10226016801d079e04dc091808f1fc6006400d806d08020524042814d009a025472e880d063a04c4040857700ea1ca42d2818505ee168c0ce814b0d820a0c099865f0fa501d62bb83cf008a1c2c80f81470b4601d435b8132810b0c6c72e4083802e002c0828069010646f42fe83cf015211842c288f90422047c48a4083802e002c08280690a06024203ec8e7060d018608180b880bb01f4037403381ee3764007c19b019a03d2005c07b006604dc00c808f0016005c00f801d010604c42d7858d00ba10fc63480190746007c00e8401012a10fc0078729030a06743608061010206347934061802e007c00e84010e52346c3f187710746067418e82c100d205242b98085028a235c0c68113023601840538481096a449c153400f80320e8c00b801f003a100404a8327083a003c040831d1be601a43ee87e3109a1dc42b99231010a1a4433488a30e3a04cc360816b02d21c0a042c4ef09f204ec065814a801f10fc2d7821700d225b4042800f0cd23d44089868b03c61974388850d22c1003e0348095001e005a042c0970d3d003e158843f0ae61ba40a5923f0b4a1d5c0a4885507b21c74360824511ae0804007405d812a006400b801f003a100409b83a3083a05340da831b020619bc22781bb0fba1ca479d923f00b9020e04180950e6623047b286c1024e) (q (ReplayFast.packedGroup 6 0x4404780170146002c0348285010219ec440814c800b002c00380950022023c00b8005029a0cfc394800100d20ee432881af10f500160038017000a004c08240058012052404a801d01460e9401c8011011e01a40038017077209fc007872900020094002869280130254008808f01460874202800b001a007400a8105074a059c00c8e15032a1ab400787290002002403e80690d2609fc0024009800e005c0518011011e0254202800b001a007400a8105074a00640078729043a397400487a5007d003e19f800e803301040054015800e005c10e8078801f029c0a6400d814602540058011011e0034040867b029a00041948011011e02541d7806906761ce439485a50d2602340a5400d8016001c00b8011011e0254006833f029a0ac430481b304a5003600380170002104c1948011011e025439483af006209940a68add0d82168c09986ad0d2202248c08178800f01ec0348011003200b4007804d000e1ccc3948171001a031c22a87dd1de63dc4047400f803200b40918065020a010c008808e800f0044091800f003e0414015800b0d5a0ee448f80150e1a1c2c35b86c10dbe001c1fc807e800f048c08e801b00ce37dc0218006802b048c2bd802a801f002c091802b0afe011435d8053001e0f3c3859151018e01ac06d865d0051003e0008692800f076c00783a5000e04ba009c7d900d100460058007a33e163c01180190362001c004c081062e0532003c1b10352001c00481730032008c0098521012a055c040814d0262052c201801108aa169400a87dd02921b24361884d017a00cc625871b002e0ee400e866d01960e9402a864f016620945f28e74802302540098023010206c40a682af0032100c004814b0352001c21d8729007e02f40198c4b002e0ee40088a8501961f7402a864d237202a2004c1b100460204004801703520064003801f00222a143ee87ad0fbe009c009802f004206940a4402fa16a0532004c02300261ab427f80090e521d8c34886930772248c33087f30d76461a004c019004600bc00c80230102002431c8094805f03ac078863901a9008e0098023002e02f401f83010d5a13fc33280e702ee03b484582bb0772064c0434023800e00bc0008123006a199400983010a4210ec076857b059211f40118ca900e618b47fd81871a9500d63328033082e03bc01a8060805f00640098301000e000401983b9005e00dc0088eca806f13cc0a5402f86360022008c01102e5001e0178007002615fc08a852101a6052400b8037018603243ce814a806f06a400380130afe045400f852101a601340a480190b4a052c33280370fbe1dcc10f8163004500de009857f022a005c06c856708a9001e00380130a4215fc08a80d30292005c06c801f012a020400c814d055e05f43d74007800e004a010c021021500562118ee92369004e00a80170266004c5de8036802b048c2c7802a8027005c040803b0026053400180950066185c028921b003203f44198729002900ae00f801d003200f4015810480830ee4034402b874a00ac005801700660ee404280098012053201ec133003e005c02980368057007c015803b826600de2d181488057006400b8053011e005c0218104802b1fec000889d015a0544660802a8007026c01d8037002a01040058447177a000a00ac015006e09dc00c4037801600dc00a815d22ba006200ac0170016026c01d8447000600f400a800d801a041201bc09b007600dc020c00b0032057412183b3014900de04d8131026600ec0478081001600dc8e08eed0a2e053201bc42100160c5c0a68069006e04140bf88eb100e007201dc041114e00ec0208017003e014c001800a80831ccc01980fb0cea004c2d881170f56144402f403b807614bc39d85b1042e1c3c031403988020062019cff900d100ae3488077095d000e00185850105000e8e08003073a04b40018715020a0e74399891f012606547118e1b02ca00461d2801c8007467c00c8ead003a05247568173000601340b3814d011e00ac098801102fe2aec3c481330b4a15743b9814b0132000432b402b9f0e1ca443a4011829a04149598130801b010c04740018002140403440018a06140427c8011001a0004014c033002d00462808fe3003213e42808503002e00347f180cd02e6010c0058081011e00248cf808a801b003415e80011ce2399c34286871cd639a430a85f30c8218ec412882f0ca5003e020813d0742043a006c50100161ca400084f90a02140c0088417001a003c0238029006a096c02782c301560a9a014c5030a02000427c8011001a003c0238413082e0f8439480390bce05241dc892b0092173c035856b0c8e012c35f86f10052497c7458057015e06dc0154057802e05cc0c891d501ad012e760870d02e615ec04892b080530ee41ef8029047100ae0b784b080530f842e783e3071a0e444598259018200a2008c7290022011c27c800d0056013c1dc804a809f175c2ec825b0aa619fa025c011008e1a0c01584f9001a1ca4281803904d610ec39483e50bce060c024806b1e620e3c11c40498e0a1c2c2bd86be808f10ec39484f90a060f94345865d0cc60ee402c806b0e1612a42bd82ab0d3a231a015c4f90022003421d87290a060f9492f8e8b008e1a2c32e8663077201ac3c8870b0ea212a43db802a808f3a2c92f8683016a) (ReplayFast.packedGroup 1 0x1400080070b8a000a003c5810005001639f800380d2001c223800500160ee448f8002800f3f8c0514005800a00240a48007012a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33813 : (runProg 6 (evenMask 217) (s33813,get4 s33813 0) p33813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4292 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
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
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 43] [12] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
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
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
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
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  intro h16 h20 h39 h46 h62 h80 h88 h100 h103 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := Z1466
  have u93 := Z1467
  have u36 := (R u100 Z1818 100)
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u46 (R u45 Z2297 45) 46)
  have u41 := (R u46 (R u45 Z2298 45) 46)
  have u37 := (R u46 (R u45 Z2299 45) 46)
  have u61 := (R u46 (R u45 Z2300 45) 46)
  have u13 := (R u46 (R u45 Z2301 45) 46)
  have u110 := (R u46 Z2329 46)
  have u49 := Z2488
  have u113 := Z2489
  have u116 := (R u124 (R u120 (R u100 Z2671 100) 120) 124)
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s33813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3684,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z601,(R (R Z5045 u62 62) u126 126),Z601,Z601⟩,⟨(R u29 Z1501 29),(R (R Z6112 u16 16) u80 80),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u49 Z2530 49),(R (R Z7080 u16 16) u80 80),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z139,Z4016,Z139,Z139⟩,⟨Z968,(R (R Z5312 u62 62) u126 126),Z968,Z968⟩,⟨(R u100 Z1751 100),Z6278,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u120 Z2868 120),(R (R Z7451 u16 16) u80 80),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z4364 u62 62) u126 126),(R u39 Z309 39),(R u39 Z309 39)⟩,⟨Z1170,Z5527,Z1170,Z1170⟩,⟨(R u120 (R u100 Z2073 100) 120),(R Z6452 u88 88),(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,(R u124 Z3097 124)⟩,⟨⟨Z498,(R Z4793 u20 20),Z498,Z498⟩,⟨Z1383,Z5968,Z1383,Z1383⟩,⟨(R u124 (R u100 Z2285 100) 124),(R Z6606 u116 116),(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3767,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z714,Z5096,Z714,Z714⟩,⟨(R u29 Z1556 29),Z6150,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2589 49),(R (R Z7200 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R u100 Z180 100),(R (R Z4114 u62 62) u126 126),(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1029,(R Z5358 u20 20),Z1029,Z1029⟩,⟨(R u100 Z1853 100),(R (R Z6318 u16 16) u80 80),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u113 Z2934 113),(R (R (R Z7477 u16 16) u80 80) u116 116),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z352 u103 103),Z4536,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R (R Z1226 u20 20) u56 56),Z5593,(R (R Z1226 u20 20) u56 56),(R (R Z1226 u20 20) u56 56)⟩,⟨Z2166,(R Z6486 u88 88),Z2166,Z2166⟩,Z3259⟩,⟨⟨Z519,Z4844,Z519,Z519⟩,⟨Z1416,(R Z6008 u116 116),Z1416,Z1416⟩,⟨(R u46 (R u45 Z2334 45) 46),(R Z6656 u116 116),(R u46 (R u45 Z2334 45) 46),(R u46 (R u45 Z2334 45) 46)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3850,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z776,(R (R Z5146 u62 62) u126 126),Z776,Z776⟩,⟨(R u93 Z1594 93),Z6192,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2682 49),Z7362,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z244,Z4196,Z244,Z244⟩,⟨Z1101,(R Z5407 u20 20),Z1101,Z1101⟩,⟨Z1937,Z6358,Z1937,Z1937⟩,⟨Z2999,Z7527,Z2999,Z2999⟩⟩,⟨⟨Z380,(R (R Z4703 u62 62) u126 126),Z380,Z380⟩,⟨Z1327,(R (R Z5678 u62 62) u126 126),Z1327,Z1327⟩,⟨(R (R Z2211 u41 41) u47 47),Z6534,(R (R Z2211 u41 41) u47 47),(R (R Z2211 u41 41) u47 47)⟩,(R u124 (R u120 Z3308 120) 124)⟩,⟨⟨Z550,Z4916,Z550,Z550⟩,⟨(R u124 Z1452 124),(R (R Z6042 u16 16) u80 80),(R u124 Z1452 124),(R u124 Z1452 124)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z6716 u16 16) u80 80),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3974,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z925,Z5230,Z925,Z925⟩,⟨(R (R Z1656 u80 80) u88 88),(R (R Z6236 u16 16) u80 80),(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u120 Z2772 120),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z286,(R Z4278 u20 20),Z286,Z286⟩,⟨Z1140,Z5474,Z1140,Z1140⟩,⟨(R u39 Z1987 39),Z6416,(R u39 Z1987 39),(R u39 Z1987 39)⟩,(R u124 Z3035 124)⟩,⟨⟨Z455,Z4755,Z455,Z455⟩,⟨Z1353,Z5801,Z1353,Z1353⟩,⟨Z2246,Z6570,Z2246,Z2246⟩,Z3353⟩,⟨⟨Z573,(R (R Z4977 u62 62) u126 126),Z573,Z573⟩,⟨(R u93 Z1485 93),(R Z6078 u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u113 Z2511 113),(R (R Z6939 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3722,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z612 u80 80),Z5061,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1506 29),(R Z6122 u88 88),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2554 113),Z7121,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4043 u62 62) u126 126),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z972,(R (R (R Z5325 u20 20) u62 62) u126 126),Z972,Z972⟩,⟨Z1763,Z6288,Z1763,Z1763⟩,⟨(R u120 (R Z2887 u116 116) 120),(R (R Z7459 u16 16) u80 80),(R u120 (R Z2887 u116 116) 120),(R u120 (R Z2887 u116 116) 120)⟩⟩,⟨⟨Z328,(R (R Z4414 u62 62) u126 126),Z328,Z328⟩,⟨Z1190,Z5537,Z1190,Z1190⟩,⟨(R u109 Z2115 109),(R Z6460 u88 88),(R u109 Z2115 109),(R u109 Z2115 109)⟩,(R u124 (R Z3102 u116 116) 124)⟩,⟨⟨Z502,Z4804,Z502,Z502⟩,⟨Z1394,Z5978,Z1394,Z1394⟩,⟨(R u109 Z2319 109),Z6620,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3797,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z722 u110 110),Z5106,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R u29 Z1566 29),Z6158,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2613 113),(R (R (R Z7295 u16 16) u80 80) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z184,(R Z4128 u20 20),Z184,Z184⟩,⟨(R (R Z1040 u88 88) u116 116),(R Z5367 u20 20),(R (R Z1040 u88 88) u116 116),(R (R Z1040 u88 88) u116 116)⟩,⟨(R u100 Z1862 100),(R (R (R Z6326 u16 16) u80 80) u116 116),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2968 u60 60) u62 62),(R (R Z7486 u16 16) u80 80),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z357,Z4602,Z357,Z357⟩,⟨(R u93 Z1281 93),Z5619,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,Z6496,Z2178,Z2178⟩,Z3264⟩,⟨⟨Z531,Z4871,Z531,Z531⟩,⟨Z1440,Z6016,Z1440,Z1440⟩,⟨(R u109 Z2411 109),(R Z6666 u116 116),(R u109 Z2411 109),(R u109 Z2411 109)⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5173,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1615,Z6200,Z1615,Z1615⟩,⟨(R u113 Z2720 113),(R (R Z7404 u16 16) u80 80),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z262,Z4206,Z262,Z262⟩,⟨Z1111,Z5422,Z1111,Z1111⟩,⟨Z1954,Z6374,Z1954,Z1954⟩,⟨Z3016,Z7562,Z3016,Z3016⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z4732 u62 62) u126 126),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,(R (R Z5696 u62 62) u126 126),Z1335,Z1335⟩,⟨Z2225,Z6544,Z2225,Z2225⟩,Z3318⟩,⟨⟨Z556,(R Z4938 u20 20),Z556,Z556⟩,⟨Z1456,(R Z6054 u88 88),Z1456,Z1456⟩,⟨(R u49 Z2491 49),(R (R Z6782 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3982,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z929,(R (R Z5245 u62 62) u126 126),Z929,Z929⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6246 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2787,(R (R (R Z7429 u16 16) u80 80) u88 88),Z2787,Z2787⟩⟩,⟨⟨Z290,(R Z4292 u20 20),Z290,Z290⟩,⟨(R Z1145 u88 88),Z5488,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R (R u39 (R Z2001 u37 37) 39) u47 47),Z6424,(R (R u39 (R Z2001 u37 37) 39) u47 47),(R (R u39 (R Z2001 u37 37) 39) u47 47)⟩,Z3043⟩,⟨⟨Z472,(R (R Z4766 u62 62) u126 126),Z472,Z472⟩,⟨Z1357,(R (R Z5841 u62 62) u126 126),Z1357,Z1357⟩,⟨(R (R Z2266 u36 36) u60 60),(R Z6578 u116 116),(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,Z3373⟩,⟨⟨Z580,Z4995,Z580,Z580⟩,⟨(R u93 Z1489 93),Z6086,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u113 Z2516 113),(R (R Z7053 u16 16) u80 80),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z616 u80 80),(R Z5073 u20 20),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u93 Z1529 93),Z6134,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2558 113),(R (R Z7188 u16 16) u80 80),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z172,(R Z4060 u20 20),Z172,Z172⟩,⟨Z983,(R Z5335 u20 20),Z983,Z983⟩,⟨(R u100 Z1800 100),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u120 (R (R Z2891 u88 88) u116 116) 120),(R (R Z7466 u16 16) u80 80),(R u120 (R (R Z2891 u88 88) u116 116) 120),(R u120 (R (R Z2891 u88 88) u116 116) 120)⟩⟩,⟨⟨Z334,(R (R Z4462 u62 62) u126 126),Z334,Z334⟩,⟨(R Z1197 u88 88),(R (R Z5557 u62 62) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2128 109),(R Z6468 u88 88),(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z506,Z4815,Z506,Z506⟩,⟨Z1406,Z5986,Z1406,Z1406⟩,⟨(R u109 Z2323 109),(R Z6632 u116 116),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z747 u13 13) u16 16) u47 47),Z5118,(R (R (R Z747 u13 13) u16 16) u47 47),(R (R (R Z747 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1580 93),Z6170,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2617 113),(R (R Z7300 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z188,Z4138,Z188,Z188⟩,⟨(R u93 Z1070 93),(R (R (R Z5388 u20 20) u62 62) u126 126),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z6334 u16 16) u80 80),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u124 Z2975 124),(R Z7501 u88 88),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z365,(R (R Z4616 u62 62) u126 126),Z365,Z365⟩,⟨(R u93 Z1293 93),(R (R Z5636 u62 62) u126 126),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R Z2185 u110 110),Z6504,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3288 u56 56) u62 62)⟩,⟨⟨Z541,(R (R Z4892 u62 62) u126 126),Z541,Z541⟩,⟨Z1444,Z6024,Z1444,Z1444⟩,⟨(R u109 Z2424 109),Z6676,(R u109 Z2424 109),(R u109 Z2424 109)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3882,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z905 u20 20),Z5186,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1628,Z6208,Z1628,Z1628⟩,⟨(R (R Z2755 u56 56) u62 62),(R (R Z7410 u16 16) u80 80),(R (R Z2755 u56 56) u62 62),(R (R Z2755 u56 56) u62 62)⟩⟩,⟨⟨Z270,Z4232,Z270,Z270⟩,⟨Z1118,Z5431,Z1118,Z1118⟩,⟨Z1969,Z6390,Z1969,Z1969⟩,⟨(R u124 Z3026 124),(R Z7638 u88 88),(R u124 Z3026 124),(R u124 Z3026 124)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4737,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1343,(R (R Z5723 u62 62) u126 126),Z1343,Z1343⟩,⟨Z2236,Z6552,Z2236,Z2236⟩,Z3326⟩,⟨⟨Z560,(R Z4947 u20 20),Z560,Z560⟩,⟨Z1460,Z6062,Z1460,Z1460⟩,⟨(R u49 Z2497 49),(R (R Z6886 u16 16) u80 80),(R u49 Z2497 49),(R u49 Z2497 49)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3990,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z933,(R (R Z5256 u62 62) u126 126),Z933,Z933⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6258,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u120 Z2815 120),(R (R (R Z7433 u16 16) u80 80) u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z294,Z4314,Z294,Z294⟩,⟨Z1154,(R (R Z5497 u62 62) u126 126),Z1154,Z1154⟩,⟨(R u39 Z2032 39),Z6432,(R u39 Z2032 39),(R u39 Z2032 39)⟩,(R u124 Z3081 124)⟩,⟨⟨Z486,Z4777,Z486,Z486⟩,⟨Z1362,(R (R Z5862 u62 62) u126 126),Z1362,Z1362⟩,⟨Z2272,Z6586,Z2272,Z2272⟩,Z3395⟩,⟨⟨(R Z588 u16 16),(R (R Z5010 u62 62) u126 126),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1493 93),Z6094,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨Z2522,Z7067,Z2522,Z2522⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3762,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u109 (R u93 Z663 93) 109),Z5089,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),Z6142,(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u49 Z2578 49),(R (R Z7195 u16 16) u80 80),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u100 Z176 100),Z4076,(R u100 Z176 100),(R u100 Z176 100)⟩,⟨Z988,(R Z5347 u20 20),Z988,Z988⟩,⟨(R u100 Z1846 100),(R (R Z6310 u16 16) u80 80),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u113 Z2921 113),(R (R Z7471 u16 16) u80 80),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z348 u103 103),Z4487,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1204,(R (R Z5579 u62 62) u126 126),Z1204,Z1204⟩,⟨Z2151,(R Z6476 u88 88),Z2151,Z2151⟩,(R (R Z3234 u47 47) u61 61)⟩,⟨⟨Z510,(R (R Z4824 u62 62) u126 126),Z510,Z510⟩,⟨Z1410,Z5994,Z1410,Z1410⟩,⟨(R (R u109 Z2328 109) u110 110),Z6644,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3843,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z771 u80 80),(R (R Z5125 u62 62) u126 126),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u93 Z1590 93),Z6182,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R Z7305 u16 16) u80 80),(R (R (R Z2651 u20 20) u36 36) u56 56),(R (R (R Z2651 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4183 u62 62) u126 126),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1083 93),(R (R (R Z5401 u20 20) u62 62) u126 126),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨(R u109 Z1906 109),(R (R Z6344 u16 16) u80 80),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u124 Z2987 124),(R Z7509 u88 88),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z374 u16 16),(R (R Z4687 u62 62) u126 126),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1315,(R (R Z5652 u62 62) u126 126),Z1315,Z1315⟩,⟨Z2197,Z6518,Z2197,Z2197⟩,(R u120 Z3298 120)⟩,⟨⟨Z545,Z4908,Z545,Z545⟩,⟨(R u124 Z1448 124),Z6034,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨Z2452,Z6694,Z2452,Z2452⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3886,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z921,Z5213,Z921,Z921⟩,⟨(R Z1632 u16 16),Z6218,(R Z1632 u16 16),(R Z1632 u16 16)⟩,⟨(R (R Z2760 u56 56) u62 62),(R (R Z7421 u16 16) u80 80),(R (R Z2760 u56 56) u62 62),(R (R Z2760 u56 56) u62 62)⟩⟩,⟨⟨Z281,(R Z4254 u20 20),Z281,Z281⟩,⟨Z1128,Z5447,Z1128,Z1128⟩,⟨(R Z1975 u110 110),Z6408,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u124 Z3031 124),Z7753,(R u124 Z3031 124),(R u124 Z3031 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4751,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1348,(R (R Z5745 u62 62) u126 126),Z1348,Z1348⟩,⟨Z2240,Z6560,Z2240,Z2240⟩,Z3337⟩,⟨⟨Z564,Z4955,Z564,Z564⟩,⟨(R u29 Z1473 29),Z6070,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3996,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z958 u20 20),(R (R Z5296 u62 62) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨(R Z1735 u36 36),Z6268,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 Z2822 120),(R (R Z7443 u16 16) u80 80),(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨Z298,Z4328,Z298,Z298⟩,⟨Z1161,Z5516,Z1161,Z1161⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6440,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,(R u124 Z3088 124)⟩,⟨⟨Z492,(R Z4785 u20 20),Z492,Z492⟩,⟨Z1377,Z5958,Z1377,Z1377⟩,⟨(R u124 Z2280 124),Z6594,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3422⟩,⟨⟨Z594,Z5028,Z594,Z594⟩,⟨(R u93 Z1497 93),Z6104,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u49 Z2526 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3688,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z605,(R (R Z5049 u62 62) u126 126),Z605,Z605⟩,⟨(R u29 Z1502 29),Z6114,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u49 Z2531 49),(R (R Z7081 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z141,Z4023,Z141,Z141⟩,⟨Z969,(R Z5313 u20 20),Z969,Z969⟩,⟨(R u100 Z1753 100),Z6280,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u120 Z2869 120),(R (R Z7452 u16 16) u80 80),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u39 Z310 39),Z4374,(R u39 Z310 39),(R u39 Z310 39)⟩,⟨Z1172,(R (R Z5530 u62 62) u126 126),Z1172,Z1172⟩,⟨(R u120 (R u100 Z2075 100) 120),(R Z6454 u88 88),(R u120 (R u100 Z2075 100) 120),(R u120 (R u100 Z2075 100) 120)⟩,(R u124 (R Z3099 u116 116) 124)⟩,⟨⟨Z499,(R Z4794 u20 20),Z499,Z499⟩,⟨Z1384,(R (R Z5970 u16 16) u80 80),Z1384,Z1384⟩,⟨(R u124 Z2287 124),(R Z6608 u116 116),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3793,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z719 u80 80) u110 110),(R (R Z5100 u62 62) u126 126),(R (R Z719 u80 80) u110 110),(R (R Z719 u80 80) u110 110)⟩,⟨(R u29 Z1557 29),Z6152,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2590 49),(R (R Z7201 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z181,(R (R Z4115 u62 62) u126 126),Z181,Z181⟩,⟨(R Z1036 u88 88),(R (R (R Z5361 u20 20) u62 62) u126 126),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u100 Z1855 100),(R (R Z6320 u16 16) u80 80),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2942,(R (R (R Z7478 u16 16) u80 80) u116 116),Z2942,Z2942⟩⟩,⟨⟨Z353,(R (R Z4546 u62 62) u126 126),Z353,Z353⟩,⟨(R (R Z1227 u20 20) u56 56),(R (R Z5596 u62 62) u126 126),(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z2170,(R Z6488 u88 88),Z2170,Z2170⟩,Z3260⟩,⟨⟨Z522,(R (R Z4847 u62 62) u126 126),Z522,Z522⟩,⟨Z1419,Z6010,Z1419,Z1419⟩,⟨(R u46 (R u45 Z2336 45) 46),(R Z6658 u116 116),(R u46 (R u45 Z2336 45) 46),(R u46 (R u45 Z2336 45) 46)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z5160,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1595 93),Z6194,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2708 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z247,Z4198,Z247,Z247⟩,⟨Z1106,(R (R (R Z5410 u20 20) u62 62) u126 126),Z1106,Z1106⟩,⟨Z1940,Z6362,Z1940,Z1940⟩,⟨Z3011,(R Z7533 u116 116),Z3011,Z3011⟩⟩,⟨⟨Z383,(R (R Z4704 u62 62) u126 126),Z383,Z383⟩,⟨Z1328,Z5679,Z1328,Z1328⟩,⟨(R (R Z2212 u41 41) u47 47),Z6536,(R (R Z2212 u41 41) u47 47),(R (R Z2212 u41 41) u47 47)⟩,(R u124 Z3309 124)⟩,⟨⟨Z551,(R (R Z4919 u62 62) u126 126),Z551,Z551⟩,⟨Z1453,Z6046,Z1453,Z1453⟩,⟨(R (R Z2485 u80 80) u110 110),(R (R Z6733 u16 16) u80 80),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3976,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z926,(R (R Z5233 u62 62) u126 126),Z926,Z926⟩,⟨(R (R Z1657 u80 80) u88 88),Z6238,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u120 Z2773 120),(R (R (R Z7426 u16 16) u80 80) u88 88),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z287,(R Z4280 u20 20),Z287,Z287⟩,⟨(R Z1142 u88 88),Z5476,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u39 Z1996 39),Z6418,(R u39 Z1996 39),(R u39 Z1996 39)⟩,Z3037⟩,⟨⟨Z459,Z4756,Z459,Z459⟩,⟨Z1354,(R (R Z5805 u62 62) u126 126),Z1354,Z1354⟩,⟨Z2249,Z6572,Z2249,Z2249⟩,Z3357⟩,⟨⟨Z574,Z4986,Z574,Z574⟩,⟨(R u93 Z1486 93),(R Z6080 u116 116),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u113 Z2512 113),(R (R (R Z6940 u16 16) u80 80) u116 116),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3724,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z613 u80 80),Z5064,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1508 29),Z6128,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2555 113),Z7145,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4044 u62 62) u126 126),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z979,(R Z5328 u20 20),Z979,Z979⟩,⟨Z1765,(R (R Z6294 u16 16) u80 80),Z1765,Z1765⟩,⟨(R u120 (R (R Z2888 u88 88) u116 116) 120),(R (R Z7460 u16 16) u80 80),(R u120 (R (R Z2888 u88 88) u116 116) 120),(R u120 (R (R Z2888 u88 88) u116 116) 120)⟩⟩,⟨⟨Z329,(R (R Z4415 u62 62) u126 126),Z329,Z329⟩,⟨Z1193,(R (R Z5540 u62 62) u126 126),Z1193,Z1193⟩,⟨(R u109 Z2116 109),(R Z6462 u88 88),(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R u124 (R Z3103 u116 116) 124)⟩,⟨⟨Z503,Z4808,Z503,Z503⟩,⟨Z1395,Z5980,Z1395,Z1395⟩,⟨(R u109 Z2320 109),Z6624,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3799,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z724,Z5109,Z724,Z724⟩,⟨(R u29 Z1567 29),Z6162,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2614 113),(R (R Z7296 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u100 Z185 100),Z4130,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R (R Z1041 u88 88) u116 116),(R Z5368 u20 20),(R (R Z1041 u88 88) u116 116),(R (R Z1041 u88 88) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),(R (R (R Z6328 u16 16) u80 80) u116 116),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2969 u60 60) u62 62),(R (R Z7487 u16 16) u80 80),(R (R Z2969 u60 60) u62 62),(R (R Z2969 u60 60) u62 62)⟩⟩,⟨⟨Z359,Z4604,Z359,Z359⟩,⟨(R u93 Z1286 93),(R (R Z5623 u62 62) u126 126),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2182,Z6498,Z2182,Z2182⟩,Z3274⟩,⟨⟨Z536,(R (R Z4874 u62 62) u126 126),Z536,Z536⟩,⟨Z1441,Z6018,Z1441,Z1441⟩,⟨(R u109 Z2412 109),(R Z6668 u116 116),(R u109 Z2412 109),(R u109 Z2412 109)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z5176 u62 62) u126 126),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1617,Z6202,Z1617,Z1617⟩,⟨Z2731,(R (R (R Z7405 u16 16) u80 80) u116 116),Z2731,Z2731⟩⟩,⟨⟨Z263,Z4208,Z263,Z263⟩,⟨Z1114,Z5424,Z1114,Z1114⟩,⟨Z1962,(R Z6378 u116 116),Z1962,Z1962⟩,⟨Z3017,(R Z7635 u88 88),Z3017,Z3017⟩⟩,⟨⟨(R Z401 u80 80),Z4734,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1336,(R (R Z5700 u62 62) u126 126),Z1336,Z1336⟩,⟨Z2231,(R Z6546 u116 116),Z2231,Z2231⟩,Z3319⟩,⟨⟨Z557,(R Z4943 u20 20),Z557,Z557⟩,⟨(R u124 Z1457 124),(R Z6056 u88 88),(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u49 Z2492 49),(R (R Z6785 u16 16) u80 80),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3984,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z930,Z5247,Z930,Z930⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6252,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u39 Z2801 39),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u39 Z2801 39),(R u39 Z2801 39)⟩⟩,⟨⟨Z291,(R (R (R Z4305 u20 20) u62 62) u126 126),Z291,Z291⟩,⟨Z1146,Z5489,Z1146,Z1146⟩,⟨(R (R u39 Z2002 39) u47 47),(R Z6426 u116 116),(R (R u39 Z2002 39) u47 47),(R (R u39 Z2002 39) u47 47)⟩,Z3044⟩,⟨⟨Z475,Z4767,Z475,Z475⟩,⟨Z1358,(R (R Z5845 u62 62) u126 126),Z1358,Z1358⟩,⟨(R (R Z2268 u36 36) u60 60),(R Z6580 u116 116),(R (R Z2268 u36 36) u60 60),(R (R Z2268 u36 36) u60 60)⟩,Z3375⟩,⟨⟨Z581,Z4997,Z581,Z581⟩,⟨(R u93 Z1490 93),Z6088,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u113 Z2517 113),(R Z7056 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z617 u80 80),(R Z5079 u20 20),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u93 Z1531 93),Z6136,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨Z2575,(R (R (R Z7190 u16 16) u80 80) u88 88),Z2575,Z2575⟩⟩,⟨⟨Z173,Z4062,Z173,Z173⟩,⟨Z984,(R (R (R Z5338 u20 20) u62 62) u126 126),Z984,Z984⟩,⟨(R u100 Z1801 100),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u120 (R (R Z2892 u88 88) u116 116) 120),(R (R Z7467 u16 16) u80 80),(R u120 (R (R Z2892 u88 88) u116 116) 120),(R u120 (R (R Z2892 u88 88) u116 116) 120)⟩⟩,⟨⟨Z340,(R (R Z4463 u62 62) u126 126),Z340,Z340⟩,⟨(R Z1198 u88 88),(R (R Z5570 u62 62) u126 126),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2133,(R (R Z6470 u88 88) u116 116),Z2133,Z2133⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨Z507,Z4819,Z507,Z507⟩,⟨Z1407,Z5988,Z1407,Z1407⟩,⟨(R u109 Z2324 109),Z6636,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3816,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z748 u13 13) u16 16) u47 47),Z5120,(R (R (R Z748 u13 13) u16 16) u47 47),(R (R (R Z748 u13 13) u16 16) u47 47)⟩,⟨(R u93 Z1581 93),Z6172,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2626 u116 116),(R (R Z7302 u16 16) u80 80),(R Z2626 u116 116),(R Z2626 u116 116)⟩⟩,⟨⟨(R u1 Z195 1),Z4156,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u93 Z1076 93),(R Z5389 u20 20),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R (R u100 Z1869 100) u116 116),(R (R Z6336 u16 16) u80 80),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨(R u124 Z2976 124),(R Z7502 u88 88),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z366,(R (R Z4666 u62 62) u126 126),Z366,Z366⟩,⟨(R u93 Z1299 93),(R (R Z5641 u62 62) u126 126),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R Z2187 u110 110),Z6508,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z542,(R (R Z4896 u62 62) u126 126),Z542,Z542⟩,⟨Z1445,Z6028,Z1445,Z1445⟩,⟨Z2435,Z6680,Z2435,Z2435⟩,Z3542⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3883,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z906 u20 20),(R (R Z5192 u62 62) u126 126),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨(R Z1629 u16 16),(R Z6210 u116 116),(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨(R (R Z2756 u56 56) u62 62),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R Z2756 u56 56) u62 62),(R (R Z2756 u56 56) u62 62)⟩⟩,⟨⟨Z275,(R (R Z4246 u62 62) u126 126),Z275,Z275⟩,⟨Z1119,Z5434,Z1119,Z1119⟩,⟨(R Z1971 u110 110),Z6394,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u124 Z3028 124),(R Z7639 u88 88),(R u124 Z3028 124),(R u124 Z3028 124)⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z4739,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1344,Z5732,Z1344,Z1344⟩,⟨Z2237,Z6554,Z2237,Z2237⟩,Z3328⟩,⟨⟨Z561,(R (R (R Z4950 u20 20) u62 62) u126 126),Z561,Z561⟩,⟨(R u29 Z1468 29),Z6064,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u49 Z2499 49),(R (R Z6902 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z934,Z5263,Z934,Z934⟩,⟨Z1712,Z6260,Z1712,Z1712⟩,⟨(R u120 Z2817 120),(R (R Z7437 u16 16) u80 80),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z295,Z4316,Z295,Z295⟩,⟨Z1155,(R (R Z5501 u62 62) u126 126),Z1155,Z1155⟩,⟨(R u39 Z2034 39),Z6434,(R u39 Z2034 39),(R u39 Z2034 39)⟩,(R u124 Z3082 124)⟩,⟨⟨Z488,(R (R Z4782 u62 62) u126 126),Z488,Z488⟩,⟨Z1368,(R (R Z5868 u62 62) u126 126),Z1368,Z1368⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6588,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,Z3397⟩,⟨⟨(R Z590 u16 16),Z5011,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1494 93),Z6096,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u49 Z2523 49),(R (R Z7068 u16 16) u80 80),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3763,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u109 (R u93 Z664 93) 109),Z5090,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,Z6144,Z1553,Z1553⟩,⟨(R u49 Z2579 49),(R (R (R Z7196 u16 16) u80 80) u116 116),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u100 Z177 100),Z4078,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1017,(R (R (R Z5350 u20 20) u62 62) u126 126),Z1017,Z1017⟩,⟨(R u100 Z1848 100),(R (R Z6312 u16 16) u80 80),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u113 Z2927 113),(R (R Z7472 u16 16) u80 80),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z349 u103 103),Z4492,(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1209,Z5580,Z1209,Z1209⟩,⟨Z2152,(R Z6478 u88 88),Z2152,Z2152⟩,(R (R Z3235 u47 47) u61 61)⟩,⟨⟨Z511,Z4825,Z511,Z511⟩,⟨Z1411,Z5996,Z1411,Z1411⟩,⟨(R u46 (R u45 Z2330 45) 46),Z6648,(R u46 (R u45 Z2330 45) 46),(R u46 (R u45 Z2330 45) 46)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3845,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z772 u80 80),Z5129,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u93 Z1591 93),Z6184,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R Z7306 u16 16) u80 80),(R (R (R Z2652 u20 20) u36 36) u60 60),(R (R (R Z2652 u20 20) u36 36) u60 60)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4184 u62 62) u126 126),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1091,(R Z5402 u20 20),Z1091,Z1091⟩,⟨(R Z1920 u103 103),(R (R Z6348 u16 16) u80 80),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u124 Z2988 124),(R Z7510 u88 88),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4688 u62 62) u126 126),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1316,Z5654,Z1316,Z1316⟩,⟨Z2198,Z6520,Z2198,Z2198⟩,(R u120 Z3299 120)⟩,⟨⟨Z546,Z4909,Z546,Z546⟩,⟨(R u124 Z1449 124),Z6036,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R (R Z2460 u16 16) u47 47),Z6696,(R (R Z2460 u16 16) u47 47),(R (R Z2460 u16 16) u47 47)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3887,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z922,Z5217,Z922,Z922⟩,⟨(R (R Z1653 u80 80) u88 88),Z6220,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 Z2763 120),(R (R Z7422 u16 16) u80 80),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z282,(R Z4256 u20 20),Z282,Z282⟩,⟨Z1131,(R (R Z5452 u62 62) u126 126),Z1131,Z1131⟩,⟨(R Z1976 u110 110),Z6410,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u124 Z3032 124)⟩,⟨⟨(R u65 Z441 65),(R Z4752 u20 20),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1349,Z5746,Z1349,Z1349⟩,⟨Z2241,Z6562,Z2241,Z2241⟩,Z3339⟩,⟨⟨Z565,Z4957,Z565,Z565⟩,⟨(R u29 Z1477 29),Z6072,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u113 Z2508 113),(R (R Z6935 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3998,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z959 u20 20),(R (R Z5301 u62 62) u126 126),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨(R Z1736 u36 36),(R Z6270 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2828,(R (R Z7444 u16 16) u80 80),Z2828,Z2828⟩⟩,⟨⟨Z299,Z4334,Z299,Z299⟩,⟨Z1165,(R (R Z5519 u62 62) u126 126),Z1165,Z1165⟩,⟨(R u100 Z2069 100),Z6442,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u124 Z3090 124)⟩,⟨⟨Z495,(R Z4787 u20 20),Z495,Z495⟩,⟨Z1380,Z5960,Z1380,Z1380⟩,⟨(R u124 (R u100 Z2282 100) 124),Z6596,(R u124 (R u100 Z2282 100) 124),(R u124 (R u100 Z2282 100) 124)⟩,Z3433⟩,⟨⟨Z595,Z5037,Z595,Z595⟩,⟨(R u93 Z1498 93),Z6106,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u49 Z2527 49),(R (R Z7074 u16 16) u80 80),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3716,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z606,(R (R Z5056 u62 62) u126 126),Z606,Z606⟩,⟨(R u29 Z1503 29),Z6118,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2532 49),(R Z7107 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z146,Z4028,Z146,Z146⟩,⟨Z970,(R Z5318 u20 20),Z970,Z970⟩,⟨Z1755,Z6282,Z1755,Z1755⟩,⟨(R u120 Z2874 120),(R (R Z7454 u16 16) u80 80),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨(R u39 Z320 39),Z4378,(R u39 Z320 39),(R u39 Z320 39)⟩,⟨Z1173,Z5531,Z1173,Z1173⟩,⟨(R u120 Z2076 120),(R Z6456 u88 88),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u124 (R Z3100 u116 116) 124)⟩,⟨⟨Z500,(R (R (R Z4797 u20 20) u62 62) u126 126),Z500,Z500⟩,⟨Z1385,(R (R Z5972 u16 16) u80 80),Z1385,Z1385⟩,⟨(R u124 (R u100 Z2288 100) 124),Z6614,(R u124 (R u100 Z2288 100) 124),(R u124 (R u100 Z2288 100) 124)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3794,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z720 u80 80) u110 110),Z5101,(R (R Z720 u80 80) u110 110),(R (R Z720 u80 80) u110 110)⟩,⟨(R u29 Z1564 29),Z6154,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2591 49),(R Z7203 u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u100 Z182 100),(R (R Z4116 u62 62) u126 126),(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R (R Z1037 u88 88) u116 116),(R Z5364 u20 20),(R (R Z1037 u88 88) u116 116),(R (R Z1037 u88 88) u116 116)⟩,⟨(R u100 Z1857 100),(R (R Z6322 u16 16) u80 80),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2946,(R (R Z7481 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z354,(R (R Z4547 u62 62) u126 126),Z354,Z354⟩,⟨Z1254,Z5603,Z1254,Z1254⟩,⟨Z2176,(R Z6492 u88 88),Z2176,Z2176⟩,Z3261⟩,⟨⟨Z524,Z4854,Z524,Z524⟩,⟨Z1425,Z6012,Z1425,Z1425⟩,⟨(R u46 (R u45 Z2338 45) 46),(R Z6660 u116 116),(R u46 (R u45 Z2338 45) 46),(R u46 (R u45 Z2338 45) 46)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3861,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5163 u62 62) u126 126),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1604,Z6196,Z1604,Z1604⟩,⟨(R u113 Z2714 113),(R (R Z7402 u16 16) u80 80),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z256,Z4199,Z256,Z256⟩,⟨Z1107,(R Z5411 u20 20),Z1107,Z1107⟩,⟨(R u46 Z1941 46),Z6366,(R u46 Z1941 46),(R u46 Z1941 46)⟩,⟨Z3012,(R Z7546 u116 116),Z3012,Z3012⟩⟩,⟨⟨Z386,(R (R Z4730 u62 62) u126 126),Z386,Z386⟩,⟨Z1329,Z5687,Z1329,Z1329⟩,⟨Z2223,Z6538,Z2223,Z2223⟩,(R u120 Z3310 120)⟩,⟨⟨Z554,Z4923,Z554,Z554⟩,⟨(R u124 Z1454 124),Z6050,(R u124 Z1454 124),(R u124 Z1454 124)⟩,⟨(R (R Z2487 u80 80) u110 110),(R (R Z6749 u16 16) u80 80),(R (R Z2487 u80 80) u110 110),(R (R Z2487 u80 80) u110 110)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3978,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z927,Z5234,Z927,Z927⟩,⟨(R (R Z1658 u80 80) u88 88),Z6242,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u120 Z2776 120),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z288,(R Z4288 u20 20),Z288,Z288⟩,⟨(R Z1143 u88 88),(R (R Z5479 u62 62) u126 126),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R u39 (R Z1998 u37 37) 39) u47 47),Z6420,(R (R u39 (R Z1998 u37 37) 39) u47 47),(R (R u39 (R Z1998 u37 37) 39) u47 47)⟩,Z3038⟩,⟨⟨Z460,Z4757,Z460,Z460⟩,⟨Z1355,(R (R Z5809 u62 62) u126 126),Z1355,Z1355⟩,⟨Z2255,Z6574,Z2255,Z2255⟩,Z3359⟩,⟨⟨Z575,(R (R Z4989 u62 62) u126 126),Z575,Z575⟩,⟨(R u93 Z1487 93),Z6082,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u113 Z2514 113),(R (R Z6944 u16 16) u80 80),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3726,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z614 u80 80),Z5067,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u93 Z1527 93),Z6130,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2556 113),(R Z7152 u116 116),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z4050,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z980,(R Z5331 u20 20),Z980,Z980⟩,⟨(R Z1789 u36 36),(R (R Z6298 u16 16) u80 80),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u120 (R (R Z2889 u88 88) u116 116) 120),(R (R Z7461 u16 16) u80 80),(R u120 (R (R Z2889 u88 88) u116 116) 120),(R u120 (R (R Z2889 u88 88) u116 116) 120)⟩⟩,⟨⟨Z331,(R (R Z4416 u62 62) u126 126),Z331,Z331⟩,⟨(R Z1195 u88 88),Z5552,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2121 109),(R Z6464 u88 88),(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R u124 (R Z3104 u116 116) 124)⟩,⟨⟨Z504,(R (R Z4811 u62 62) u126 126),Z504,Z504⟩,⟨Z1396,(R Z5982 u88 88),Z1396,Z1396⟩,⟨(R u109 Z2321 109),Z6626,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3464⟩⟩,⟨⟨⟨Z35,Z3800,Z35,Z35⟩,⟨(R (R Z745 u13 13) u16 16),Z5110,(R (R Z745 u13 13) u16 16),(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 Z1568 29),Z6164,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2615 113),(R (R Z7298 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R u100 Z186 100),Z4132,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨Z1042,(R (R (R Z5371 u20 20) u62 62) u126 126),Z1042,Z1042⟩,⟨(R u100 Z1866 100),(R (R Z6330 u16 16) u80 80),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2970 u60 60),Z7492,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z360,(R (R Z4614 u62 62) u126 126),Z360,Z360⟩,⟨(R u93 Z1287 93),Z5632,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2183 u110 110),Z6500,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R (R Z3285 u56 56) u60 60) u62 62)⟩,⟨⟨Z538,Z4875,Z538,Z538⟩,⟨Z1442,Z6020,Z1442,Z1442⟩,⟨(R u109 Z2420 109),(R Z6672 u116 116),(R u109 Z2420 109),(R u109 Z2420 109)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3880,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z5181 u62 62) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1624,Z6204,Z1624,Z1624⟩,⟨Z2734,(R (R Z7407 u16 16) u80 80),Z2734,Z2734⟩⟩,⟨⟨Z267,Z4210,Z267,Z267⟩,⟨Z1116,Z5426,Z1116,Z1116⟩,⟨Z1963,Z6382,Z1963,Z1963⟩,⟨Z3018,(R Z7636 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R Z402 u88 88),(R Z4735 u20 20),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1341,(R (R Z5707 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2233,(R Z6548 u116 116),Z2233,Z2233⟩,Z3320⟩,⟨⟨Z558,(R Z4945 u20 20),Z558,Z558⟩,⟨(R u124 Z1458 124),Z6058,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u49 Z2495 49),(R (R Z6789 u16 16) u80 80),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3581⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z3986 u20 20),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z931,Z5249,Z931,Z931⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6254,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2802,(R (R (R Z7431 u16 16) u80 80) u88 88),Z2802,Z2802⟩⟩,⟨⟨Z292,(R (R (R Z4306 u20 20) u62 62) u126 126),Z292,Z292⟩,⟨(R Z1147 u88 88),(R (R Z5492 u62 62) u126 126),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R (R u39 (R Z2003 u37 37) 39) u47 47),(R Z6428 u116 116),(R (R u39 (R Z2003 u37 37) 39) u47 47),(R (R u39 (R Z2003 u37 37) 39) u47 47)⟩,Z3051⟩,⟨⟨Z478,(R Z4768 u20 20),Z478,Z478⟩,⟨Z1359,(R (R Z5852 u62 62) u126 126),Z1359,Z1359⟩,⟨(R u100 Z2270 100),Z6582,(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3382⟩,⟨⟨Z585,(R (R Z5000 u62 62) u126 126),Z585,Z585⟩,⟨(R u93 Z1491 93),Z6090,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u113 Z2519 113),Z7057,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u109 (R u93 Z654 93) 109),(R (R (R Z5086 u20 20) u62 62) u126 126),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),Z6138,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2576 49),(R (R Z7191 u16 16) u80 80),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u100 Z174 100),Z4066,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z985,(R Z5339 u20 20),Z985,Z985⟩,⟨(R Z1817 u103 103),(R (R Z6306 u16 16) u80 80),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2893,(R (R (R Z7468 u16 16) u80 80) u116 116),Z2893,Z2893⟩⟩,⟨⟨Z343,(R (R Z4464 u62 62) u126 126),Z343,Z343⟩,⟨(R Z1199 u88 88),Z5571,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,(R (R Z6472 u88 88) u116 116),Z2136,Z2136⟩,Z3211⟩,⟨⟨Z508,Z4820,Z508,Z508⟩,⟨Z1408,Z5990,Z1408,Z1408⟩,⟨(R u109 Z2325 109),Z6638,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3823,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z750 u13 13) u47 47),Z5121,(R (R Z750 u13 13) u47 47),(R (R Z750 u13 13) u47 47)⟩,⟨(R u93 Z1582 93),(R (R Z6174 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R Z7303 u16 16) u80 80),(R (R (R Z2649 u36 36) u56 56) u60 60),(R (R (R Z2649 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R (R Z218 u13 13) u37 37),Z4162,(R (R Z218 u13 13) u37 37),(R (R Z218 u13 13) u37 37)⟩,⟨(R u93 Z1077 93),(R Z5397 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R (R u100 Z1870 100) u116 116),(R (R Z6340 u16 16) u80 80),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2982,(R Z7503 u88 88),Z2982,Z2982⟩⟩,⟨⟨Z369,(R (R Z4667 u62 62) u126 126),Z369,Z369⟩,⟨Z1304,(R (R Z5645 u62 62) u126 126),Z1304,Z1304⟩,⟨(R Z2188 u110 110),(R Z6512 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u124 Z3296 124)⟩,⟨⟨Z543,(R (R Z4903 u62 62) u126 126),Z543,Z543⟩,⟨(R u124 Z1446 124),Z6030,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R u46 Z2447 46),Z6688,(R u46 Z2447 46),(R u46 Z2447 46)⟩,Z3543⟩⟩,⟨⟨⟨Z87,Z3884,Z87,Z87⟩,⟨(R Z907 u20 20),(R Z5203 u20 20),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R Z1630 u16 16),(R Z6212 u116 116),(R Z1630 u16 16),(R Z1630 u16 16)⟩,⟨(R Z2757 u56 56),(R (R Z7416 u16 16) u80 80),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z276,(R (R Z4247 u62 62) u126 126),Z276,Z276⟩,⟨Z1121,Z5436,Z1121,Z1121⟩,⟨(R Z1972 u110 110),(R Z6402 u88 88),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u124 Z3029 124),(R Z7640 u88 88),(R u124 Z3029 124),(R u124 Z3029 124)⟩⟩,⟨⟨Z406,Z4740,Z406,Z406⟩,⟨Z1345,(R (R Z5736 u62 62) u126 126),Z1345,Z1345⟩,⟨Z2238,Z6556,Z2238,Z2238⟩,Z3333⟩,⟨⟨Z562,(R Z4951 u20 20),Z562,Z562⟩,⟨(R u29 Z1469 29),Z6066,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u49 Z2505 49),(R (R Z6932 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3992,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z936,(R (R Z5266 u62 62) u126 126),Z936,Z936⟩,⟨(R Z1733 u36 36),Z6262,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u120 Z2818 120),(R (R (R Z7438 u16 16) u80 80) u116 116),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z296,Z4318,Z296,Z296⟩,⟨Z1158,Z5502,Z1158,Z1158⟩,⟨(R u39 Z2039 39),Z6436,(R u39 Z2039 39),(R u39 Z2039 39)⟩,(R u124 Z3084 124)⟩,⟨⟨Z489,Z4783,Z489,Z489⟩,⟨Z1369,Z5954,Z1369,Z1369⟩,⟨(R u100 Z2277 100),Z6590,(R u100 Z2277 100),(R u100 Z2277 100)⟩,Z3399⟩,⟨⟨(R Z591 u16 16),Z5023,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1495 93),Z6100,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u49 Z2524 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3764,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z671,Z5091,Z671,Z671⟩,⟨(R u29 Z1554 29),(R Z6146 u116 116),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2587 49),(R (R Z7198 u16 16) u80 80),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z178,Z4094,Z178,Z178⟩,⟨Z1018,(R Z5352 u20 20),Z1018,Z1018⟩,⟨(R u100 Z1849 100),(R (R Z6314 u16 16) u80 80),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R u113 Z2928 113),(R (R Z7473 u16 16) u80 80),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z350 u103 103),(R (R Z4506 u62 62) u126 126),(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1215,(R (R Z5586 u62 62) u126 126),Z1215,Z1215⟩,⟨(R u46 Z2153 46),(R Z6482 u88 88),(R u46 Z2153 46),(R u46 Z2153 46)⟩,(R (R Z3237 u47 47) u61 61)⟩,⟨⟨Z512,(R (R Z4836 u62 62) u126 126),Z512,Z512⟩,⟨Z1413,Z6000,Z1413,Z1413⟩,⟨(R u46 (R u45 Z2331 45) 46),Z6652,(R u46 (R u45 Z2331 45) 46),(R u46 (R u45 Z2331 45) 46)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3847,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z773 u80 80),(R (R Z5136 u62 62) u126 126),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u93 Z1592 93),(R Z6186 u88 88),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R Z7308 u88 88),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2653 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4192 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1095,(R Z5403 u20 20),Z1095,Z1095⟩,⟨Z1924,Z6350,Z1924,Z1924⟩,⟨Z2992,(R Z7511 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4701 u62 62) u126 126),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,Z5658,Z1321,Z1321⟩,⟨Z2199,Z6524,Z2199,Z2199⟩,Z3300⟩,⟨⟨Z547,Z4910,Z547,Z547⟩,⟨Z1450,Z6038,Z1450,Z1450⟩,⟨Z2466,Z6700,Z2466,Z2466⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3888,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z923,(R (R Z5220 u62 62) u126 126),Z923,Z923⟩,⟨(R Z1654 u88 88),Z6224,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u120 Z2764 120),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z284,(R Z4258 u20 20),Z284,Z284⟩,⟨Z1138,Z5459,Z1138,Z1138⟩,⟨(R u39 Z1983 39),Z6412,(R u39 Z1983 39),(R u39 Z1983 39)⟩,(R u124 Z3033 124)⟩,⟨⟨(R u65 Z446 65),Z4753,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1350,(R (R Z5752 u62 62) u126 126),Z1350,Z1350⟩,⟨Z2242,Z6564,Z2242,Z2242⟩,Z3351⟩,⟨⟨Z567,(R (R Z4964 u62 62) u126 126),Z567,Z567⟩,⟨(R (R u29 (R Z1483 u13 13) 29) u61 61),Z6074,(R (R u29 (R Z1483 u13 13) 29) u61 61),(R (R u29 (R Z1483 u13 13) 29) u61 61)⟩,⟨(R u113 Z2509 113),(R (R Z6936 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4006,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z960 u20 20),(R (R Z5305 u62 62) u126 126),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u100 Z1749 100),(R Z6272 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2831,(R (R Z7445 u16 16) u80 80),Z2831,Z2831⟩⟩,⟨⟨Z300,Z4336,Z300,Z300⟩,⟨Z1167,Z5523,Z1167,Z1167⟩,⟨(R u120 Z2070 120),Z6444,(R u120 Z2070 120),(R u120 Z2070 120)⟩,(R u124 Z3091 124)⟩,⟨⟨Z496,(R Z4790 u20 20),Z496,Z496⟩,⟨Z1381,Z5962,Z1381,Z1381⟩,⟨(R u100 Z2283 100),Z6600,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3434⟩,⟨⟨Z599,(R (R Z5040 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1499 93),Z6108,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u49 Z2528 49),(R (R (R Z7076 u16 16) u80 80) u116 116),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3719,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z607,Z5058,Z607,Z607⟩,⟨(R u29 Z1505 29),Z6120,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2553 113),(R Z7113 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z4042 u62 62) u126 126),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z971,(R Z5322 u20 20),Z971,Z971⟩,⟨Z1756,Z6284,Z1756,Z1756⟩,⟨(R u120 Z2880 120),(R (R Z7457 u16 16) u80 80),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z321,Z4388,Z321,Z321⟩,⟨Z1186,Z5533,Z1186,Z1186⟩,⟨(R u109 Z2110 109),(R Z6458 u88 88),(R u109 Z2110 109),(R u109 Z2110 109)⟩,(R u124 Z3101 124)⟩,⟨⟨Z501,Z4800,Z501,Z501⟩,⟨Z1391,Z5974,Z1391,Z1391⟩,⟨(R u109 Z2318 109),Z6616,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3795,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z721 u80 80) u110 110),Z5104,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨(R u29 Z1565 29),Z6156,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2612 113),(R (R Z7293 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u100 Z183 100),(R Z4126 u20 20),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1038 u88 88) u116 116),(R Z5366 u20 20),(R (R Z1038 u88 88) u116 116),(R (R Z1038 u88 88) u116 116)⟩,⟨(R u100 Z1859 100),(R (R Z6324 u16 16) u80 80),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R Z2967 u60 60) u62 62),(R (R Z7484 u16 16) u80 80),(R (R Z2967 u60 60) u62 62),(R (R Z2967 u60 60) u62 62)⟩⟩,⟨⟨Z356,(R (R Z4548 u62 62) u126 126),Z356,Z356⟩,⟨(R u29 Z1255 29),(R (R Z5606 u62 62) u126 126),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2177,Z6494,Z2177,Z2177⟩,Z3263⟩,⟨⟨Z528,(R (R Z4857 u62 62) u126 126),Z528,Z528⟩,⟨(R (R Z1437 u20 20) u60 60),Z6014,(R (R Z1437 u20 20) u60 60),(R (R Z1437 u20 20) u60 60)⟩,⟨(R u109 Z2409 109),(R Z6664 u116 116),(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5164,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1606,Z6198,Z1606,Z1606⟩,⟨(R u113 Z2719 113),(R (R Z7403 u16 16) u80 80),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z261,Z4200,Z261,Z261⟩,⟨Z1108,(R (R (R Z5417 u20 20) u62 62) u126 126),Z1108,Z1108⟩,⟨Z1943,Z6368,Z1943,Z1943⟩,⟨Z3015,(R Z7553 u116 116),Z3015,Z3015⟩⟩,⟨⟨Z392,(R (R Z4731 u62 62) u126 126),Z392,Z392⟩,⟨Z1330,(R (R Z5691 u62 62) u126 126),Z1330,Z1330⟩,⟨Z2224,Z6542,Z2224,Z2224⟩,Z3317⟩,⟨⟨Z555,(R (R Z4935 u62 62) u126 126),Z555,Z555⟩,⟨(R u124 Z1455 124),Z6052,(R u124 Z1455 124),(R u124 Z1455 124)⟩,⟨(R u49 Z2490 49),(R (R (R Z6781 u16 16) u80 80) u88 88),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3980,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z928,Z5242,Z928,Z928⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6244,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2785 u126 126),(R (R (R (R Z7428 u16 16) u80 80) u88 88) u116 116),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨Z289,(R Z4289 u20 20),Z289,Z289⟩,⟨(R Z1144 u88 88),Z5480,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R u39 (R Z1999 u37 37) 39) u47 47),Z6422,(R (R u39 (R Z1999 u37 37) 39) u47 47),(R (R u39 (R Z1999 u37 37) 39) u47 47)⟩,Z3042⟩,⟨⟨Z471,Z4763,Z471,Z471⟩,⟨Z1356,(R (R Z5816 u62 62) u126 126),Z1356,Z1356⟩,⟨(R (R Z2263 u36 36) u60 60),Z6576,(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,Z3366⟩,⟨⟨Z579,Z4993,Z579,Z579⟩,⟨(R u93 Z1488 93),Z6084,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u113 Z2515 113),(R (R Z6945 u16 16) u80 80),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3729,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z615,(R (R Z5071 u62 62) u126 126),Z615,Z615⟩,⟨(R u93 Z1528 93),Z6132,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2557 113),(R (R Z7173 u16 16) u80 80),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R (R Z167 u20 20) u36 36),Z4056,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z981,(R Z5333 u20 20),Z981,Z981⟩,⟨(R u100 Z1799 100),(R (R Z6300 u16 16) u80 80),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R (R Z7462 u16 16) u80 80) u116 116),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z332,Z4442,Z332,Z332⟩,⟨(R Z1196 u88 88),Z5554,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2122 109),(R Z6466 u88 88),(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z505,Z4814,Z505,Z505⟩,⟨Z1402,(R Z5984 u88 88),Z1402,Z1402⟩,⟨(R u109 Z2322 109),Z6628,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3811,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z746 u13 13) u16 16) u47 47),(R (R Z5113 u62 62) u126 126),(R (R (R Z746 u13 13) u16 16) u47 47),(R (R (R Z746 u13 13) u16 16) u47 47)⟩,⟨(R u29 Z1569 29),Z6168,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2616 113),(R (R Z7299 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u100 Z187 100),Z4136,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u29 Z1044 29),(R Z5383 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R (R u100 Z1867 100) u116 116),(R (R Z6332 u16 16) u80 80),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R (R Z2972 u60 60) u62 62),Z7497,(R (R Z2972 u60 60) u62 62),(R (R Z2972 u60 60) u62 62)⟩⟩,⟨⟨Z363,(R (R Z4615 u62 62) u126 126),Z363,Z363⟩,⟨(R u93 Z1292 93),Z5633,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2184 u110 110),Z6502,(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R (R (R Z3286 u56 56) u60 60) u62 62)⟩,⟨⟨Z539,(R (R Z4887 u62 62) u126 126),Z539,Z539⟩,⟨(R u124 Z1443 124),Z6022,(R u124 Z1443 124),(R u124 Z1443 124)⟩,⟨(R u109 Z2421 109),Z6674,(R u109 Z2421 109),(R u109 Z2421 109)⟩,Z3538⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z883,(R (R Z5185 u62 62) u126 126),Z883,Z883⟩,⟨(R Z1627 u16 16),Z6206,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨Z2753,(R (R Z7409 u16 16) u80 80),Z2753,Z2753⟩⟩,⟨⟨Z268,Z4219,Z268,Z268⟩,⟨Z1117,(R (R Z5429 u62 62) u126 126),Z1117,Z1117⟩,⟨Z1966,Z6386,Z1966,Z1966⟩,⟨(R Z3023 u60 60),(R (R Z7637 u88 88) u116 116),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z4736,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1342,Z5720,Z1342,Z1342⟩,⟨Z2235,Z6550,Z2235,Z2235⟩,Z3324⟩,⟨⟨Z559,(R Z4946 u20 20),Z559,Z559⟩,⟨(R u124 Z1459 124),Z6060,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u49 Z2496 49),(R (R Z6791 u16 16) u80 80),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z3988 u20 20),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z932,Z5253,Z932,Z932⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6256,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u39 Z2807 39),(R (R (R Z7432 u16 16) u80 80) u88 88),(R u39 Z2807 39),(R u39 Z2807 39)⟩⟩,⟨⟨Z293,(R (R (R Z4308 u20 20) u62 62) u126 126),Z293,Z293⟩,⟨Z1148,Z5493,Z1148,Z1148⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,(R u124 Z3079 124)⟩,⟨⟨Z481,Z4770,Z481,Z481⟩,⟨Z1360,(R (R Z5855 u62 62) u126 126),Z1360,Z1360⟩,⟨(R u124 Z2271 124),Z6584,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3392⟩,⟨⟨(R Z586 u16 16),Z5003,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1492 93),Z6092,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u113 Z2521 113),Z7060,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5088,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),Z6140,(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u49 Z2577 49),(R (R Z7194 u16 16) u80 80),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z175,Z4070,Z175,Z175⟩,⟨Z986,(R Z5345 u20 20),Z986,Z986⟩,⟨(R u100 Z1845 100),(R (R Z6308 u16 16) u80 80),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u49 Z2895 49),(R (R Z7470 u16 16) u80 80),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z347,Z4470,Z347,Z347⟩,⟨Z1203,(R (R Z5575 u62 62) u126 126),Z1203,Z1203⟩,⟨Z2150,(R Z6474 u88 88),Z2150,Z2150⟩,Z3216⟩,⟨⟨Z509,Z4821,Z509,Z509⟩,⟨Z1409,Z5992,Z1409,Z1409⟩,⟨(R u109 Z2326 109),Z6640,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3830,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z767,Z5122,Z767,Z767⟩,⟨(R u93 Z1583 93),Z6178,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R Z7304 u16 16) u80 80),(R (R (R Z2650 u20 20) u56 56) u60 60),(R (R (R Z2650 u20 20) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4182 u62 62) u126 126),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1082 93),(R Z5398 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u109 Z1905 109),(R (R Z6342 u16 16) u80 80),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u124 Z2986 124),(R Z7505 u88 88),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z372,(R (R Z4668 u62 62) u126 126),Z372,Z372⟩,⟨Z1307,Z5646,Z1307,Z1307⟩,⟨Z2189,Z6516,Z2189,Z2189⟩,(R u124 Z3297 124)⟩,⟨⟨Z544,Z4904,Z544,Z544⟩,⟨Z1447,Z6032,Z1447,Z1447⟩,⟨(R u46 Z2449 46),Z6692,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3545⟩⟩,⟨⟨⟨Z88,Z3885,Z88,Z88⟩,⟨Z920,(R (R (R Z5206 u20 20) u62 62) u126 126),Z920,Z920⟩,⟨(R Z1631 u16 16),Z6216,(R Z1631 u16 16),(R Z1631 u16 16)⟩,⟨(R (R Z2758 u56 56) u62 62),(R (R Z7419 u16 16) u80 80),(R (R Z2758 u56 56) u62 62),(R (R Z2758 u56 56) u62 62)⟩⟩,⟨⟨Z277,(R (R Z4248 u62 62) u126 126),Z277,Z277⟩,⟨Z1127,(R (R Z5441 u62 62) u126 126),Z1127,Z1127⟩,⟨(R Z1974 u110 110),(R Z6404 u88 88),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u124 Z3030 124),(R Z7641 u88 88),(R u124 Z3030 124),(R u124 Z3030 124)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4749 u62 62) u126 126),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1347,(R (R Z5741 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2239,Z6558,Z2239,Z2239⟩,Z3335⟩,⟨⟨Z563,Z4953,Z563,Z563⟩,⟨(R u29 Z1470 29),Z6068,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u113 Z2506 113),(R (R Z6933 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z957 u20 20),(R (R Z5283 u62 62) u126 126),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨(R Z1734 u36 36),Z6264,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 Z2820 120),(R (R Z7442 u16 16) u80 80),(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z297,Z4326,Z297,Z297⟩,⟨Z1160,(R (R Z5508 u62 62) u126 126),Z1160,Z1160⟩,⟨Z2045,Z6438,Z2045,Z2045⟩,(R u124 Z3085 124)⟩,⟨⟨Z491,(R Z4784 u20 20),Z491,Z491⟩,⟨Z1374,Z5956,Z1374,Z1374⟩,⟨(R u124 Z2278 124),Z6592,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3413⟩,⟨⟨Z593,(R (R Z5027 u62 62) u126 126),Z593,Z593⟩,⟨(R u93 Z1496 93),Z6102,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u49 Z2525 49),(R (R Z7071 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3765,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z692 u13 13) u16 16),Z5093,(R (R Z692 u13 13) u16 16),(R (R Z692 u13 13) u16 16)⟩,⟨(R u29 Z1555 29),(R Z6148 u116 116),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2588 49),(R (R Z7199 u16 16) u80 80),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z179,Z4100,Z179,Z179⟩,⟨Z1023,(R Z5354 u20 20),Z1023,Z1023⟩,⟨(R u100 Z1851 100),(R (R Z6316 u16 16) u80 80),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u113 Z2933 113),(R (R (R Z7475 u16 16) u80 80) u116 116),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R Z351 u103 103),(R (R Z4507 u62 62) u126 126),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨(R (R Z1224 u20 20) u56 56),Z5589,(R (R Z1224 u20 20) u56 56),(R (R Z1224 u20 20) u56 56)⟩,⟨Z2156,(R Z6484 u88 88),Z2156,Z2156⟩,Z3258⟩,⟨⟨Z518,Z4838,Z518,Z518⟩,⟨Z1414,Z6004,Z1414,Z1414⟩,⟨(R u46 (R u45 Z2333 45) 46),(R Z6654 u116 116),(R u46 (R u45 Z2333 45) 46),(R u46 (R u45 Z2333 45) 46)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3848,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z774 u80 80),Z5143,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u93 Z1593 93),Z6190,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),Z7352,(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60),(R (R (R (R Z2654 u20 20) u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z233 65),Z4194,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1096,(R (R (R Z5406 u20 20) u62 62) u126 126),Z1096,Z1096⟩,⟨Z1936,(R Z6354 u88 88),Z1936,Z1936⟩,⟨(R Z2997 u126 126),Z7518,(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4702 u62 62) u126 126),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1323,(R (R Z5661 u62 62) u126 126),Z1323,Z1323⟩,⟨Z2209,Z6528,Z2209,Z2209⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z548,Z4915,Z548,Z548⟩,⟨Z1451,Z6040,Z1451,Z1451⟩,⟨(R Z2482 u110 110),Z6708,(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3889,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z924,Z5224,Z924,Z924⟩,⟨(R Z1655 u80 80),Z6228,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2770,(R (R (R Z7424 u16 16) u80 80) u88 88),Z2770,Z2770⟩⟩,⟨⟨Z285,(R Z4260 u20 20),Z285,Z285⟩,⟨Z1139,(R (R Z5462 u62 62) u126 126),Z1139,Z1139⟩,⟨(R u39 Z1984 39),Z6414,(R u39 Z1984 39),(R u39 Z1984 39)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z447 65),Z4754,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1351,(R (R Z5800 u62 62) u126 126),Z1351,Z1351⟩,⟨Z2243,Z6568,Z2243,Z2243⟩,Z3352⟩,⟨⟨Z569,Z4967,Z569,Z569⟩,⟨(R u93 Z1484 93),Z6076,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u113 Z2510 113),(R (R Z6938 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4008,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z967,Z5306,Z967,Z967⟩,⟨(R u100 Z1750 100),Z6276,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2839 u103 103),(R (R Z7446 u16 16) u80 80),(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z308,(R (R Z4362 u62 62) u126 126),Z308,Z308⟩,⟨Z1169,Z5525,Z1169,Z1169⟩,⟨(R u120 Z2072 120),Z6448,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z3094 124)⟩,⟨⟨Z497,(R Z4792 u20 20),Z497,Z497⟩,⟨Z1382,Z5964,Z1382,Z1382⟩,⟨(R u124 Z2284 124),Z6604,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3437⟩,⟨⟨Z600,Z5041,Z600,Z600⟩,⟨Z1500,(R (R Z6110 u16 16) u80 80),Z1500,Z1500⟩,⟨(R u49 Z2529 49),(R (R Z7077 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33813 ok33813)
