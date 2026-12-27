import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s30952 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432993296) (lf 57349) (lf 57349)) (node (lf 88859811084653856798556166) (lf 6420178592157042720796) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125908377247941) (lf 7084369475098456277038) (lf 125908377247941) (lf 125908377247941)) (node (lf 139104127393965) (lf 138004682096744) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 4899086345) (lf 11678277678) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577741) (lf 139648446742556) (lf 130304007577741) (lf 130304007577741)) (node (lf 121510062301381) (lf 9372080995515052818484) (lf 121510062301381) (lf 121510062301381)) (node (lf 14093884496544902529086) (lf 936825693676175372) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1204243) (lf 1135017070347386952) (lf 1204243) (lf 1204243)) (node (lf 846776247694688404) (lf 9371900839435329765406) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1745097) (lf 9372081008709192351820) (lf 1745097) (lf 1745097)) (node (lf 3375405) (lf 747687705076613156) (lf 3375405) (lf 3375405))) (node (node (lf 1269907) (lf 819747494782369808) (lf 1269907) (lf 1269907)) (node (lf 8389107757) (lf 1134999473396383784) (lf 8389107757) (lf 8389107757)) (node (lf 1876163) (lf 1130512368188047382) (lf 1876163) (lf 1876163)) (node (lf 3309923) (lf 1071971067906097208) (lf 3309923) (lf 3309923)))) (node (node (node (lf 7158066364012550996100) (lf 1134992876326379548) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 9297915703657241051164) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 7822338317239982850094) (lf 1646665) (lf 1646665)) (node (lf 139654017663150) (lf 7674521149379438624776) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 13624254603) (lf 918841538447507508) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510351) (lf 6420241643651337650206) (lf 97318524510351) (lf 97318524510351)) (node (lf 6510223437) (lf 138550679928886) (lf 6510223437) (lf 6510223437)) (node (lf 3318163) (lf 738668411999256590) (lf 3318163) (lf 3318163))) (node (node (lf 117108525670547) (lf 1335392) (lf 117108525670547) (lf 117108525670547)) (node (lf 855784546461073558) (lf 9371720700947792756776) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810587) (lf 9372081014206750490710) (lf 1810587) (lf 1810587)) (node (lf 3522875) (lf 7674728330355460833316) (lf 3522875) (lf 3522875))) (node (node (lf 10551960982613777399830) (lf 1144008871808172048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8523358271) (lf 98967589650476) (lf 8523358271) (lf 8523358271)) (node (lf 7315693637) (lf 1130511269750145062) (lf 7315693637) (lf 7315693637)) (node (lf 3342709) (lf 114357128986704) (lf 3342709) (lf 3342709)))) (node (node (node (lf 11074117765) (lf 878300894658461736) (lf 11074117765) (lf 11074117765)) (node (lf 97318121824393) (lf 95667980976156) (lf 97318121824393) (lf 97318121824393)) (node (lf 14027399367) (lf 1144009971320225838) (lf 14027399367) (lf 14027399367)) (node (lf 68727329300565) (lf 96766151016456) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 112711552835723) (lf 918834384642531382) (lf 112711552835723) (lf 112711552835723)) (node (lf 106114751783085) (lf 7822203200455068467230) (lf 106114751783085) (lf 106114751783085)) (node (lf 16309199059) (lf 9298077853035035983936) (lf 16309199059) (lf 16309199059)) (node (lf 3326223) (lf 7674584206371291693076) (lf 3326223) (lf 3326223))) (node (node (lf 5838725143) (lf 117654187327555) (lf 5838725143) (lf 5838725143)) (node (lf 499763) (lf 7379517376979811090472) (lf 499763) (lf 499763)) (node (lf 6241755165) (lf 1130533257969762312) (lf 6241755165) (lf 6241755165)) (node (lf 3227975) (lf 882802295128490022) (lf 3227975) (lf 3227975))) (node (node (lf 319523) (lf 1135006070465789968) (lf 319523) (lf 319523)) (node (lf 17114325151) (lf 864785692898099244) (lf 17114325151) (lf 17114325151)) (node (lf 7986798663) (lf 138004682637422) (lf 7986798663) (lf 7986798663)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 918841537910636588) (lf 4765048839) (lf 4765048839)) (node (lf 8633859947400709554314) (lf 7896026204447548293148) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 59928551710789) (lf 112162266251316) (lf 59928551710789) (lf 59928551710789)) (node (lf 1024123) (lf 6051171644292049518604) (lf 1024123) (lf 1024123))) (node (node (lf 9961448981879765196806) (lf 954868685058244672) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 1482805) (lf 7527136360068471586846) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 13422559304) (lf 14295802005) (lf 14295802005)) (node (lf 3440927) (lf 7305649325995941199894) (lf 3440927) (lf 3440927))) (node (node (lf 963870386419851398) (lf 918820090991050768) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 2056383) (lf 900812290893873192) (lf 2056383) (lf 2056383)) (node (lf 17114587351) (lf 1130494775867523092) (lf 17114587351) (lf 17114587351)) (node (lf 3539287) (lf 936857585956028486) (lf 3539287) (lf 3539287))) (node (node (lf 125905692598437) (lf 954873077803057168) (lf 125905692598437) (lf 125905692598437)) (node (lf 680003) (lf 9371900847131911159852) (lf 680003) (lf 680003)) (node (lf 1941613) (lf 1130533261996294212) (lf 1941613) (lf 1941613)) (lf 100060054863888)))) (node (node (node (node (lf 1138821) (lf 878301993364799516) (lf 1138821) (lf 1138821)) (node (lf 96218610196615) (lf 7822131141761518780444) (lf 96218610196615) (lf 96218610196615)) (node (lf 8412634141899923931268) (lf 7822239238048180518958) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1135037413930401964) (lf 138004547928172) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 110512261111943) (lf 954870335063883822) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488486564) (lf 9298122869240100470812) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 130306155323533) (lf 9298023804341949300790) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718399) (lf 792714907807285262) (lf 17114718399) (lf 17114718399))) (node (node (lf 14161191059) (lf 954875284275494988) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1134993975838244894) (lf 65424767508519) (lf 65424767508519)) (node (lf 761931) (lf 139652204838996) (lf 761931) (lf 761931)) (node (lf 3359023) (lf 891809494249029668) (lf 3359023) (lf 3359023))) (node (node (lf 10478164980977407000588) (lf 11274616848) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953559197) (lf 6715398563727063498796) (lf 12953559197) (lf 12953559197)) (node (lf 1892547) (lf 137998776565782) (lf 1892547) (lf 1892547)) (node (lf 3309929) (lf 7674737355146901635140) (lf 3309929) (lf 3309929)))) (node (node (node (lf 4630585349) (lf 819741998096760862) (lf 4630585349) (lf 4630585349)) (node (lf 31338833174537) (lf 6715389547731715719196) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729796874311) (lf 9371864819434403758126) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449976913) (lf 738665109437841416) (lf 7449976913) (lf 7449976913))) (node (node (lf 7453250302387237781643) (lf 954870335466537012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403519221903) (lf 7527046288075924013086) (lf 131403519221903) (lf 131403519221903)) (node (lf 53331750363153) (lf 963870382258569270) (lf 53331750363153) (lf 53331750363153)) (node (lf 3449251) (lf 1062946278613024782) (lf 3449251) (lf 3449251))) (node (node (lf 117110136348821) (lf 16912449603) (lf 117110136348821) (lf 117110136348821)) (node (lf 104465886920854) (lf 7822203205952626606120) (lf 104465886920854) (lf 104465886920854)) (node (lf 1728715) (lf 1130481580922486792) (lf 1728715) (lf 1728715)) (node (lf 3440961) (lf 891802893152731172) (lf 3440961) (lf 3440961))) (node (node (lf 14966579351) (lf 900815587817930768) (lf 14966579351) (lf 14966579351)) (node (lf 4228243487) (lf 9297969755648862617644) (lf 4228243487) (lf 4228243487)) (node (lf 6778560549) (lf 1130533259983028262) (lf 6778560549) (lf 6778560549)) (node (lf 3277175) (lf 1071986461606002796) (lf 3277175) (lf 3277175)))) (node (node (node (lf 13221798021) (lf 918841537642201128) (lf 13221798021) (lf 13221798021)) (node (lf 792726454291169416) (lf 9371729701549977747484) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490495625) (lf 7896026217641687826484) (lf 13490495625) (lf 13490495625)) (node (lf 13724936101522781667380) (lf 74773770469384) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 112711552966797) (lf 1135007169977540662) (lf 112711552966797) (lf 112711552966797)) (node (lf 105564995961004) (lf 9371729702649489375262) (lf 105564995961004) (lf 105564995961004)) (node (lf 16309182611) (lf 12885688384) (lf 16309182611) (lf 16309182611)) (node (lf 3522833) (lf 1062946279015677972) (lf 3522833) (lf 3522833))) (node (node (lf 47832447049751) (lf 138549404860512) (lf 47832447049751) (lf 47832447049751)) (node (lf 516147) (lf 819747497601056808) (lf 516147) (lf 516147)) (node (lf 14832803997) (lf 138000521592844) (lf 14832803997) (lf 14832803997)) (node (lf 3244363) (lf 91266444886054) (lf 3244363) (lf 3244363))) (node (node (lf 1368227) (lf 918834384642424848) (lf 1368227) (lf 1368227)) (node (lf 1441187619047702584) (lf 112161729380396) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911015) (lf 138001997414456) (lf 16040911015) (lf 16040911015)) (lf 3473791))) (node (node (node (lf 13355786375) (lf 954857684640227372) (lf 13355786375) (lf 13355786375)) (node (lf 11068532865973856059428) (lf 7527136358968959959068) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 59928820162573) (lf 9371864822732938641460) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056435) (lf 6125057699778824273932) (lf 2056435) (lf 2056435))) (node (node (lf 783713206178758790) (lf 963877535526600768) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 31339638464533) (lf 112160789856286) (lf 31339638464533) (lf 31339638464533)) (node (lf 65426780905495) (lf 117661435084876) (lf 65426780905495) (lf 65426780905495)) (node (lf 3178789) (lf 96767090032662) (lf 3178789) (lf 3178789))) (node (node (lf 3825393673) (lf 1144000075715018768) (lf 3825393673) (lf 3825393673)) (node (lf 1400987) (lf 7822338313941447966760) (lf 1400987) (lf 1400987)) (node (lf 1585320401457348688) (lf 1130512368053829652) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3318163) (lf 1071971072335528016) (lf 3318163) (lf 3318163))) (node (node (lf 99517413499013) (lf 954875276826345488) (lf 99517413499013) (lf 99517413499013)) (node (lf 1728707) (lf 1135001672419639340) (lf 1728707) (lf 1728707)) (node (lf 68726792478765) (lf 1130517868967493702) (lf 68726792478765) (lf 68726792478765)) (lf 105557613084688)))) (node (node (node (node (lf 1138823) (lf 900827138327379996) (lf 1138823) (lf 1138823)) (node (lf 127004935774343) (lf 6346436651858344083484) (lf 127004935774343) (lf 127004935774343)) (node (lf 12027736542807803314182) (lf 9371765740242601426990) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8523735147) (lf 138004682162286) (lf 8523735147) (lf 8523735147))) (node (node (lf 900812293645844612) (lf 1144009973803499566) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 8707709976289488437388) (lf 9372080982320913285148) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707800064226900869260) (lf 900819987475267638) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2089153) (lf 6125057700878335901710) (lf 2089153) (lf 2089153))) (node (node (lf 1220629) (lf 1135019269370642508) (lf 1220629) (lf 1220629)) (node (lf 65424633258007) (lf 6715389554328785485864) (lf 65424633258007) (lf 65424633258007)) (node (lf 778315) (lf 16912449632) (lf 778315) (lf 778315)) (node (lf 3391797) (lf 1071953479344177188) (lf 3391797) (lf 3391797))) (node (node (lf 14832345237) (lf 783720896249823248) (lf 14832345237) (lf 14832345237)) (node (lf 16980091061) (lf 7895990184446622285868) (lf 16980091061) (lf 16980091061)) (node (lf 1990851) (lf 138000521789476) (lf 1990851) (lf 1990851)) (node (lf 3408241) (lf 936856482417868868) (lf 3408241) (lf 3408241)))) (node (node (node (lf 2483200005) (lf 13087522846) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 7822194192156302082076) (lf 57728185999397) (lf 57728185999397)) (node (lf 44535120437257) (lf 138550143057966) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317522337872) (lf 747672308692598792) (lf 202317522337872) (lf 202317522337872))) (node (node (lf 42333143965709) (lf 1135006070465912884) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384938639) (lf 774706003769131038) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027423944) (lf 1144014369366736950) (lf 14027423944) (lf 14027423944)) (node (lf 3383707) (lf 936826795603918862) (lf 3383707) (lf 3383707))) (node (node (lf 954862087519248530) (lf 17047249022) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 35737953558569) (lf 9371729708147047514152) (lf 35737953558569) (lf 35737953558569)) (node (lf 1810525) (lf 138000521560072) (lf 1810525) (lf 1810525)) (node (lf 3547567) (lf 8781587017975575740452) (lf 3547567) (lf 3547567))) (node (node (lf 12953313437) (lf 1135002771930857488) (lf 12953313437) (lf 12953313437)) (node (lf 12953575599) (lf 100067101294636) (lf 12953575599) (lf 12953575599)) (node (lf 129757741613220) (lf 11811618843) (lf 129757741613220) (lf 129757741613220)) (lf 3219847))) (node (node (node (lf 1543577607) (lf 107213658783784) (lf 1543577607) (lf 1543577607)) (node (lf 1400875) (lf 7527082315773431414812) (lf 1400875) (lf 1400875)) (node (lf 7181279307) (lf 7527136372163099492404) (lf 7181279307) (lf 7181279307)) (node (lf 65428660084791) (lf 7674728314962298044424) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 918828892453707914) (lf 1144021519950659638) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 3691421747) (lf 7896017198347805163550) (lf 3691421747) (lf 3691421747)) (node (lf 64327135158293) (lf 9371900858127027437632) (lf 64327135158293) (lf 64327135158293)) (node (lf 3375389) (lf 7674737328758622568468) (lf 3375389) (lf 3375389))) (node (node (lf 100615985488007) (lf 1144052852273938499) (lf 100615985488007) (lf 100615985488007)) (node (lf 417835) (lf 7527136365566029725736) (lf 417835) (lf 417835)) (node (lf 1135028616360984732) (lf 1130533258238197772) (lf 1135028616360984732) (lf 1135028616360984732)) (node (lf 3539277) (lf 108863462883384) (lf 3539277) (lf 3539277))) (node (node (lf 29140078370853) (lf 1144014369366392848) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953575601) (lf 9371864818334892130348) (lf 12953575601) (lf 12953575601)) (node (lf 13282128667113555558440) (lf 138004682096696) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 107212852920336))) (node (node (node (lf 11208417415) (lf 1135014320024813612) (lf 11208417415) (lf 11208417415)) (node (lf 97318390292621) (lf 112160655638556) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344237589254090412032012) (lf 139650057355316) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 14020088513050675347516) (lf 7305649320498383061004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 95668115988614) (lf 1135012667535679552) (lf 95668115988614) (lf 95668115988614)) (node (lf 93089501971846011145191444) (lf 9298077834343338311710) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14430134423) (lf 954875277631717452) (lf 14430134423) (lf 14430134423)) (node (lf 3309861) (lf 936831191234314262) (lf 3309861) (lf 3309861))) (node (node (lf 153935386165268) (lf 864777994168942608) (lf 153935386165268) (lf 153935386165268)) (node (lf 4362575925) (lf 11275075624) (lf 4362575925) (lf 4362575925)) (node (lf 193520556818512) (lf 1130534358286712852) (lf 193520556818512) (lf 193520556818512)) (node (lf 3473761) (lf 130853695766632) (lf 3473761) (lf 3473761))) (node (node (lf 6641602578041397330052) (lf 14362001424) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 46734412128261) (lf 7379508373079091216430) (lf 46734412128261) (lf 46734412128261)) (node (lf 7315497005) (lf 138001997791302) (lf 7315497005) (lf 7315497005)) (lf 548880)))) (node (node (node (node (lf 1204363) (lf 954848888547205148) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447522) (lf 7379454319987958022172) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 963880284776317062) (lf 109962840309806) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 140203773452463) (lf 792714907404632072) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1138699) (lf 864790095440904244) (lf 1138699) (lf 1138699)) (node (lf 11142328850567594852390) (lf 7527028273677414498334) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1712209) (lf 9298077847537477845046) (lf 1712209) (lf 1712209)) (node (lf 3187075) (lf 7305649321597894688782) (lf 3187075) (lf 3187075))) (node (node (lf 5704491029) (lf 14227767363) (lf 5704491029) (lf 5704491029)) (node (lf 93696104703966975552176150) (lf 94569274638376) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1827037) (lf 1144030862041153620) (lf 1827037) (lf 1827037)) (node (lf 3424567) (lf 90166933258276) (lf 3424567) (lf 3424567))) (node (node (lf 8117414155484147122316) (lf 918828887084204048) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1564735) (lf 6715425585324827770924) (lf 1564735) (lf 1564735)) (node (lf 7852597349) (lf 1130517866685792292) (lf 7852597349) (lf 7852597349)) (node (lf 3178869) (lf 8707800060372300988486) (lf 3178869) (lf 3178869)))) (node (node (node (lf 10000343173) (lf 1144001175226966046) (lf 10000343173) (lf 10000343173)) (node (lf 10920940896786378440712) (lf 9371720694350722990108) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 12101532530700077006856) (lf 963865984212058158) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16309182643) (lf 936845488643768328) (lf 16309182643) (lf 16309182643))) (node (node (lf 81000834017446539126980612) (lf 864791194952532022) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8781505959783715651726) (lf 6715398556030482104350) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 1728595) (lf 112163071557696) (lf 1728595) (lf 1728595)) (node (lf 3326217) (lf 792723704303091732) (lf 3326217) (lf 3326217))) (node (node (lf 2080563219) (lf 1135023662652096579) (lf 2080563219) (lf 2080563219)) (node (lf 3825639465) (lf 98967321215016) (lf 3825639465) (lf 3825639465)) (node (lf 6510321693) (lf 891787497707888648) (lf 6510321693) (lf 6510321693)) (node (lf 3293509) (lf 90167738957860) (lf 3293509) (lf 3293509))) (node (node (lf 12886196380) (lf 900818886352863248) (lf 12886196380) (lf 12886196380)) (node (lf 12819292319) (lf 9297978762848117375020) (lf 12819292319) (lf 12819292319)) (node (lf 7047274567) (lf 138001998282822) (lf 7047274567) (lf 7047274567)) (lf 3441021))) (node (node (node (lf 2617368583) (lf 783720896249823267) (lf 2617368583) (lf 2617368583)) (node (lf 11611234443) (lf 9371756723147742019612) (lf 11611234443) (lf 11611234443)) (node (lf 13758980235) (lf 9298023803242437673012) (lf 13758980235) (lf 13758980235)) (node (lf 13798732086116386258998) (lf 936823496263729160) (lf 13798732086116386258998) (lf 13798732086116386258998))) (node (node (lf 17043571204103) (lf 12885426211) (lf 17043571204103) (lf 17043571204103)) (node (lf 12282388627) (lf 7527091324072197799966) (lf 12282388627) (lf 12282388627)) (node (lf 12544308438262509879316) (lf 9372081002112122585152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3490077) (lf 6125057705276382412822) (lf 3490077) (lf 3490077))) (node (node (lf 819742003734659206) (lf 774704900767711248) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548459) (lf 7527172394363048755240) (lf 1548459) (lf 1548459)) (node (lf 6510338079) (lf 137998239596558) (lf 6510338079) (lf 6510338079)) (node (lf 3359063) (lf 130853695766584) (lf 3359063) (lf 3359063))) (node (node (lf 88255274378863047984037892) (lf 1135012667535654928) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1581233) (lf 139649520484396) (lf 1581233) (lf 1581233)) (node (lf 15906726059) (lf 1130512371275055172) (lf 15906726059) (lf 15906726059)) (lf 95668450738192))) (node (node (node (lf 1122313) (lf 819750800632234030) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 116558702215196) (lf 103915728511141) (lf 103915728511141)) (node (lf 114912724082885) (lf 9298122882434240004148) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484317) (lf 96766418944012) (lf 16980484317) (lf 16980484317))) (node (node (lf 44531361882121) (lf 1144021520621748288) (lf 44531361882121) (lf 44531361882121)) (node (lf 846776247694688404) (lf 138549069316126) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 999917328870719638) (lf 9298122895628379537484) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260711) (lf 747687701855387684) (lf 3260711) (lf 3260711))) (node (node (lf 253979) (lf 1134993975837704208) (lf 253979) (lf 253979)) (node (lf 4094074925) (lf 9298113868637915480104) (lf 4094074925) (lf 4094074925)) (node (lf 106994141370981130044981282) (lf 138000521674774) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162467) (lf 891820483057057848) (lf 3162467) (lf 3162467))) (node (node (lf 8412526040113556504708) (lf 1135023662652096528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 97926681115943859833552900) (lf 7896017207143898185774) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 130307900154029) (lf 1130534362313244752) (lf 130307900154029) (lf 130307900154029)) (lf 6442999824))))) (node (node (node (node (node (lf 548875) (lf 139651063988240) (lf 548875) (lf 548875)) (node (lf 88859811120682653817520134) (lf 6641539521041959993372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 117111747289221) (lf 7379517380278345973806) (lf 117111747289221) (lf 117111747289221)) (node (lf 1135037413930598604) (lf 16845275240) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 40134926016521) (lf 11677491246) (lf 40134926016521) (lf 40134926016521)) (node (lf 130304812884133) (lf 9298113862040845713436) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323589) (lf 7527136373262611120182) (lf 130306155323589) (lf 130306155323589)) (node (lf 14093884496544902398014) (lf 8707800028486463782924) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 82814444134824463330082835) (lf 13690830915) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103366241058964) (lf 963857188119035934) (lf 103366241058964) (lf 103366241058964)) (node (lf 14363033800) (lf 117661971955796) (lf 14363033800) (lf 14363033800)) (node (lf 3391789) (lf 8707610890496253411364) (lf 3391789) (lf 3391789))) (node (node (lf 1269899) (lf 864783491727163408) (lf 1269899) (lf 1269899)) (node (lf 8389107741) (lf 1144006672785342504) (lf 8389107741) (lf 8389107741)) (node (lf 1876131) (lf 137998776467478) (lf 1876131) (lf 1876131)) (node (lf 3342691) (lf 114356994572344) (lf 3342691) (lf 3342691)))) (node (node (node (lf 1089541) (lf 1135014318951071772) (lf 1089541) (lf 1089541)) (node (lf 31338833174565) (lf 9371702679952213475356) (lf 31338833174565) (lf 31338833174565)) (node (lf 44535120453701) (lf 7896125293534955274286) (lf 44535120453701) (lf 44535120453701)) (node (lf 139654017630382) (lf 675614718815289352) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 11476787339) (lf 12080144436) (lf 11476787339) (lf 11476787339)) (node (lf 131403519221931) (lf 6641602572536254922782) (lf 131403519221931) (lf 131403519221931)) (node (lf 53331750395921) (lf 139650191573046) (lf 53331750395921) (lf 53331750395921)) (node (lf 3326211) (lf 96766553161742) (lf 3326211) (lf 3326211))) (node (node (lf 117110136283283) (lf 786499) (lf 117110136283283) (lf 117110136283283)) (node (lf 104465887019174) (lf 6641611585233067819048) (lf 104465887019174) (lf 104465887019174)) (node (lf 1827019) (lf 1144052852273938528) (lf 1827019) (lf 1827019)) (node (lf 3350935) (lf 882795693897973796) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613777399822) (lf 810743593928343568) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4228309039) (lf 7822230229749414133804) (lf 4228309039) (lf 4228309039)) (node (lf 7315693605) (lf 1130512369261789222) (lf 7315693605) (lf 7315693605)) (node (lf 3162487) (lf 1062963869054238800) (lf 3162487) (lf 3162487)))) (node (node (node (lf 13221601413) (lf 878301994170105896) (lf 13221601413) (lf 13221601413)) (node (lf 97318121808009) (lf 7895990175650529263644) (lf 97318121808009) (lf 97318121808009)) (node (lf 114912455614601) (lf 9372080992216517935150) (lf 114912455614601) (lf 114912455614601)) (node (lf 68727329300533) (lf 882780298319167496) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 95118293049477) (lf 12214362166) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751783081) (lf 7895990176750040891422) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295916691) (lf 9371864829330008408128) (lf 14295916691) (lf 14295916691)) (node (lf 3408145) (lf 738671709728833556) (lf 3408145) (lf 3408145))) (node (node (lf 3691175943) (lf 117660831187030) (lf 3691175943) (lf 3691175943)) (node (lf 499755) (lf 7527091329569755938856) (lf 499755) (lf 499755)) (node (lf 8389369885) (lf 1130534357481406472) (lf 8389369885) (lf 8389369885)) (node (lf 3293511) (lf 936845490657034278) (lf 3293511) (lf 3293511))) (node (node (lf 352291) (lf 1144013269854748688) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 9298023798844391161900) (lf 1581121) (lf 1581121)) (node (lf 7986798631) (lf 16845766772) (lf 7986798631) (lf 7986798631)) (lf 3383707))) (node (node (node (lf 9597689991) (lf 11544059948) (lf 9597689991) (lf 9597689991)) (node (lf 1417261) (lf 819740900531290140) (lf 1417261) (lf 1417261)) (node (lf 59928551710733) (lf 7822338320538517733428) (lf 59928551710733) (lf 59928551710733)) (node (lf 1040507) (lf 792711609138135052) (lf 1040507) (lf 1040507))) (node (node (lf 9961448981879698046982) (lf 954868679756505152) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 31339638579237) (lf 7822284265248361283614) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 139651399532616) (lf 121510330671253) (lf 121510330671253)) (node (lf 3473695) (lf 7674584207470803320854) (lf 3473695) (lf 3473695))) (node (node (lf 7896026205551422750854) (lf 10469212176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1466539) (lf 9298059825442386935848) (lf 1466539) (lf 1466539)) (node (lf 14967038111) (lf 138000521658388) (lf 14967038111) (lf 14967038111)) (node (lf 3359067) (lf 1062958375522631750) (lf 3359067) (lf 3359067))) (node (node (lf 99517145063557) (lf 1135017065582231568) (lf 99517145063557) (lf 99517145063557)) (node (lf 1614019) (lf 963864884700430380) (lf 1614019) (lf 1614019)) (node (lf 8389501035) (lf 1130534361507938372) (lf 8389501035) (lf 8389501035)) (lf 107214597963792)))) (node (node (node (node (lf 1204357) (lf 864776894858919964) (lf 1204357) (lf 1204357)) (node (lf 127005338443943) (lf 711654509474201628) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412670170696942895236) (lf 7896026214343152943150) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9298226494919463764140) (lf 129752774918252) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 110512261111941) (lf 963877534318641198) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707655931444491223180) (lf 9371909845535072895004) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130305886822541) (lf 9371810780636921724982) (lf 130305886822541) (lf 130305886822541)) (node (lf 1148555359906676926) (lf 7674512145478718750734) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12013723795) (lf 963882483530252364) (lf 12013723795) (lf 12013723795)) (node (lf 65424767508503) (lf 1144001175227203614) (lf 65424767508503) (lf 65424767508503)) (node (lf 1007709) (lf 14362083414) (lf 1007709) (lf 1007709)) (node (lf 3408175) (lf 936845490522816548) (lf 3408175) (lf 3408175))) (node (node (lf 10478164998020038606868) (lf 954855485616750608) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 16980123837) (lf 7527055302971760164908) (lf 16980123837) (lf 16980123837)) (node (lf 1990891) (lf 137998776582166) (lf 1990891) (lf 1990891)) (node (lf 3342697) (lf 891820485338775620) (lf 3342697) (lf 3342697)))) (node (node (node (lf 1409392645) (lf 864780749256523806) (lf 1409392645) (lf 1409392645)) (node (lf 57728185999399) (lf 7084324429206577840156) (lf 57728185999399) (lf 57728185999399)) (node (lf 44535120453641) (lf 116559910174766) (lf 44535120453641) (lf 44535120453641)) (node (lf 7449944145) (lf 7674584199774221926408) (lf 7449944145) (lf 7449944145))) (node (node (lf 1155085) (lf 98966986031156) (lf 1155085) (lf 1155085)) (node (lf 96218744414351) (lf 94568603549726) (lf 96218744414351) (lf 96218744414351)) (node (lf 5436416017) (lf 9298122883533751631926) (lf 5436416017) (lf 5436416017)) (node (lf 3482023) (lf 1071953477867782158) (lf 3482023) (lf 3482023))) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (node (lf 855784546461073558) (lf 7895990182247599030312) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 2056403) (lf 1130484879457419272) (lf 2056403) (lf 2056403)) (node (lf 3473729) (lf 8781541981979301953572) (lf 3473729) (lf 3473729))) (node (node (lf 12819095695) (lf 918829986595848208) (lf 12819095695) (lf 12819095695)) (node (lf 8523341871) (lf 9371756731943835041836) (lf 8523341871) (lf 8523341871)) (node (lf 15906676933) (lf 1130534359494672422) (lf 15906676933) (lf 15906676933)) (node (lf 3342711) (lf 129750291873900) (lf 3342711) (lf 3342711)))) (node (node (node (lf 7231862348606289805445) (lf 11275624488) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 92919873962120) (lf 6715425576528734748700) (lf 92919873962120) (lf 92919873962120)) (node (lf 14027399305) (lf 819754094670823476) (lf 14027399305) (lf 14027399305)) (node (lf 13724904574675183108148) (lf 1062924286098341896) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 774704907278172292) (lf 1135014320695902262) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105564995961000) (lf 6715425577628246376478) (lf 105564995961000) (lf 105564995961000)) (node (lf 8929188018558074372242) (lf 138551351017536) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 3522835) (lf 1071953478270435348) (lf 3522835) (lf 3522835))) (node (node (lf 100615985488019) (lf 138546787385411) (lf 100615985488019) (lf 100615985488019)) (node (lf 516139) (lf 9297978760649094119464) (lf 516139) (lf 516139)) (node (lf 16980353229) (lf 1130512367516958732) (lf 16980353229) (lf 16980353229)) (node (lf 3391821) (lf 7674737338654227218470) (lf 3391821) (lf 3391821))) (node (node (lf 1400995) (lf 12214255632) (lf 1400995) (lf 1400995)) (node (lf 175926223028284) (lf 7896125292435443646508) (lf 175926223028284) (lf 175926223028284)) (node (lf 15503777959) (lf 138002668585016) (lf 15503777959) (lf 15503777959)) (lf 3506559))) (node (node (node (lf 10134610055) (lf 954870334929666092) (lf 10134610055) (lf 10134610055)) (node (lf 11068532857727317475340) (lf 7822284264148849655836) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59929625468997) (lf 117659824472116) (lf 59929625468997) (lf 59929625468997)) (node (lf 2056427) (lf 792723703766220812) (lf 2056427) (lf 2056427))) (node (node (lf 86871016292486) (lf 105564055797824) (lf 86871016292486) (lf 86871016292486)) (node (lf 64325255864357) (lf 7822338308443889827870) (lf 64325255864357) (lf 64325255864357)) (node (lf 12617996332616565440534) (lf 13690994764) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3195173) (lf 936845489583292438) (lf 3195173) (lf 3195173))) (node (node (lf 3825377289) (lf 774706000279355408) (lf 3825377289) (lf 3825377289)) (node (lf 2056363) (lf 918826689403387944) (lf 2056363) (lf 2056363)) (node (lf 1585320401457348688) (lf 1130517865612050452) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375457) (lf 114361021399120) (lf 3375457) (lf 3375457))) (node (node (lf 125906229502117) (lf 1135019264605519888) (lf 125906229502117) (lf 125906229502117)) (node (lf 1613893) (lf 1144008871808598060) (lf 1613893) (lf 1613893)) (node (lf 8389501029) (lf 138001997692998) (lf 8389501029) (lf 8389501029)) (lf 109964249595920)))) (node (node (node (node (lf 1204359) (lf 10940022812) (lf 1204359) (lf 1204359)) (node (lf 100617059360903) (lf 6420223628153316507676) (lf 100617059360903) (lf 100617059360903)) (node (lf 98531217821732469624815622) (lf 7527136368864564609070) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523735143) (lf 16845291636) (lf 8523735143) (lf 8523735143))) (node (node (lf 900812293645844612) (lf 1144021519413788718) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1433647) (lf 6346436652957855711262) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132620) (lf 9298059833138968330294) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2072769) (lf 792723703900438542) (lf 2072769) (lf 2072769))) (node (node (lf 46732801122323) (lf 1144026463994478627) (lf 46732801122323) (lf 46732801122323)) (node (lf 65424633159703) (lf 7084324435803647606824) (lf 65424633159703) (lf 65424633159703)) (node (lf 1007711) (lf 17046683744) (lf 1007711) (lf 1007711)) (node (lf 3424565) (lf 882795691481956388) (lf 3424565) (lf 3424565))) (node (node (lf 12684861581) (lf 810742494416699408) (lf 12684861581) (lf 12684861581)) (node (lf 12684992669) (lf 783720899605282860) (lf 12684992669) (lf 12684992669)) (node (lf 8929278100447367282850) (lf 137999715598372) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457393) (lf 936856482552086596) (lf 3457393) (lf 3457393)))) (node (node (node (lf 4630683653) (lf 963857187447791646) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 7895981168451274506268) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 139649654702126) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317388120144) (lf 747672311913824264) (lf 202317388120144) (lf 202317388120144))) (node (node (lf 42334217707533) (lf 1144013272338382900) (lf 42334217707533) (lf 42334217707533)) (node (lf 7010555477762724118670) (lf 9297933719155262193694) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1712332) (lf 9372080996614564446262) (lf 1712332) (lf 1712332)) (node (lf 3178761) (lf 1062927585304739854) (lf 3178761) (lf 3178761))) (node (node (lf 954862087049461892) (lf 116559172075604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543159) (lf 7084360464600666636328) (lf 4362543159) (lf 4362543159)) (node (lf 6510321749) (lf 137997836550152) (lf 6510321749) (lf 6510321749)) (node (lf 3178821) (lf 936838890231824420) (lf 3178821) (lf 3178821))) (node (node (lf 12886196380) (lf 1144009971319816208) (lf 12886196380) (lf 12886196380)) (node (lf 12953575583) (lf 7822239236948668891180) (lf 12953575583) (lf 12953575583)) (node (lf 1892455) (lf 11812167736) (lf 1892455) (lf 1892455)) (lf 3375485))) (node (node (node (lf 2617319431) (lf 1134999476013858856) (lf 2617319431) (lf 2617319431)) (node (lf 3154485291) (lf 98966515908636) (lf 3154485291) (lf 3154485291)) (node (lf 5167996939) (lf 105565196386356) (lf 5167996939) (lf 5167996939)) (node (lf 69826975031351) (lf 882780300735184904) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 918828892453707908) (lf 900825483422752832) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12282405043) (lf 810734800788160542) (lf 12282405043) (lf 12282405043)) (node (lf 64327135043605) (lf 963875879816708160) (lf 64327135043605) (lf 64327135043605)) (node (lf 3391773) (lf 936830093333495828) (lf 3391773) (lf 3391773))) (node (node (lf 118208171532423) (lf 1144052856904466556) (lf 118208171532423) (lf 118208171532423)) (node (lf 94905178124558540946620442) (lf 105564391079976) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1826911) (lf 137998105477132) (lf 1826911) (lf 1826911)) (node (lf 3277139) (lf 114361021104184) (lf 3277139) (lf 3277139))) (node (node (lf 29140078338053) (lf 918839882200645648) (lf 29140078338053) (lf 29140078338053)) (node (lf 1581247) (lf 117659287601196) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 16845275192) (lf 7449976939) (lf 7449976939)) (lf 86865915133968))) (node (node (node (lf 13355901063) (lf 1144008874291871788) (lf 13355901063) (lf 13355901063)) (node (lf 130304007577771) (lf 7896125283639350624284) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827885064449117683724) (lf 954862083492184116) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 14020088513050675216444) (lf 7674584201973245181964) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 9346855575561) (lf 1135014321366990912) (lf 9346855575561) (lf 9346855575561)) (node (lf 93091568025198314593337364) (lf 9371864810638310735902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14967038151) (lf 9298113888429124780108) (lf 14967038151) (lf 14967038151)) (node (lf 3326245) (lf 8781587010278994346006) (lf 3326245) (lf 3326245))) (node (node (lf 153935386165256) (lf 918821190502694928) (lf 153935386165256) (lf 153935386165256)) (node (lf 4362575917) (lf 138549740404776) (lf 4362575917) (lf 4362575917)) (node (lf 193520556802128) (lf 137998642348052) (lf 193520556802128) (lf 193520556802128)) (node (lf 3490145) (lf 1071986465498316908) (lf 3490145) (lf 3490145))) (node (node (lf 8412526040113757855906) (lf 786448) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943860034904130) (lf 7527082325669036064814) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68726792233005) (lf 138001997807686) (lf 68726792233005) (lf 68726792233005)) (lf 1597456)))) (node (node (node (node (lf 1335435) (lf 954870333855924252) (lf 1335435) (lf 1335435)) (node (lf 8486285992611741450374) (lf 92369446043676) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1035937878814244998) (lf 900815589428756526) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 139654017663206) (lf 7674512142180183867400) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 1006739467) (lf 864790088998453300) (lf 1006739467) (lf 1006739467)) (node (lf 11142328842320922066958) (lf 756691605259616286) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 53331750395977) (lf 9371864823832450269238) (lf 53331750395977) (lf 53331750395977)) (node (lf 3195139) (lf 7674584203072756809742) (lf 3195139) (lf 3195139))) (node (node (lf 5704687637) (lf 14228676692) (lf 5704687637) (lf 5704687637)) (node (lf 93696104730989123407757334) (lf 7895981175048344272936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1810643) (lf 9372081013107238862932) (lf 1810643) (lf 1810643)) (node (lf 3277113) (lf 1062939679261130788) (lf 3277113) (lf 3277113))) (node (node (lf 1302559) (lf 11543085072) (lf 1302559) (lf 1302559)) (node (lf 4362592311) (lf 7084360466799689891884) (lf 4362592311) (lf 4362592311)) (node (lf 7047258181) (lf 137999716089892) (lf 7047258181) (lf 7047258181)) (node (lf 3228021) (lf 1062958371630317638) (lf 3228021) (lf 3228021)))) (node (node (node (lf 11074084997) (lf 774711497837576227) (lf 11074084997) (lf 11074084997)) (node (lf 10920940896786378424328) (lf 6641611578635998052380) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 114912455614661) (lf 9298122879135705120814) (lf 114912455614661) (lf 114912455614661)) (node (lf 137455262646450) (lf 96766150901768) (lf 137455262646450) (lf 137455262646450))) (node (node (lf 81000834017453136196747268) (lf 864791188510081078) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715618958) (lf 7084333437505344225310) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 5839167571) (lf 7822338327135587500096) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 738671706507608084) (lf 3195149) (lf 3195149))) (node (node (lf 3691175955) (lf 1135023667417153620) (lf 3691175955) (lf 3691175955)) (node (lf 4362543145) (lf 810740298346299432) (lf 4362543145) (lf 4362543145)) (node (lf 8389369941) (lf 1130512367248523272) (lf 8389369941) (lf 8389369941)) (node (lf 3342661) (lf 90167873175588) (lf 3342661) (lf 3342661))) (node (node (lf 1573022) (lf 918833285130780688) (lf 1573022) (lf 1573022)) (node (lf 17114325175) (lf 9371765739143089799212) (lf 17114325175) (lf 17114325175)) (node (lf 7047274535) (lf 138002669371472) (lf 7047274535) (lf 7047274535)) (lf 3473789))) (node (node (node (lf 4764852231) (lf 810742495423397932) (lf 4764852231) (lf 4764852231)) (node (lf 15772000427) (lf 7379517370382741323804) (lf 15772000427) (lf 15772000427)) (node (lf 15772246155) (lf 9371810779537410097204) (lf 15772246155) (lf 15772246155)) (node (lf 13798700558169410289718) (lf 936823497069035528) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 25840603766799) (lf 12886237248) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 819742000042917918) (lf 16308953267) (lf 16308953267)) (node (lf 14295916693) (lf 112163608428616) (lf 14295916693) (lf 14295916693)) (node (lf 3522845) (lf 792723704437309462) (lf 3522845) (lf 3522845))) (node (node (lf 963857191810515078) (lf 783712100156669968) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 2056381) (lf 109962437656616) (lf 2056381) (lf 2056381)) (node (lf 8523604055) (lf 1130533258372415502) (lf 8523604055) (lf 8523604055)) (node (lf 3408215) (lf 11812126776) (lf 3408215) (lf 3408215))) (node (node (lf 88255274414891845003001860) (lf 1144019866924613648) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 565315) (lf 7896161321232462676012) (lf 565315) (lf 565315)) (node (lf 16040943819) (lf 936856485035114564) (lf 16040943819) (lf 16040943819)) (lf 107214061027344))) (node (node (node (lf 1140924423) (lf 864786796906020910) (lf 1140924423) (lf 1140924423)) (node (lf 97318390243469) (lf 117658213859356) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323595) (lf 9371909858729212428340) (lf 130306155323595) (lf 130306155323595)) (node (lf 1139548160517701820) (lf 936845488912203788) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1225023080250851340) (lf 918844288233209928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 103366241173668) (lf 139648580960286) (lf 103366241173668) (lf 103366241173668)) (node (lf 14430150857) (lf 9371909871923351961676) (lf 14430150857) (lf 14430150857)) (node (lf 3309863) (lf 7231871364596804927524) (lf 3309863) (lf 3309863))) (node (node (lf 221203) (lf 1144001175226662928) (lf 221203) (lf 221203)) (node (lf 4094074909) (lf 963862685677174824) (lf 4094074909) (lf 4094074909)) (node (lf 1892581) (lf 137998776074262) (lf 1892581) (lf 1892581)) (node (lf 3195235) (lf 936856480001851448) (lf 3195235) (lf 3195235))) (node (node (lf 1368103) (lf 1144030862041055248) (lf 1368103) (lf 1368103)) (node (lf 117111747322053) (lf 810743596881182766) (lf 117111747322053) (lf 117111747322053)) (node (lf 139104127590605) (lf 138002668879952) (lf 139104127590605) (lf 139104127590605)) (lf 13087014928))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 878294296783290396) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952352403462) (lf 6715326497336932417564) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167502018) (lf 7527091332868290822190) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1135037413930598572) (lf 16845291624) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 4899282953) (lf 13087653934) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 9371900838335818137628) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 105565330604086) (lf 114912724033677) (lf 114912724033677)) (node (lf 14093884496544365527102) (lf 936825696092291084) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10134659219) (lf 13691805772) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9298122870339612098590) (lf 1499191) (lf 1499191)) (node (lf 778333) (lf 14227865684) (lf 778333) (lf 778333)) (node (lf 3457325) (lf 96768029556772) (lf 3457325) (lf 3457325))) (node (node (lf 1286173) (lf 900812289282998288) (lf 1286173) (lf 1286173)) (node (lf 12953559221) (lf 9372080988917983051816) (lf 12953559221) (lf 12953559221)) (node (lf 1925351) (lf 1130533258909286422) (lf 1925351) (lf 1925351)) (node (lf 3178857) (lf 114357128790072) (lf 3178857) (lf 3178857)))) (node (node (node (lf 872488965) (lf 1144021518205829148) (lf 872488965) (lf 872488965)) (node (lf 22542605918217) (lf 6420241642551826022428) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 918829987938271278) (lf 57729259987013) (lf 57729259987013)) (node (lf 1144045712696983726) (lf 6125057697579801018376) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 13624270987) (lf 954862087988478004) (lf 13624270987) (lf 13624270987)) (node (lf 97318524477583) (lf 6715389548831227346974) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 954863183003811894) (lf 5436448785) (lf 5436448785)) (node (lf 3350935) (lf 936845489046421518) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626117) (lf 1597536) (lf 99516339626117) (lf 99516339626117)) (node (lf 104465887019158) (lf 6715398561528040243240) (lf 104465887019158) (lf 104465887019158)) (node (lf 2056415) (lf 138002668584987) (lf 2056415) (lf 2056415)) (node (lf 3375425) (lf 882795694837497892) (lf 3375425) (lf 3375425))) (node (node (lf 10671546511) (lf 819750793317302288) (lf 10671546511) (lf 10671546511)) (node (lf 4228309023) (lf 7896017206044386557996) (lf 4228309023) (lf 4228309023)) (node (lf 7852564549) (lf 1130517866820010022) (lf 7852564549) (lf 7852564549)) (node (lf 3211639) (lf 1062963869188456528) (lf 3211639) (lf 3211639)))) (node (node (node (lf 11074183301) (lf 900812289282998307) (lf 11074183301) (lf 11074183301)) (node (lf 792726454291169416) (lf 783712103512260636) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13490512009) (lf 7527091336166825705524) (lf 13490512009) (lf 13490512009)) (node (lf 68727329169461) (lf 891787497708126216) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 112710479093893) (lf 954863182198366262) (lf 112710479093893) (lf 112710479093893)) (node (lf 106114751766697) (lf 783713203023888414) (lf 106114751766697) (lf 106114751766697)) (node (lf 16309215443) (lf 116561118134336) (lf 16309215443) (lf 16309215443)) (node (lf 3457297) (lf 96766955814932) (lf 3457297) (lf 3457297))) (node (node (lf 5838921751) (lf 1135024766928781398) (lf 5838921751) (lf 5838921751)) (node (lf 499739) (lf 100066832859176) (lf 499739) (lf 499739)) (node (lf 14832804045) (lf 137997837041672) (lf 14832804045) (lf 14832804045)) (node (lf 3342663) (lf 96768164167718) (lf 3342663) (lf 3342663))) (node (node (lf 417827) (lf 864791188308672528) (lf 417827) (lf 417827)) (node (lf 1441187619047702584) (lf 9371810775139363586092) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 6912794663) (lf 16845766774) (lf 6912794663) (lf 6912794663)) (lf 3408255))) (node (node (node (lf 10134560903) (lf 11543273516) (lf 10134560903) (lf 10134560903)) (node (lf 59926403915789) (lf 9297978754052024352796) (lf 59926403915789) (lf 59926403915789)) (node (lf 59928820162629) (lf 918833286473154612) (lf 59928820162629) (lf 59928820162629)) (node (lf 2072827) (lf 6051198665889813790732) (lf 2072827) (lf 2072827))) (node (node (lf 96217938911371) (lf 954870336271843392) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 9371810767442782191646) (lf 64324987412517) (lf 64324987412517)) (node (lf 990909030104334484) (lf 954873078608461896) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3490079) (lf 738672809240461334) (lf 3490079) (lf 3490079))) (node (node (lf 1543675913) (lf 954848888546885648) (lf 1543675913) (lf 1543675913)) (node (lf 1466523) (lf 9371846801737359360040) (lf 1466523) (lf 1466523)) (node (lf 17114587295) (lf 137998641856532) (lf 17114587295) (lf 17114587295)) (node (lf 3391835) (lf 114361021300816) (lf 3391835) (lf 3391835))) (node (node (lf 125906229469349) (lf 1144024264971190288) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630403) (lf 9298122878036193493036) (lf 1630403) (lf 1630403)) (node (lf 7315742797) (lf 138001863573572) (lf 7315742797) (lf 7315742797)) (lf 105557411520528)))) (node (node (node (node (lf 1335429) (lf 878307490923020316) (lf 1335429) (lf 1335429)) (node (lf 100616656707719) (lf 9297870667660967264284) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172895966150788) (lf 819750796135940142) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1135037413527748780) (lf 138004547944556) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 92368171745412) (lf 95668451147822) (lf 92368171745412) (lf 92368171745412)) (node (lf 8707709976289488486540) (lf 1134992876326617116) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707854109071898132676) (lf 109963377180726) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2089213) (lf 6051207674188580175886) (lf 2089213) (lf 2089213))) (node (node (lf 14161207443) (lf 112161125564492) (lf 14161207443) (lf 14161207443)) (node (lf 30239992635415) (lf 9372080983420424912926) (lf 30239992635415) (lf 30239992635415)) (node (lf 761883) (lf 138552827412566) (lf 761883) (lf 761883)) (node (lf 3457327) (lf 96768029949988) (lf 3457327) (lf 3457327))) (node (node (lf 10478164998020038606860) (lf 1134999473395925008) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 12685058221) (lf 95669054717996) (lf 12685058221) (lf 12685058221)) (node (lf 1925315) (lf 1130494776941264932) (lf 1925315) (lf 1925315)) (node (lf 3285391) (lf 936856481612562500) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 900806791725080606) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241161) (lf 7527046286976412385308) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 117659421818926) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726417) (lf 738665112659066888) (lf 7315726417) (lf 7315726417))) (node (node (lf 24740152582155) (lf 98962489499700) (lf 24740152582155) (lf 24740152582155)) (node (lf 131403384971431) (lf 7822194193255813709854) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223377) (lf 9371909859828724056118) (lf 6510223377) (lf 6510223377)) (node (lf 3514795) (lf 936826793187803150) (lf 3514795) (lf 3514795))) (node (node (lf 810733704834072708) (lf 17046986878) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35737953558581) (lf 783718700582027304) (lf 35737953558581) (lf 35737953558581)) (node (lf 2056395) (lf 1130485978969063432) (lf 2056395) (lf 2056395)) (node (lf 3506497) (lf 936838889426518052) (lf 3506497) (lf 3506497))) (node (node (lf 14966579343) (lf 11677319184) (lf 14966579343) (lf 14966579343)) (node (lf 8523341855) (lf 7084369473998944649260) (lf 8523341855) (lf 8523341855)) (node (lf 15906676901) (lf 137999850307622) (lf 15906676901) (lf 15906676901)) (lf 3449251))) (node (node (node (lf 1105927) (lf 954870334661230632) (lf 1105927) (lf 1105927)) (node (lf 96768366002312) (lf 7084360458003596869660) (lf 96768366002312) (lf 96768366002312)) (node (lf 936859236700815496) (lf 9297978767246163886132) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13724936101521842143284) (lf 74774709993480) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 918820095354028164) (lf 1144014371850010678) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 105564995944616) (lf 7084360459103108497438) (lf 105564995944616) (lf 105564995944616)) (node (lf 1744981) (lf 139650862661696) (lf 1744981) (lf 1744981)) (node (lf 3424537) (lf 936830091722686484) (lf 3424537) (lf 3424537))) (node (node (lf 118208171532435) (lf 139648916504672) (lf 118208171532435) (lf 118208171532435)) (node (lf 516123) (lf 9371765736944066543656) (lf 516123) (lf 516123)) (node (lf 14832738461) (lf 1130517865075179532) (lf 14832738461) (lf 14832738461)) (node (lf 3457357) (lf 1062940779444273190) (lf 3457357) (lf 3457357))) (node (node (lf 1466531) (lf 954863182198259728) (lf 1466531) (lf 1466531)) (node (lf 175926223028280) (lf 918828888426643500) (lf 175926223028280) (lf 175926223028280)) (node (lf 130857387475110) (lf 16845176888) (lf 130857387475110) (lf 130857387475110)) (lf 3539327))) (node (node (node (lf 11208351879) (lf 94568939520044) (lf 11208351879) (lf 11208351879)) (node (lf 11068532865973856059404) (lf 9298023790048298139676) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 59928551661581) (lf 12080382004) (lf 59928551661581) (lf 59928551661581)) (node (lf 2072701) (lf 738667308461096972) (lf 2072701) (lf 2072701))) (node (node (lf 95667109314694) (lf 105559559266368) (lf 95667109314694) (lf 95667109314694)) (node (lf 64325255864341) (lf 7896125284738862252062) (lf 64325255864341) (lf 64325255864341)) (node (lf 12618104422856248672278) (lf 138552156323916) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227941) (lf 96767090425878) (lf 3227941) (lf 3227941))) (node (node (lf 1261038683465875464) (lf 783713199668314128) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 9224227824150015983770) (lf 9298077839840896450600) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 193520556818524) (lf 137998642249748) (lf 193520556818524) (lf 193520556818524)) (node (lf 3408225) (lf 114361021415504) (lf 3408225) (lf 3408225))) (node (node (lf 125905692565637) (lf 1144026463994478608) (lf 125905692565637) (lf 125905692565637)) (node (lf 46734412161093) (lf 9372080991117006307372) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389501005) (lf 1130533262130511942) (lf 8389501005) (lf 8389501005)) (lf 112163272884240)))) (node (node (node (node (lf 1335431) (lf 10469531676) (lf 1335431) (lf 1335431)) (node (lf 127005875364007) (lf 6641584557038233780252) (lf 127005875364007) (lf 127005875364007)) (node (lf 127008023060679) (lf 105564793733166) (lf 127008023060679) (lf 127008023060679)) (node (lf 8523735087) (lf 792710509358055432) (lf 8523735087) (lf 8523735087))) (node (node (lf 109962438189190) (lf 819754099167117364) (lf 109962438189190) (lf 109962438189190)) (node (lf 61026049777679) (lf 6420223629252828135454) (lf 61026049777679) (lf 61026049777679)) (node (lf 8707854107422429315212) (lf 112162400469046) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17047716032) (lf 738668407972724750) (lf 17047716032) (lf 17047716032))) (node (node (lf 1946329093) (lf 1144026466477916236) (lf 1946329093) (lf 1946329093)) (node (lf 93694038668630720082395158) (lf 7379472340983537303592) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 778267) (lf 139654889193596) (lf 778267) (lf 778267)) (node (lf 3522869) (lf 891802890870915108) (lf 3522869) (lf 3522869))) (node (node (lf 14832345229) (lf 819749693805658128) (lf 14832345229) (lf 14832345229)) (node (lf 16980091053) (lf 9297942734051098345516) (lf 16980091053) (lf 16980091053)) (node (lf 1876069) (lf 1130512369127571492) (lf 1876069) (lf 1876069)) (node (lf 3482023) (lf 1062957272118689860) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 86867861594142) (lf 4630814725) (lf 4630814725)) (node (lf 57728185999369) (lf 774704904257503260) (lf 57728185999369) (lf 57728185999369)) (node (lf 57729796874249) (lf 954858784957300782) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990771) (lf 96766150508552) (lf 1990771) (lf 1990771))) (node (node (lf 42334217805837) (lf 1144013269854871604) (lf 42334217805837) (lf 42334217805837)) (node (lf 8781505959783715651750) (lf 9371720695450234617886) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1712328) (lf 7527172407557188288576) (lf 1712328) (lf 1712328)) (node (lf 3211529) (lf 792716007721582612) (lf 3211529) (lf 3211529))) (node (node (lf 954862087519248516) (lf 116554675683395) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 3825655849) (lf 7379508369780556333096) (lf 3825655849) (lf 3825655849)) (node (lf 6510321741) (lf 882780298318929928) (lf 6510321741) (lf 6510321741)) (node (lf 3195205) (lf 936838890366042148) (lf 3195205) (lf 3195205))) (node (node (lf 1294492) (lf 819754091852234768) (lf 1294492) (lf 1294492)) (node (lf 17114341567) (lf 7896026213243641315372) (lf 17114341567) (lf 17114341567)) (node (lf 7449944167) (lf 16845766712) (lf 7449944167) (lf 7449944167)) (lf 3391869))) (node (node (node (lf 4764803079) (lf 1135014319756378152) (lf 4764803079) (lf 4764803079)) (node (lf 3020251147) (lf 810733701276532764) (lf 3020251147) (lf 3020251147)) (node (lf 12175328511995280900106) (lf 7822284277342989189172) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 65427854778423) (lf 7674737322161552801800) (lf 65427854778423) (lf 65427854778423))) (node (node (lf 1171471) (lf 900827140743299136) (lf 1171471) (lf 1171471)) (node (lf 12148170899) (lf 9297969747952281223198) (lf 12148170899) (lf 12148170899)) (node (lf 12544308438262509879364) (lf 1135012667535917120) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 3440925) (lf 8781587009179482718228) (lf 3440925) (lf 3440925))) (node (node (lf 118209782210711) (lf 711654505045000208) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564861) (lf 864783493874843688) (lf 1564861) (lf 1564861)) (node (lf 6510338135) (lf 138000521609230) (lf 6510338135) (lf 6510338135)) (node (lf 3391829) (lf 11812012088) (lf 3391829) (lf 3391829))) (node (node (lf 55528894341157) (lf 12885426192) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953559217) (lf 11543511084) (lf 12953559217) (lf 12953559217)) (node (lf 16040960235) (lf 16845291576) (lf 16040960235) (lf 16040960235)) (lf 94562496643088))) (node (node (node (lf 13356032135) (lf 1144008871808360492) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 9298077833243826683932) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939109294114947084) (lf 9371900851529957670964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 14020088513050138345532) (lf 738667311682322444) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 44531361898509) (lf 1144019869408149568) (lf 44531361898509) (lf 44531361898509)) (node (lf 99517816152213) (lf 116558836432926) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967038103) (lf 9371900864724097204300) (lf 14967038103) (lf 14967038103)) (node (lf 3162407) (lf 1062931983351250966) (lf 3162407) (lf 3162407))) (node (node (lf 153935386148872) (lf 10603446288) (lf 153935386148872) (lf 153935386148872)) (node (lf 4362575901) (lf 139649252048936) (lf 4362575901) (lf 4362575901)) (node (lf 942181) (lf 137998642364436) (lf 942181) (lf 942181)) (node (lf 3514795) (lf 129754184188012) (lf 3514795) (lf 3514795))) (node (node (lf 8412490009117514285188) (lf 16912449552) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 97926681079912863791333380) (lf 98967723868206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 139104127639757) (lf 138002668781648) (lf 139104127639757) (lf 139104127639757)) (lf 116561319460880)))) (node (node (node (node (lf 1597579) (lf 89620667432988) (lf 1597579) (lf 1597579)) (node (lf 8486322021408760414342) (lf 7822176177757792567324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8486466154191170060422) (lf 9298059828740921819182) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1144045712696983726) (lf 792716006916276232) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9597722763) (lf 900818886352986164) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 9297915704756752678942) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 5436448841) (lf 117659958689846) (lf 5436448841) (lf 5436448841)) (node (lf 3219847) (lf 738668411193950222) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 14362001475) (lf 46732801187861) (lf 46732801187861)) (node (lf 100617327796375) (lf 774711501327269928) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810635) (lf 1135024762163822678) (lf 1810635) (lf 1810635)) (node (lf 3359035) (lf 90167872782372) (lf 3359035) (lf 3359035))) (node (node (lf 10551816850382935736334) (lf 954857684640038928) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4362592303) (lf 7379508371979579588652) (lf 4362592303) (lf 4362592303)) (node (lf 7047258149) (lf 138000521805862) (lf 7047258149) (lf 7047258149)) (node (lf 3277173) (lf 1062963868517335120) (lf 3277173) (lf 3277173)))) (node (node (node (lf 13221568645) (lf 774711505823563816) (lf 13221568645) (lf 13221568645)) (node (lf 97318121824421) (lf 6715398554930970476572) (lf 97318121824421) (lf 97318121824421)) (node (lf 13490512069) (lf 9371909855430677545006) (lf 13490512069) (lf 13490512069)) (node (lf 68727329415253) (lf 1062946278210371592) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 95118293049483) (lf 900819985864613942) (lf 95118293049483) (lf 95118293049483)) (node (lf 8781505959233624260750) (lf 7527055295275178770462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438002440724053245970) (lf 7896125303430559924288) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 3244301) (lf 7231862348601457147924) (lf 3244301) (lf 3244301))) (node (node (lf 2080563207) (lf 1144030862041055267) (lf 2080563207) (lf 2080563207)) (node (lf 11511056563710617616424) (lf 9297969753449839362088) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 6241820701) (lf 1130517864806744072) (lf 6241820701) (lf 6241820701)) (node (lf 3162439) (lf 1062939679932645412) (lf 3162439) (lf 3162439))) (node (node (lf 1573020) (lf 12080021520) (lf 1573020) (lf 1573020)) (node (lf 12819226783) (lf 7527136367765052981292) (lf 12819226783) (lf 12819226783)) (node (lf 7986864231) (lf 16845766760) (lf 7986864231) (lf 7986864231)) (lf 3506557))) (node (node (node (lf 2617434119) (lf 864785697394393132) (lf 2617434119) (lf 2617434119)) (node (lf 11745452171) (lf 7527091322972686172188) (lf 11745452171) (lf 11745452171)) (node (lf 1053954476615417994) (lf 109963242962996) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 13798732086115580952630) (lf 936823497203253256) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 25840603750411) (lf 12885450816) (lf 25840603750411) (lf 25840603750411)) (node (lf 16308920467) (lf 9297978755151535980574) (lf 16308920467) (lf 16308920467)) (node (lf 117112149942421) (lf 918844281589432392) (lf 117112149942421) (lf 117112149942421)) (node (lf 3359007) (lf 738672806019235862) (lf 3359007) (lf 3359007))) (node (node (lf 963870386419851410) (lf 810733698323546128) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1564851) (lf 7822320299542938452008) (lf 1564851) (lf 1564851)) (node (lf 6376054815) (lf 1130485979774369812) (lf 6376054815) (lf 6376054815)) (node (lf 3424599) (lf 936856486444400708) (lf 3424599) (lf 3424599))) (node (node (lf 99517413531813) (lf 918844280247222288) (lf 99517413531813) (lf 99517413531813)) (node (lf 581699) (lf 954857685445673004) (lf 581699) (lf 581699)) (node (lf 16040943787) (lf 1130517868833275972) (lf 16040943787) (lf 16040943787)) (lf 98960543219728))) (node (node (node (lf 1140924421) (lf 918829992434565166) (lf 1140924421) (lf 1140924421)) (node (lf 130304007577765) (lf 10469769244) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 1135006070466150452) (lf 130305886871749) (lf 130305886871749)) (node (lf 2089087) (lf 1062946278478807052) (lf 2089087) (lf 2089087))) (node (node (lf 1225023080250851336) (lf 13422362691) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 103366241173652) (lf 954849988864278558) (lf 103366241173652) (lf 103366241173652)) (node (lf 1761493) (lf 1135019264605683788) (lf 1761493) (lf 1761493)) (node (lf 3326247) (lf 7305658340891777351716) (lf 3326247) (lf 3326247))) (node (node (lf 1286299) (lf 783718697226534928) (lf 1286299) (lf 1286299)) (node (lf 8389107765) (lf 9298122875837170237480) (lf 8389107765) (lf 8389107765)) (node (lf 1925349) (lf 882787994900324374) (lf 1925349) (lf 1925349)) (node (lf 3228003) (lf 114356189265976) (lf 3228003) (lf 3228003))) (node (node (lf 30239724216359) (lf 1144052852273938448) (lf 30239724216359) (lf 30239724216359)) (node (lf 125907840344261) (lf 9297969756748374245422) (lf 125907840344261) (lf 125907840344261)) (node (lf 139104127590573) (lf 138002668896336) (lf 139104127590573) (lf 139104127590573)) (lf 138546787147792))))) (node (node (node (node (node (lf 1106053) (lf 878296495806578716) (lf 1106053) (lf 1106053)) (node (lf 100617059377319) (lf 7526983236581629083676) (lf 100617059377319) (lf 100617059377319)) (node (lf 7822338331541218279556) (lf 100067235512366) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1067481769849749676) (lf 1130534364192292972) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 79791760605864921497911300) (lf 954858789453594670) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 963856088607408156) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510062301325) (lf 864791190456238134) (lf 121510062301325) (lf 121510062301325)) (node (lf 17114718431) (lf 1062926485793112076) (lf 17114718431) (lf 17114718431))) (node (node (lf 12013707411) (lf 954875276826345539) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 9371909846634584522782) (lf 31339772698647) (lf 31339772698647)) (node (lf 761939) (lf 138552693194836) (lf 761939) (lf 761939)) (node (lf 3522861) (lf 882802294994272292) (lf 3522861) (lf 3522861))) (node (node (lf 10478020865789331144716) (lf 918826688060915728) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 12953559213) (lf 6641611587432091074604) (lf 12953559213) (lf 12953559213)) (node (lf 1990887) (lf 1130534358420930582) (lf 1990887) (lf 1990887)) (node (lf 3211625) (lf 129750291808312) (lf 3211625) (lf 3211625)))) (node (node (node (lf 2483101701) (lf 810734798842003486) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241189) (lf 6641602571436743295004) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9298077843139431333934) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449976937) (lf 792723703497785352) (lf 7449976937) (lf 7449976937))) (node (node (lf 13624500363) (lf 954862082686738484) (lf 13624500363) (lf 13624500363)) (node (lf 131403519221927) (lf 7379472335485979164702) (lf 131403519221927) (lf 131403519221927)) (node (lf 6510223433) (lf 9298113876334496874550) (lf 6510223433) (lf 6510223433)) (node (lf 3416479) (lf 96766553554958) (lf 3416479) (lf 3416479))) (node (node (lf 117108525670533) (lf 16912769148) (lf 117108525670533) (lf 117108525670533)) (node (lf 100617260679318) (lf 7084333443002902364200) (lf 100617260679318) (lf 100617260679318)) (node (lf 1826971) (lf 1130480481410842632) (lf 1826971) (lf 1826971)) (node (lf 3408193) (lf 7674737337554715590692) (lf 3408193) (lf 3408193))) (node (node (lf 12819095703) (lf 864786790262095888) (lf 12819095703) (lf 12819095703)) (node (lf 8523341879) (lf 810742497369554988) (lf 8523341879) (lf 8523341879)) (node (lf 7852564517) (lf 137999850209318) (lf 7852564517) (lf 7852564517)) (node (lf 3252619) (lf 129750291808360) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221666949) (lf 918826688060915747) (lf 13221666949) (lf 13221666949)) (node (lf 96768366002340) (lf 9297942725255005323292) (lf 96768366002340) (lf 96768366002340)) (node (lf 14027399365) (lf 100067638165556) (lf 14027399365) (lf 14027399365)) (node (lf 13724936101522781798452) (lf 936823494652919816) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112711552835717) (lf 100066497658934) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318457409704) (lf 9297942726354516951070) (lf 97318457409704) (lf 97318457409704)) (node (lf 14430134419) (lf 117660629778496) (lf 14430134419) (lf 14430134419)) (node (lf 3490065) (lf 936845489449074708) (lf 3490065) (lf 3490065))) (node (node (lf 47832446984211) (lf 1144031961552699459) (lf 47832446984211) (lf 47832446984211)) (node (lf 1007677) (lf 7822239234749645635624) (lf 1007677) (lf 1007677)) (node (lf 16980353237) (lf 137997837058056) (lf 16980353237) (lf 16980353237)) (node (lf 3457353) (lf 1062946280223637542) (lf 3457353) (lf 3457353))) (node (node (lf 1351843) (lf 900819985864507408) (lf 1351843) (lf 1351843)) (node (lf 1441187619047702584) (lf 900814489917128748) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 138001863180344) (lf 16040911047) (lf 16040911047)) (lf 3441023))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 11068316684945203691532) (lf 9371765730346996776988) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 44535388872717) (lf 9298077846437966217268) (lf 44535388872717) (lf 44535388872717)) (node (lf 2089211) (lf 792716007184711692) (lf 2089211) (lf 2089211))) (node (node (lf 96217938911367) (lf 963875879145463872) (lf 96217938911367) (lf 96217938911367)) (node (lf 33538930286629) (lf 900806793335734302) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 116561923440716) (lf 1761367) (lf 1761367)) (node (lf 3522847) (lf 738672810179985430) (lf 3522847) (lf 3522847))) (node (node (lf 3825393685) (lf 1134992876326060048) (lf 3825393685) (lf 3825393685)) (node (lf 2056371) (lf 112161460944936) (lf 2056371) (lf 2056371)) (node (lf 139652943757470) (lf 882786895388696596) (lf 139652943757470) (lf 139652943757470)) (node (lf 3440987) (lf 1062963873080770640) (lf 3440987) (lf 3440987))) (node (node (lf 125905424130181) (lf 13690830864) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 9371909854331165917228) (lf 1663171) (lf 1663171)) (node (lf 68726792478797) (lf 138001863589956) (lf 68726792478797) (lf 68726792478797)) (lf 105564055535632)))) (node (node (node (node (lf 1597573) (lf 900805692213452828) (lf 1597573) (lf 1597573)) (node (lf 127005875314855) (lf 9371657643955939688476) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 9297978763947629002798) (lf 1630279) (lf 1630279)) (node (lf 1957999) (lf 138004682145902) (lf 1957999) (lf 1957999))) (node (node (lf 109960357789828) (lf 1135014320159031342) (lf 109960357789828) (lf 109960357789828)) (node (lf 8707709974640019669132) (lf 1144000075715575836) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8117504253868195217548) (lf 7896107283534492270646) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114833089) (lf 792716007318929422) (lf 17114833089) (lf 17114833089))) (node (node (lf 7748434236364146507923) (lf 112163273048140) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633258023) (lf 6641602578033813061672) (lf 65424633258023) (lf 65424633258023)) (node (lf 778323) (lf 139652339056726) (lf 778323) (lf 778323)) (node (lf 3506479) (lf 1062946280089419812) (lf 3506479) (lf 3506479))) (node (node (lf 10537312397) (lf 1144006672784883728) (lf 10537312397) (lf 10537312397)) (node (lf 12685058205) (lf 7822203208151649861676) (lf 12685058205) (lf 12685058205)) (node (lf 1925283) (lf 96768030367780) (lf 1925283) (lf 1925283)) (node (lf 3375473) (lf 8707800059272789360708) (lf 3375473) (lf 3375473)))) (node (node (node (lf 4630618117) (lf 10603749406) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 94568469331996) (lf 31338833158153) (lf 31338833158153)) (node (lf 57729796874309) (lf 11677728814) (lf 57729796874309) (lf 57729796874309)) (node (lf 202317522370640) (lf 792724803009429512) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 24740957921293) (lf 107214464090164) (lf 24740957921293) (lf 24740957921293)) (node (lf 131403384971407) (lf 7895981169550786134046) (lf 131403384971407) (lf 131403384971407)) (node (lf 14027423944) (lf 1135007169977778230) (lf 14027423944) (lf 14027423944)) (node (lf 3547567) (lf 7674728318260832927758) (lf 3547567) (lf 3547567))) (node (node (lf 954848892909928580) (lf 17046683715) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3825655861) (lf 9297942731852075089960) (lf 3825655861) (lf 3825655861)) (node (lf 9224371956932425629850) (lf 1130494775062216712) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3522881) (lf 8707800041680603316260) (lf 3522881) (lf 3522881))) (node (node (lf 8191210140077751713934) (lf 954858784151683088) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12953575607) (lf 7527091331768779194412) (lf 12953575607) (lf 12953575607)) (node (lf 15369543845) (lf 137999850324006) (lf 15369543845) (lf 15369543845)) (lf 3187075))) (node (node (node (lf 1006706695) (lf 92369916264488) (lf 1006706695) (lf 1006706695)) (node (lf 96768365985928) (lf 7379508363183486566428) (lf 96768365985928) (lf 96768365985928)) (node (lf 1663051) (lf 9371765743541136310324) (lf 1663051) (lf 1663051)) (node (lf 69826975260727) (lf 7305793433487435923464) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 918828891447050372) (lf 1144014369366499382) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1466419) (lf 7527082316872943042590) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 954868680561950784) (lf 64327135158341) (lf 64327135158341)) (node (lf 3490073) (lf 7674728321559367811092) (lf 3490073) (lf 3490073))) (node (node (lf 118209782145171) (lf 139646433230915) (lf 118209782145171) (lf 118209782145171)) (node (lf 1007679) (lf 7379562412976084877352) (lf 1007679) (lf 1007679)) (node (lf 16980353181) (lf 137998105378828) (lf 16980353181) (lf 16980353181)) (node (lf 3490125) (lf 107763951239224) (lf 3490125) (lf 3490125))) (node (node (lf 1351717) (lf 1135007169977434128) (lf 1351717) (lf 1351717)) (node (lf 175926223011896) (lf 9298077842039919706156) (lf 175926223011896) (lf 175926223011896)) (node (lf 7047028777) (lf 138004547862584) (lf 7047028777) (lf 7047028777)) (lf 85766403489808))) (node (node (node (lf 13355835527) (lf 107213927219244) (lf 13355835527) (lf 13355835527)) (node (lf 11068532865973856010252) (lf 9371846795140289593372) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 100344827939109294114947140) (lf 138550545711156) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 14020088513050675347548) (lf 7231862344203410636812) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 95668115988618) (lf 107215269396544) (lf 95668115988618) (lf 95668115988618)) (node (lf 64324987297813) (lf 918821191845249054) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134471) (lf 139651667968076) (lf 14430134471) (lf 14430134471)) (node (lf 3260709) (lf 1062946279149895702) (lf 3260709) (lf 3260709))) (node (node (lf 153933104447496) (lf 810734797835190288) (lf 153933104447496) (lf 153933104447496)) (node (lf 1548349) (lf 9371864816135868874792) (lf 1548349) (lf 1548349)) (node (lf 1585320401457348688) (lf 1130533258775068692) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3440993) (lf 129754184122472) (lf 3440993) (lf 3440993))) (node (node (lf 125906229436549) (lf 14227767312) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042086981) (lf 6715425586424339398702) (lf 55531042086981) (lf 55531042086981)) (node (lf 8389500973) (lf 1130534361642156102) (lf 8389500973) (lf 8389500973)) (lf 1335312)))) (node (node (node (node (lf 1597575) (lf 13087506460) (lf 1597575) (lf 1597575)) (node (lf 6715398561535624495238) (lf 6715371533333206204444) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 127008023044231) (lf 864786792409727022) (lf 127008023044231) (lf 127008023044231)) (node (lf 140203773485231) (lf 792711608869699592) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 109962438189188) (lf 878301994975412276) (lf 109962438189188) (lf 109962438189188)) (node (lf 11142112669538808283150) (lf 6641584558137745408030) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 8707854109071898083468) (lf 918834385984782390) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 3162371) (lf 7231862345302922264590) (lf 3162371) (lf 3162371))) (node (node (lf 3557007381) (lf 1144026463994478659) (lf 3557007381) (lf 3557007381)) (node (lf 93696104730989123407855638) (lf 7527046293573482151976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 1135023662652194900) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3359031) (lf 936838887815708708) (lf 3359031) (lf 3359031))) (node (node (lf 121506572181645) (lf 864785690750451728) (lf 121506572181645) (lf 121506572181645)) (node (lf 16980091037) (lf 9371729710346070769708) (lf 16980091037) (lf 16980091037)) (node (lf 7315726437) (lf 936838892849070116) (lf 7315726437) (lf 7315726437)) (node (lf 3506545) (lf 936857581124190278) (lf 3506545) (lf 3506545)))) (node (node (node (lf 9463472261) (lf 1135014319085289502) (lf 9463472261) (lf 9463472261)) (node (lf 10920724715757726105608) (lf 9297933718055750565916) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 12101424440460528091144) (lf 9298113871936450363438) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 7986913395) (lf 882802293115224072) (lf 7986913395) (lf 7986913395))) (node (node (lf 81000833945388945089052676) (lf 1144021519816441908) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781442908838841073806) (lf 6641611579735509680158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14027423944) (lf 109964048269376) (lf 14027423944) (lf 14027423944)) (node (lf 3293449) (lf 7674521155976508391444) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 116561319559252) (lf 1237015) (lf 1237015)) (node (lf 4362543157) (lf 7527082322370501181480) (lf 4362543157) (lf 4362543157)) (node (lf 8389402717) (lf 1130511267736879112) (lf 8389402717) (lf 8389402717)) (node (lf 3227973) (lf 1062939679261524004) (lf 3227973) (lf 3227973))) (node (node (lf 12886196380) (lf 864790088797028368) (lf 12886196380) (lf 12886196380)) (node (lf 12819292335) (lf 819749696624312364) (lf 12819292335) (lf 12819292335)) (node (lf 7986815079) (lf 138001864065092) (lf 7986815079) (lf 7986815079)) (lf 3416479))) (node (node (node (lf 1543626759) (lf 1144021519011135528) (lf 1543626759) (lf 1543626759)) (node (lf 11745468587) (lf 9297969746852769595420) (lf 11745468587) (lf 11745468587)) (node (lf 15772262603) (lf 864790090944610356) (lf 15772262603) (lf 15772262603)) (node (lf 13798732086116386390070) (lf 891787499989942280) (lf 13798732086116386390070) (lf 13798732086116386390070))) (node (node (lf 17043571204107) (lf 918841539252813888) (lf 17043571204107) (lf 17043571204107)) (node (lf 16308936883) (lf 9371756724247253647390) (lf 16308936883) (lf 16308936883)) (node (lf 12544200348022960848916) (lf 1144019866924875840) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 3473693) (lf 1062930883839623188) (lf 3473693) (lf 3473693))) (node (node (lf 118209782145159) (lf 756690501989793808) (lf 118209782145159) (lf 118209782145159)) (node (lf 1548467) (lf 9298023796645367906344) (lf 1548467) (lf 1548467)) (node (lf 8523620447) (lf 1130512367651176462) (lf 8523620447) (lf 8523620447)) (node (lf 3424597) (lf 129754184122424) (lf 3424597) (lf 3424597))) (node (node (lf 88253503491431971867082756) (lf 954868679756480528) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1581245) (lf 138550008840236) (lf 1581245) (lf 1581245)) (node (lf 15906726091) (lf 891820483057057819) (lf 15906726091) (lf 15906726091)) (lf 107213926793232))) (node (node (node (lf 7305658333200028598407) (lf 1144021519279570988) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 9371864809538799108124) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 963869282746941492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 114852565098911132447113276) (lf 8781388846397831544844) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 44531361898505) (lf 1144019866924638272) (lf 44531361898505) (lf 44531361898505)) (node (lf 103915996881045) (lf 10603986974) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430036119) (lf 963882476886474828) (lf 14430036119) (lf 14430036119)) (node (lf 3211559) (lf 792724804888477732) (lf 3211559) (lf 3211559))) (node (node (lf 237595) (lf 954849988058529808) (lf 237595) (lf 237595)) (node (lf 8389140541) (lf 954855486422417448) (lf 8389140541) (lf 8389140541)) (node (lf 942183) (lf 1130494776001740822) (lf 942183) (lf 942183)) (node (lf 3539297) (lf 129754184204396) (lf 3539297) (lf 3539297))) (node (node (lf 8412526037914533249156) (lf 17046683664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 97926681115941660810297348) (lf 7822230230848925761582) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139104127639725) (lf 1130533262801600592) (lf 139104127639725) (lf 139104127639725)) (lf 10939531280)))) (node (node (node (node (lf 1597587) (lf 107212853477404) (lf 1597587) (lf 1597587)) (node (lf 8486322024707295297670) (lf 756690505747988508) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1035945575395639430) (lf 112161863598126) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 131407344877742) (lf 675614714654539784) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 11476770955) (lf 918833285130903604) (lf 11476770955) (lf 11476770955)) (node (lf 11142328850567594819598) (lf 9371702681051725103134) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 44535388905489) (lf 12214599734) (lf 44535388905489) (lf 44535388905489)) (node (lf 3293443) (lf 8781388847497343172622) (lf 3293443) (lf 3293443))) (node (node (lf 99516339626131) (lf 14362894422) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015642742935) (lf 9297933724652820332584) (lf 105015642742935) (lf 105015642742935)) (node (lf 2056413) (lf 1144031961552781398) (lf 2056413) (lf 2056413)) (node (lf 3391803) (lf 7305793448880598712356) (lf 3391803) (lf 3391803))) (node (node (lf 10551960965571011592206) (lf 1135001672419213328) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 4362592287) (lf 7527082324569524437036) (lf 4362592287) (lf 4362592287)) (node (lf 7852630117) (lf 137999849816102) (lf 7852630117) (lf 7852630117)) (node (lf 3309941) (lf 114356994768976) (lf 3309941) (lf 3309941)))) (node (node (node (lf 10000375941) (lf 783718705078321192) (lf 10000375941) (lf 10000375941)) (node (lf 92919941079177) (lf 7527055294175667142684) (lf 92919941079177) (lf 92919941079177)) (node (lf 110514274869385) (lf 1135002771931267118) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727329415221) (lf 1071953477465128968) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 112710479093899) (lf 900827140072210486) (lf 112710479093899) (lf 112710479093899)) (node (lf 97318524526761) (lf 95668115193886) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430150867) (lf 918839883542921280) (lf 14430150867) (lf 14430150867)) (node (lf 3244303) (lf 7305649324896429572116) (lf 3244303) (lf 3244303))) (node (node (lf 3691241495) (lf 1144030862041055299) (lf 3691241495) (lf 3691241495)) (node (lf 516157) (lf 9371756729744811786280) (lf 516157) (lf 516157)) (node (lf 8389369933) (lf 137997836943368) (lf 8389369933) (lf 8389369933)) (node (lf 3211591) (lf 96768163774502) (lf 3211591) (lf 3211591))) (node (node (lf 303139) (lf 954862082686615568) (lf 303139) (lf 303139)) (node (lf 17114325167) (lf 105564659515436) (lf 17114325167) (lf 17114325167)) (node (lf 7449927751) (lf 138004548419692) (lf 7449927751) (lf 7449927751)) (lf 3539325))) (node (node (node (lf 4764917767) (lf 900827139401121836) (lf 4764917767) (lf 4764917767)) (node (lf 15772016811) (lf 7822239228152575868956) (lf 15772016811) (lf 15772016811)) (node (lf 1679437) (lf 9371846808334429126708) (lf 1679437) (lf 1679437)) (node (lf 2056315) (lf 1062924286769856520) (lf 2056315) (lf 2056315))) (node (node (lf 9961376916589078724614) (lf 13087801408) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 8929043885775664726162) (lf 9371765731446508404766) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832803989) (lf 9298077857433082495048) (lf 14832803989) (lf 14832803989)) (node (lf 3408159) (lf 7231862349700968775702) (lf 3408159) (lf 3408159))) (node (node (lf 963870385950048390) (lf 819740897712504848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564843) (lf 7896107275837910876200) (lf 1564843) (lf 1564843)) (node (lf 8523603999) (lf 1130493676355878932) (lf 8523603999) (lf 8523603999)) (node (lf 3490135) (lf 1062957276011003972) (lf 3490135) (lf 3490135))) (node (node (lf 95119098552453) (lf 13422362640) (lf 95119098552453) (lf 95119098552453)) (node (lf 614467) (lf 9298113870836938735660) (lf 614467) (lf 614467)) (node (lf 9224444023324234301610) (lf 138001863475268) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 107214463729680))) (node (node (node (lf 2751602697) (lf 918841538044854318) (lf 2751602697) (lf 2751602697)) (node (lf 103915728511117) (lf 138548935098396) (lf 103915728511117) (lf 103915728511117)) (node (lf 130305886871693) (lf 1144013269855109172) (lf 130305886871693) (lf 130305886871693)) (node (lf 14093884496544902529118) (lf 1071953477733564428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1225023080250834952) (lf 13423370312) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 99517749035156) (lf 9298113863140357341214) (lf 99517749035156) (lf 99517749035156)) (node (lf 1761481) (lf 1144026463994642508) (lf 1761481) (lf 1761481)) (node (lf 3457321) (lf 7674593222366639472676) (lf 3457321) (lf 3457321))) (node (node (lf 1302683) (lf 810740295393411088) (lf 1302683) (lf 1302683)) (node (lf 4094009373) (lf 9371909852132142661672) (lf 4094009373) (lf 4094009373)) (node (lf 1990885) (lf 1130511268676403222) (lf 1990885) (lf 1990885)) (node (lf 3260771) (lf 1062963868517138488) (lf 3260771) (lf 3260771))) (node (node (lf 88859811120685952419553314) (lf 6346391615862070296604) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 125908377215173) (lf 9371756733043346669614) (lf 125908377215173) (lf 125908377215173)) (node (lf 130307497500845) (lf 138004547862632) (lf 130307497500845) (lf 130307497500845)) (lf 138551552344080))))))
set_option maxRecDepth 524288 in
private def p30952 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc4c2e090e721b343643a150ff8916102287ec29301d943ee0c7803f019943e62d28f32a1ef3a6c0b58ec1034a42ba87ac7230f551dee3d8877b0af108760e4821c8d431a8439c47a38f5e1e8a879c09d01d909c601f818f013e09c406550f1831e04ba877c1c100a642662e19098a1db0f6c01483f6a1d7175430f50e989ce1976182815e8cb3097c1b645778cba15dc32c50e78382171410150e5899a13841fb8f20a1c71d0c86c8200a003063c01f80d29e9708847a58eff1dc63c9c78b830720021bf439187ab1e6a13a431b865aa1c316ec1839001210a435213fc27f04e20db286fc14508254376801873ea1b705a477150d98ed21bea86bc52309190fd601483f49e5f43542e88f2f0b360a04790848b019d43562cb85d08c4b162c31244f589ea13c429750d38ba241cc3c250d1834a0572867c075202943361899000a197108421e85d10b363c82864c027004a39ca2e0c5c109d2104a863c1a9215d43163b486b6865301940494327864e0d7419450c3806e429a832c1bf20c940060e09000a1830a4c07846bf8f4e1afa85fc00702b540062dd805d0405106e037841a8607078c09582ff86060d5c17f4c5980ea40025cdd0bf18b20e045cd50bf86ee0dc41b98ba882c300dc0468011019d05760b0801302b942f60e3804103e11836082812c8c1318342be8608a177198429f80b320c217cc13687bb0e0b1e5438247078e621c1a85cc5b90ba142de39e9092a16b16bc0fc44dd89ba14ba859c09d01953a0e0598e82a1630edc19050af820a056a856c4ad094a33aa7a5c5b90b763d2a0ecc1bf005a09940ec50ab820a04ca854c12905f9429e04e80cea14b3d9c7b490a38c4e3d9223bc3b108ed42860768259013a0a3a390c7cd06a61cc43904317862e1f1c38cc7ad0e31427e04e80cc8307060c0be80cc8983130431d509d813a03aa84dc1cb04b20082841c055210542661848202a12f0a4c30f5095802a164a849c5c521230f74208508f87ba0184209508d8dde1e763c6879ca1170b4c1b65089839217242c95087821a13c426550858c421e12841c3dd0822021c39e87af0d65411e0099046a10310d42148d3aa0ff095c159507d895a262283dcdd305d235ca26ac4d51f8b1ee43abc7ad0ead1ed63308fc48d4f1ed435390798eda15b283bc5370cdd41d61ed83f4a0e71ebc39e507186122d02837c1bf03b119c63308670a0db0194047506b848e093c104808ea0d319841be8670a0cf0f6c2cd842f07e94196174859d0062076a069c105025d0346068800901a5416e82d856ca0c705e41d2813f034140fe1ce903ea0c30e042f98674a0bf0ddc29b855520bb15bc82dc3cb0a131dcc3ba872c88ef095c16082b888e711cc28484768a8f19942a3867a826b14fc2f68fc482631aa437040978262002c09a4095812e001c04a469d808e101a34dc0050d3a1a6a82cc5db08b9415e2b7868520ab3eec3b550538ede1b363d686cca0a30efc345504f8b3a0762813c3e5204d413605182ab01d1412e32d85750ba141260d2815b208f0064075504585b60db2821c2d3064540f60d2903d01d141060238132a07f0ddc1e5503d8032056a81dc7af0f09408e0be9022a07304140af503787b206ea345c6670d151c6e3c6871aa0530f94814503587aa0db23cfd0330ba11a86350879ea0671bac3c350318b5e0124204502f8a9a06f2816c7690e7105660d281592057006407446eb8f621baa814c4f708821062813c4f70882107280cc10706d91bce0d290188d4b1a9437940a9830602a2812c0a501d5408e297835b033140861f28418a03f0f9420d501587ca4052805c1df00411b7680586dca03b183c15c46b18d621b7280dc5ad0c0d19be330866ea03303ac00c8158a02f175430d421f8cce087c2e4868aa02b172c20d50138392087a808c10502b1403e12b82bf057140360c281bca0171f0c3b55009824e0484010441f87ca107a7fecffd0add401e0e485cb043d401630787158bc218ba35ec7a70d791abe3578714a0071ec439a50018b9608723acc7c30eb13ffe369876c8e071edc38146b18d621dac2b74ffd9f861db23afc7750ebd1aa6354875c9ff71ce43b486f09ff30e1c7ef4ff78e6a1ec43c34ff58baa18123e0c7c10c5d3fce38987ad0f713fc612b82b49fdf161c2c5861a9fdb15ec2be861a9fd71b643de4fe9815617847ef47c18f821f0c3c747938c5e1aae35587929fa30dfc7e84fe79f761eca7f2c32b1fc70d8c15e4fe1839607341b64fdf84ae0a327eec665072a180433d46238cc2188a7edc7270da71edc36943c79f8e0f1a363c72d01f61ab635686c69fb307741c682868e231edc3884fd787ce0fa42974fd5897613b27e9c5ef04d93f462a185ef0ce93f3e1698fcd84ae0e341b64fcb82ee150c0c54fc9822205c27e3cfc30e4d188e2a186728c431ebc37a40f18c42161431140ef81de004407847798f9a0f1c397c6af0e5d1a6634c87790af11c363ca870c8e131f0c3844fc58c5e19d43c88fc38f6e1ed27e0c7251f7f1f0c36e4fbd8f961b963ba86e49f771f0c3e04fb981560a327dbc38d05113ed61e58fb38f821f0c3924fb186ea05dc1e580af0e5a063436cc6ad0db10f3e0bb80af031a03ec36987b70d850f361e7833f07993ebe0bb853906ea062a2b9c457091915c62b985050ae13eb6199839b0799) (ReplayFast.packedGroup 6 0x1b6a364c7310d911d3e3ba87728e471dd43a746cf8eea1b3a351c7230d451b0639186c08d731c8c35c469f8ed21a7a3a1c7690e851d363ca874c8e8f1e543a346ff8f2a1bfa362c7950d891c4e3d687128d2f1edc34b43538f6e0d4a3a5c7b70e951b2e3e186ca8e2f1f0c38b44bd8f1a12f23b1c78d0f5111563d384548d771ec435d40058f5e00122bcc7830af11d4e3c085788e931dfc2bc471f8efa15e228bc7670a2d1b2e3b185168d2f1d9428b44bd8ea612f222ac74908a90d4e38f835282071b2c08140058d2e001234fc69f00091a8e3518004a0b3162c302504d80b6447a818c065221540a603090e688370f9420d45a3838e42d2260c669098107662d181d8a04f0fa4843500780c2424a7eec3e720b13c9e11890648d3b0f8c34e4f1780e640a277fc073204d3b8e036904c821f0604087463b8cd218ea130c1cb04c1086e0e4821a8433072410c445d87ce11720ccc17d033107e60e381f883ef071c0fb41f3838e07ca0fac1c703e9085e0e48216880f0f8c203440d87c610322efc66b0bbd10761f2841c85bf073416f44cb87d2132a0f8c1c703e106be0bf81ae8cf7199433d46238706188a204c3e3081110161f184049d8301d48034e9b87c640c239ac54b1fb91ade02d80611d211066242840887ef0d8c1af832280a3106479383f700a21adc032873500b63a6c882808c8e6b106479383f700c23bfc02d8e9b00a21adc03287350de6323e0aa820701dd1cd602884191e4e0fdc02d8e9b191e1ada20cc051088a0f9402886b700ca13dc20c42038b76070439a82028d6f014477190cb00ce3c5c0b38ec122323b8c0288421088a1adc02f8f268523019c0e48241054a086a145c28b06b20a42865cee31dfe017435b84211e2e014477f805d07ee01a488b5015831e04b400c80ca9e6b171c80f4f2d8b6e1cd486646b79e5a01441fb8f350b6e111435b80691e2e38ac80a8efea0974374848503b833606ea7e7c06721953d2e2dc90e9207642e239ec5ab21fd1bd60e085b907ba42e43c287af0dea1cf486f82029e6701940464f21876e3f3a1fbc3f703f63c9c0288f2d1e2e412c21084251e4200f47998ec102ce41b47714f3380a23ccc79690f71e960252825cf2d07ee3c5c11586b71e4e438c85c43f79e5a3c9c0288eff00ce0fdc2108425225a3c821fbceff07ee014486d8ec087ef0fdc77f4f0b807a023235bc6b71e590fde78b81671dc63c9c0288f0b0482412c1fb8f208dfb1c8c37e4d998456366287cc3bd037543a60e083dd0dea1cf410190e90825436e033803921b543de01c906ca1c71e143d786f52221436e78590cb84820232864c03d00c6023a863c00901d9412e01e8449065141260af800b01193cc62b0905088230f743c287af0e7a1042715c22b21321cd684285d087ef014403280331e5a166c1ee8e2b0e7e1ec439a83f709a63cca715c1c92282447c10d85c91e61323e032904888170c2c2748c8e80a33cb47158051046a3c5a028ce2b1e5a01442198f2107c610b4793842120961384023840b0af6449c77184f7227942de03a901ea0973c5c8958e2a8eab1edc3aa4fdb9fb60f12271c18f09bb0f640de44db89c61372028ce2b09b6014427b8ee302d23c5a797c5b720951ce61c781bc89bf0f6c1fb40519c563c5c26f804d00a2013c87b8ee289bf3cb478b8f350b6e136c89484df0b963bfc84c86fd0e461e2c2e886b78b323cca26fc4db00e63cd435b83e51c5610740b5843d1d823c848578029034a1ce426f8e9a8d6f136c1f28e2b1e5a1ae435b8723009a014c3c58eff0b96107479a85b721951ade26d83e51e5a1ae435b87230ed21e2c37d90db00e63cd42db909921963bfc2e5841c9ce707041014d99838216ec88344db89b63c9a6cbc1c1223e0a5487144db9c5601547968f1709b63bfc6cb84e71e6a0c2489f4d9789b63bfc78b8e2b00aa365c35b87691e6a1bec84c4d979e2e136c77f91251dc638ac02a8f2d0b723c2c0b58ec11b2e0044003806b1d3642dc739903b1e5d365e02a8f2d222242bc37e81a50e463a6c3c58e73217243e480044db9c56015479685b907ba136c27384130e861da43c4913889bf400473944db9e2e38ac02a8f0b1b32365c8938ee300e2432439186b902d63b0408290af218e057c1dc81a5063a3a6c739803f04fe063c80080cb09be136c89d50c99e5a16e41ee8745082139ce73990c9228703cc0435141854e447c798513f8b76070410186fd0e46412e3c587ab209544f6039841c8ebb145c3ae87ad0ecd0fd61ed859b07e944ee050852ea1b7436c71551399e6643962cc90b88e733cb42db843d1e420f6c21090e50e721da43c490caa26f3fdc85c50f58452014c2e190f4a0af155c82b5135875e0c92899c5a509a6192a898c03901251e8637e864b0e461e82897c1a502b544460309110a20b0024882512d807a023a895c16b1d811c763e1871d06a544a677191279e2e44960b48e2aa24703240975121871e0db2872d0f921c9447e2df9090a23b162c30f511b860e439a88cc039011d445e047803902ce3b0262cc1c918b143d684c86370cb643d437e511587c6102a889c0390119444684c8f34a21f15f430f510d8442442e01b808ca21300dc0475107860e080a87fc3e3008643fa87cc4e121f23c8284cc1c1213144160d280eaa20713dc857510187ba)) (q (ReplayFast.packedGroup 6 0x41482049898c563c42070c6b700b6014402b80670f16108412091130892442c736898901ea03843158e749313262419a833b0672272c4ea89bd07aa0b4c17c4741807a3f3a35fc18f05fd1ade3c584451b2a015c0288f0900ce09043d8862b1e55130616d84c08203097c2c940e180ce1ec48858e7681bb177404fc09f04c1015e02b80dd1d25015e06e8ef70f1610840708051200e1d1437e805b01ba015c78681011db636647824101a00e1cfc0e0805b07ba0194818908720ca39ac0cd809b215e056c75c81011b2d038602880dd1e1201a4786862b1d423c4206fc3b90375037602b878b0842014482580dd1d223a7474c84490d6e3a5c2cd80e11fa6398481880df1d1a1e143108d991d290fce1dd836c81c3400c3c380dfa17208ac74a40dda096015c3c5842100a21124732805b01be401c06e873f01ea400c0708f231cea00dc885801100260fcc79b828102c2032c22f818f1d8600cc83a85a51e710fce23285a107e641d4266803321e23b0a070c05b01be401c3a286fd13c203848188eba81c3016c06f80f513c239bc7388ebc81bf3c0477d85b921221cfc8018fd30c5a39a406f8f0281bb399402d842113c2401c3a087450d7e1bf406e8edf1dca3b9c070813f04093b9e1498ee187b20b2a76fc4211cca037480387450dfa278402d8ebb9d763af63168e6d1e36037e14083d90599037680387450dfa1d0435f873f13c2070402d83dd00ca40c477080dd01be026c7378e711cd939962108f291dfa3c7c2dd8e711e29037680180590382066c0ad815d215e0404182820501ba1a6c75e8e6f0066399275ecfd300563af275dc0591ce2366476f4e718b3608ac2e887870f0a400c75d8fd300ca442c7384ee180ca442c73a809b01be066c0ad90af02023b0c01586a29dbb1b4c7d74ed980ca42ba75dc0590c4241cc6cc90071dc13a862e3841e8cbb01746cc4057848e1e2c11084210cba015c7808f1921ea36562228f288e67063c04b40578cba08843c5842100ae3a4474a805d060e080c2cc8ea080af19743c580890e66015c2d985b9083e3bf202bc4491df6166c02b8221084217443c29073088a424477e473388921ccc789859b044210847968f1c8e67015c11084211b320c1c37d8743200e11143998f1e8cbb1e2c11084210cba3a4474e85bb088a3a6435b84491d763a5a32ec2210f16197476c8edd1b2a1084770909320793656210843f1dcd19763c5808901160884210865d2096437c6ca8f291e023c6481e83091e7536561108d951dfa3bec02d8ebf8b723aee848859b21a53656110805113c2365478a8f13200e166c81e873f060a400c0af8019020a18b475d8f1b00660a048884d9580b208846ca815f060a441c7394d9580b2088400c8181021604148838e7321320c140ae8d95200e41cc3c285d10b363c926cacd951e3e3afc2cd80330ba21e1c0d3900304fe444683a845f019d441e37d86210e861e148038f1f0b36174286fc4490f1519763c5808904421084028904b22221124738865d1dfa437c77d465d8382441c32e83db1e3d39c67388e691cde401c2cd90730f0a42e232ec09b00b227848838f1f005e1972888cf291e0239d4883c059013603d4803903d0e820c1435f815d0336037a825c4450f151cce2cd82028cbb3f4c3998621000a39cc080865c9cdb3c64736904b1e2544167868f07209639aa86cc5990ba13f4e0178fd2a16b169426f4fd19ce6436420947ad89c244523c5c7ad00a2277c2568ce08d831b043c549e18b76171479447ad80a2436c4f090b51fa21eb4827c4e10a051eb682781670f59440601e90ff80d2023a87ac307207943a616a810ea1cf019c04847b78f6e3c12871c529091d412e0178fd30b72412a870c24100ce1ec286fc5b900b600bc8258fd29dcf3b9476e8edf1dce3b642cd80590f29436e0349020a19715940d750bb88b202a285acee508523b827f2c3b71fc9424e18383091dcd421e07a8e6a93c3278404a506580b6401c3a086bf01be026c73549e1a0da00dc01e802300160194028822102be0c1483289e11d3a3a647308e971fa61ccc31090291d2241861208e9293c34194028806520da00f401b82210016057c18290610072278481e89df01ea39ac1208e6893c3008c7948e711e3e3afc07a809b08ce3f4c39b86bd016e045c08c89b906062782832c065204141868108fd19fa23ca42178f1e883b171c20e504f9e3210a478a503da00e405686c90289fa7119c8334fd18852108c7914e2b8b5610226cbc02b0d351f0e7e187308f6f3c341158ef68f630a9c3d7c5c904351eb676184291d7d1ea62e5841c826b198409a43cf86fe0f3a3d3c03f20291e562dd8e2a8f1b16fc6cb4783845643823c0c3812175056603581588eff01ac81e46f380d61bca10fc1c9043d1df61c08fd288330f8c20c4775861243d23b9c061220117061ee85c08ed3018488d4767837e413a3b2c66120c1062e0bb818a833b05e40ce41a382f2068a33bc6610ced075e0df81d683b706fc0ed418d82ee06320c3c177030d06260bb818887e70f6c1f943f987b60fe20d0c1790341067e0bc819e840b0704102441387ba104a100c1c1040107fe0e081fe8d03198c34046838cc61a0a33fc6630cfd1cc63308fd08ce7198433946758cc219d2342c6630d09040e39881028dcf1cc437346db8e62) (ReplayFast.packedGroup 6 0x3d340028e5f1f4e3acc11684211ce243143c481b29dcb161c88e41b384f23d342dd80051cbe08b40d947a7800a1e9c72f4edfa0ea4374803478d8b5e1e3275ec21b1e42087213cc2791eed1eb621e87ac9d2b16bc024840c9d1b02847ee42799d2209e213fc5dd04c109e67d380990b923acc0028e5f04f209fc210842d216e3e6a13fc099054e17240028e5f1c1a382c7388e871d2a3bd403890131f0e0c7c18e816b04fe3b5c1648271206909e604c82a70b9238347058e8d1e7a08f410d8219000e03c430f83bb0afa17740fa81f704f2422a746c0990b9216747468f9b1d7701d420f84ff203d3a368628789000a397c21690b89ce3009402791428c1b12cc7d240999f523e9c04c90c50f1218342da8e91036743647d540999d2a3bd47d48fa7000a397c0d9805300aa3d347cd80990b963bfa0d9ce951dea18340028e5f03663a1c0128e91010e03cc75d8eb28f1b012488a47439fee41d2306c7430c1a3bd23a1cfa7000a397c21a8fa5085a3c5c7cd460d88423e9c0028e5f086a3e942168f9b08663e547068e0b02ca3b5c270869d0a0611e4240848489e7002422e448589e613bc29741b39f4e001472f81b3084210d421684331f4a3e6c7ca8043090a1e34203857b09c23bfc74641b39f4e3ea404c8fa703663cf42ce8e710e863e6c74880051cbe3a5477a8ebd0f1a3e543d3803f031e400430684cd05c2125c26f4ebd8af63bfa0d9c0051cbe06cc3d3ced702d63e1a0d9cf771c1a382c13d818f04e21e9c17b82f51d2a0db477a83d1034e06ca738c7431f363e9c7d480051cbe009c0148f3d1f2a16bc04c878d887610623a1c7430046010c020803f1f2a3cf476b8fa91f4e166c3158fa50f1a40b483a8e6f88be12ca3c6cfa70b363a443788e711f0d1d0e0028e5f00aa3ea47d385b51d223af4759878d209a3d343a187891eee39bc7d48fa70b6a3a4413d823d03ea16542e84ec389c21a7275ecebd1dae138e2718f769d7b001472f81651dea3aee0d290371eed106602184189d3f063c8594e9d85d6169c0ed45bf8b7e009407c90828bbf115c2ef4e9985a60c9274bc18f01953a367468ef49d2b001472f81691f0d3a467c380051cbe08d47d34e8d82ca3b5a73ad0c7011d39c601982e903b539b627b90da9cd300d421281db206642e26ccc2d3076e0c923cfc57b203d1da601d80928e8b15ec0fa4741871a3f7a24bc73b0d4a076a002c0051eed016e01d808e805b16bc0fb4005800a10840168f4d04820252002c02d1e9a43847d480051d66016c7cd904d0e7e400c24b8e870e8a3e947d38fd30e823e523a2c02d1e9a090434dc44b0129125e0168f4d0482019c88541138b5e07d204cc62b1f49016e0168f4d0482016c221809480b700b47a690e11f523e943158fa6806309ec0fa402d806200147598059038200b476b805b089211142258f951f363e947d383db0066166c803873f20061bac8338fd309be117c7438037092e033c04c869b02260584110824303b63cf224bc26304f63cf41138766812300ec0f8405b812a3e1c018802d1dae08841218fa71e7a16ec793859d0f3d00c60028eb300b200b476b805b1f4a3e1c0188f950066024479e85a904460ba40ed86e90c423e9c2dd8d99084a080477a8f9b052a3bfc2e38fa8812310840484031884200c479e809184860252018c02d1dae10847c38fab05da001475980590062169c11181db0dd218847d3912d1b32019477a405b88423e9c214842f1f3644047ca402d805a3e6c0348445223100b60028eb300b600e47e78f4d0122446404a80650442090c7c38ef51f4e3cf43b4859d0dee1bac21f8429084a3e947ca84e11f56101c175848503b600b4743443f860e080a048cfa7000a3acc02d85b9084242443a286fd0122019477a8d991f0d02462248f951f4e0014759805b084200e404682211d7d00167c3800501223cf4031800504420a4601d808c812308c47d3400580c63e9c7c382911f2a10fc002842f084a3e947cd91191dae3c5c0b38ef4800b10fc1488f950122090c79e8fa71cda3a1c016859d1f0e001424b80391d1a3e9221fc2911f2a0244210808b00090a4604882431e7a3e9c2ce82911f0e09047a680632192108421f8f9b1ce201841018785060e39a477a80191e95024603180911e163e52048c091012a112c7d384971f490246031809108420012148c5b30b760a447a6400580c6023404782411f4e3d3473680050b763a1c00c8e710f0e1e148018e691fa63e6c2218fa4800b39b474382411e9a16ec0028fa51fa6400c3c38e70800b39b4743824104863cf4016859d1e9a16ec031808f08863e6c0308e75000a3d2c77a4e8d9dae3c9c378902d20ea117c25b4e77803204ca736ce771cda3e9273bc063006e112c0474e7580c61e140468e71848639be79e859d0ba139b6031862b1f523ddc15490f2892f00ec01c80371e7a3b5c7438fd30e761a947938f86892316ec1168200828f124428e8496800b171403081c107ba18848398e692052104c04c8147000939a62e280610c4243f41004e65856239862e490128f5f0ac43d74d9787720c926cac5b908211e2e26680e185c2025a02bc0e100ae019c028878b1d261ec474f862b1d391e2e070906100ad1ade2b686970ed90386028878b0842015c03386b701c21124786805b1e0e44148868ebe93c3))) (q (q (ReplayFast.packedGroup 6 0x854191517783ca164a8bac2d302f545ce1b1828ea2e30bd4147516f85160a3c12b82caa2db0e3c17e516ba24206f28b4c1cf059e0bea6cbc2d31b2d459e0e7824ea2cb077412750df8166419282bc3ab1d65125e25584969b2b108c6ca4e698cc6415a2d4c5a91cd13afe2128ebe9e370eac78d4fd58aaa3f5285bc59921bd19de1be86769dbf157485b4e718abe39c2732c37b1cc905ee1c68ede820705ec08144bd87c212f222ac3df08a9458615f9160a2c70dfc85a51578abe455a706c3a71c19450e1c191428133018404c4f1f8a763c7a138c03304e11eb602387ac8b83017c2e0431b8b5a0c6a089c0490225168e02485a2a2c30efc30c820b1fe1457e29a84a10add42d62a090b4a2bb049c0cc515b85a642a28acc72f207d455e1d686829eef0e0c2a186d31eee062a8aac53b02320e0c0c550b1840e42c2706c55b1c1945062a09140a2a7155c2b6515185aa3b5a8a7c5550a7215b2340cfbb0d0a1a0428a830f0e39107e0d1841f01f945362ae81410341452e2ac86630ade415c3b5860f1f7e11dc06a81a2a29315b482ad0550d051bd61db86f4a28f0e84759514586c60d5c0ee82889daf0ad415c809d1dad397e1c68e5f05f5450e2a1818c89b7011c26d8f12a28302c40c6513f85f2047c84d50cb8782432a89ec03b04863e1a18dc041050a07e218cc31b06920c62248c053092144e60329038a2671754897c5c70c35120e24186029ff716a401a8ffaa12b01b484e506f802e42527fdd0751ff641ba895c11b02322572894c11b03b5449e2cd9074887710ec8934ffd9ffa19d2893c4831d35445e0209116a24b01c40ad511f808a3e1a88ec0491f0d1a863509132a237172415390eaa22f16b414281f49f0f09f47c35111806e0332886c55f0345441e2a183830ce944068808268a20b150c33a51018e0a1caa2dfc42b0b7d19de08d8676a1fb05f40bf81b68827015420950f5830205f4022812ea1e7175484450f18b0a181a86fc5b70ba143760be90db82fe06d2869c46d086641d2808c559202143261cf83c8a16f05040cf50b5816a0632859c39b062a0f2438c87288bb719ac2ed852ea12f072c0e482b2a12714e47325091829a054c010508784ba0ae2841c3e307ce1232832c07f01fd418629c8ff2a09714e47f9903d9ffe15b281ac5391fe640ce7ff856ea0571b742b850218ae203ec364c6c90eed40760628198a023068c137c6dd0ad909ae137834304d53fce1bf80af03193f7625a81469fa33e3472c84271f2d3f1610683268cef14ec32286771f8a136625d84d885770dcc79542b785760d7c15b47658a6a3ff43b24fcf8156123a7d5c207064d3ea61038fa787ee0ad27d2c2530f01043e263810e9e4f01b410b47a98f520c8a3dccf270f713e6e30a8f95875a157c3424f878b5a07d27bbc11105f918962c386249e9b14fc33a4f4b80e2404279ec0d5203907ce2d681f28e1f1b943874f3b86aa0d5c79cc20706453cde0f98f2d8b5a19ea795c25304d93ca629f87649e4f1d5c26c4f25842642c2791c3a10d053c7e1be86450ce51d7e3af84ec9e3b077416a82f89e3718543424f1585a60bf2789c5ab22293c2e09b83269e0708341904efd9f8e19d2391c72308dd0bce1be82f30ce508662e482189df73eec34244c385b2130c0874ef5844a3d12773c5ad03ed3b861c185430bc219d276fc1dd05f53b5e03680209d6718543e04e91894a04d2743c74f0ad11f063e086849ce30eb43418fbd0345399608b818a85e73fcc1794e5f86c60a22706c6530d051d7e3af87ca8e471c8c3de4e0b88ba14ba647c7bb0e9a11d23d7c28704b6180a3d3c58b0c051e2e02281f08def04dc19246f5840e0aca35dc1f303e215ec003821a8d6b01cc810441f8d8a1b8a0cbc1970a5d02662e28200800b001420f8f9a809f041c16f4005800a397c7d3842d0132013c79e460d84fe0db2271c06d1cc9058e0d2806b2056058a0d9c06b225d013e7bb84e3009e001472f823d1f0e3d340b4816b1dea3b5c03581b281333e9c2ce841f1f360264027806b1dea01b47a680051cbe10b402a8e910de9026604c860d1e9902660028e5f09c6013c04c8e6505623e1c0b48ef5191e1dfa20fc099009e171c037841f09fe09e2306c005039e138c0fd824a89c7026402784e305523dda271cee11eed125e2528ede84f301bc79a427189a642d20d9c1050b8a001472f80531d22013c0d2912f2022139c1828fd081c301b43d7404f8366013a05bc07309ee057a027cf87092e09e40028e5f1d66013c0708f95005209c404386b50d761e9c0c2818f1d0e026c05b845f08ce183224bc279000a397c759804f01c23e540148271010e1ad437590030f4e125c0228f3d0b52137c3c581da892f09e40028e5f1d66013c0708f95005209c404386b520061e9c0b48ef501a6133426f85a51f5509c675980051cbe03cc74387a71eee09c40c7803f04f203847ca80291c1a382c0da81bd07660f541b68107025e04b47d584cd05c20bd42d284df092e3cf213cc0051cbe03847ca84311f4a108425a40e18f4e03842718e86836709e47a680051cbe08a47c340e19f4e1e9c02381b31f56166413c8f4d0b76001472f822d1d6603cc04d804f0132138488a84070af615f42d7845f1e7a038437b9097040103860028e5f004a1aec37580b703b6061407041b384f2) (ReplayFast.packedGroup 6 0x1a0414c51e98d5a03f28f3cb9322fa29128f1c5ef04a609a28e9c0c923a5477639383caa3ab07ac17f51cb8752068a8e3c18105aa3f32890c543070644840c5465781ce195a8e1c1dd04954696092901ca33b3a8c7938f3ea327091c033824ea2db036c1d49192a24701b407651219fd6188a887c7050dad43d606a90caa1530224010502f8c6e1a827bac07104353d8e08f812500413d1e28c8198903b0e3c85446898bc219c2343c5d50511029e1c6836305ea0a1a021c69523aa010c05385738af6443a11cc1fb2085029e34a8c6d00861a1c344866704720b247fa91230cce13fc28081bb21ea05fc40e902f1fae3d1c10f824d01160224224844b0ae612340a380a708b2008416a91210195087e271821f00e206ba7a3c1bb02fe08647a3873923b53d1e16b82d5099610847eb85db0b262f542e385ef1ec600147ba8f6f1eae3d1c03085990f29448e169850121ea06f42a6817d071e0bf41b6818f238e479287ac3771cbe1efc397903f17261e046124f5f85fa0bec87a836c9cbf3d345e6919d239508e634491a5047113ce64b8c2522da2daa11cc377237a0f2c3938fc31e9a1ca4366838d09fe140411c82cb03ba05ec82882ff05aa044472f84f3051e17847af4e5f86ee477464b918d028a05c211cc1bb02fe397c0ee82389cbf0e3482882fb05fe397c14382d50baa180c279c03f224508e61988219071a199c7aa8f5b1e7e06f48e182390c0609d4142854d09e60db211ccdb106ee46f41e587250cc23d5c11c862d23223d4c128844b0e3a38d4187822d1691470e2ea825b232208e28d2c2d3064a0c8c2e4807102f6086a8c6c333192d0cc664f833116e145b60fe83311e7d010e02191d50d290da61b1835906d204028b5c2090112092a828c36306b20bea32bc0e5004116c60738209057911ee654814115b50ffe29d867487fb0b5c31d40438d2a31b4828861700860efc1bb86670d0e16c42f086050afe16042c183fd0b5a0bfc27f85010cae0ffc23d82a9054e092c89c90cb23860f2c3938fc31ebf19d429d8d0488f7091c12782b123190ffe86e81bd023e132c2a681250a5e11ec22c80210376039c1ff465785a61ce417d45b18d2a31b48288043077e199c210865707fa16c40f282cd17aa17bc86e80051eea3d7c0de8637071e1a8476482f5031e0db40a38e7d055e112c75480f31c791a8635082708caf1a54636868720a2185c30c8043077e199c21091a509fe14048b685ef21ba001440e91e30442195c151916b05ae1e8e49285928caf43747ab8f751ede06f431b85b7216e0e3c2a687851fae1e8c2c9865705ae0c241b682ad1e8d478e86e81bd071e15347eb859305ae476e17d82fd008a07d28b6cbb717ba46a45f181451f5a0ccc16b87270e521b4c366915502e245b451a51ab87360f2a8d4c86d10de164a8d2c3bf0cce0b4c19182ad21ba45aa8b6c11122d9463689c91aaa2ff14ec3da46cf82e21b3c396516186662eda40ec86d1fc245f41c7881ca0a3183c0218377215a04d45e685ef0f6a14ec2808cf08a4f17bc5e640438086476c8b0919f0bc20ddc33390510a4e3c848e183cb0e4e3f0c33a853b235145868bf8377233e095c8c6866708be478c8b090510a32148c2938f2123860f2c39586c5234a479624a84470925478e1df866720a2149c492830ca3c30e3409485490332477e14282fea3bb3d3467b51db808606f4333837702fa3c84828919f0aa615848e183cb0e4a1c9c7df8fc323b6068464f81491a15476e7a68aeea3af0b54010517f83d645fa021c043077e199c8eb85ff23b5475e30b8619077e199c49291d6832f15340cb81baa3b706f48ecc257071a05f42a680c91f9a0a3c279c2f50331065e30b8619077e199c0bf85651fae0c32021c6170c32095c1c683bf0cce1a1c02186030afe07ac2d582fb05fe13fc280836505a60b542658197050e0afc15491d90aa204bc279852ea3b312cc09281bb07ff06bc799815f00e611320cbce8d007e065a021c92504ae0e3487e8fcd061a0b5c16a81eb051e0ffc2d882ff1d1a010c27f84cb032f065c09751d7a1fa0c361c68fcd1fc20b5c2c9419d852e0c340ce51d5a33e06ea8e9c54d033147460558198a39f445c18051cd8412039c15b46ad8d5a1cb28e5ccf11e522f728e4c2b523820ae28e3c45708b209828e2c3c1037504067f0810106d9470e1cf839b15b5029e06e8261014e124a8dec39d23794706036821ca37f01fc07e51bd873630328ddc2d706d946e606d81a287ff0ffc2d85173a2e60c028dbcc2f01b62bda8dac78520e641328d9c043081946c600c815ea35f018c86551ad80ce085a8d5d0cb037546a62808d04a34f183c34551a58156469406481bca34b2dac8569064a31315148c451a383d20a2a8d0c60f233f15941e0868aa33b14ec2f78674a33704a40cc4239879a1cac37f86c50e4a1c241c6919b16d6325c612807f073607f411c8237039e0a2c14480ab04a203fc3158298a3370f343938fc323330ddc7a651978c32164a8cac25b0bbd464e2ae81a2a3230e4c064828ca31f036c09f819ca31b185c2ef478186ee3ca43c087bf06961cbc1e5518b87720db2018c041006146260de9187871a04a406481989e9b17b47a6518583ca093a8c1c5431fe546063078298a2ff0ff42d8517d8e62150c7f58ff2a2f70cec1e651798b26)) (q (ReplayFast.packedGroup 6 0x3cc71a44f3a3ea0cc427983cd1d463cfc252872b052a1e4a8fad24d190d47c660b8c25066201fc2528e350d363d4a11bc07f046d47be14281989c5f389c1138e2ea3b30e340f4921aa3ab16242c6861aa38b0e340f4922aa36f172430e51af81e23d628cec693032d45460588188a27f0e0c8a04adb8c1e3e520cbc19715b60ed48e24e3f96aa38fc0dd807f077238d419a8c869ce30e0c7e54adb95b61a52711c4c507f92b6e1e98196903f194c0a28e22842f0eb42af91f91f29065e0cb8adb0392085c1608257071a207c73881dd1fb2082414481b523b203242c0858d0c0539c640f821705822b6c0e481b51c7e05f489f821704ae0b0440f81b522a22b6c71f86911ce2005c03682b91fde43cc8c884b3215a327c5b8807f066a391a738c21715b6207c0da8c5904ae0b048a8817d1c7e0e34348821d0b0a172423b80d50de642747ef860323a6029c7e6852b0a4a13e49278e70a2a30e340f591d51e4f063c1434e7197062a6c5a48b7b0ca639c240fc21715b63c9c0d88d11058247c440f81c90d224542793c21705822b6c71f817f03923c9c89fd20d1e42214403f8d309e4f2dc403f9241193d39062128e5495b7085c16091f5042e3904160825705661a44821913f15b62e0c9258cb095b73c9c03f8e35066a2b6c8cdc3ad243944fe03192489e4f2a6c5a483a52439390610b82c123ea085c12b82c1056606947208ee385a60c82720c2170582095c15980e72492327c5b8807f1c6a38bc1848e409cc701948d7430187060c0270fc3830a8647ba10bc197245e48ec10b8e1f22ea077412781dd03920e34033919b202616240da91d91fb20d8c89f4e1f9a2248bc10b91f1036229f210cce171cc603e47524217843248bc91d81b5071a38fc10b82d302fa2dc4927836d1dc646da10bc1fb042e3c9c038919d165a3034562807f066a04fc70f519d96e2467406d924b15b546de8db8ea79c2e3a9c751524f9a6239366da82351b79385670b8e1501ea38e210cd22f247608641698325245e48ec71f8219039201c40d2814b04361624169817f071a39340f482fa9c9b008484d836d0a5a393405480c1096547ee11885a89c9b34c46aa80f71b7538fe0339248843308648d682171e4e47ec03881af0ac638fc5968c0d188230e403f83350ca6393271fcb711a2601fc30a8e3ea33b385c8ce8ea7846a3a9a91dd22f23ea48ea8f8c17b0a860e0c1b191451fb217848f8523ba08648bc91d924f165a3034925c07f24830cd471a523d9c5e3cfc11a8f44a47748bc928924900ca48ec5968c0d158a0cd409f8ee8a47748ec348923d2482492a928d24900ca018c0d78563249e2cb46068c39066a0514774524f993e2dc4926c1fd24970cd479f5249871a444c885808d03d20be41b18286a33707741c68039006e466a8c3c549230d491e1b6852d0151491600480e8a48748f4606523b8d2248ea265c4cb0a5d49060fe923ca47f303461c8c41158a05262ae83ad1c1a05248fc523d95b632c4781c3a91e0548ee5968b4915362e0c1d18f02a4730bd41b65237895603f2917c3d9245d48d60f482fe8db31ef436c9154a45f48bc1655233871a07a409282f8a46301e4125522f858a065e0cb8cc8a3b3030c8ec520fa41e48b6032815ea45700dc1435229875e410a913c6911a45487612b82b31fe20354307894d2219485e0328063035d41260329048a3eb077412351d9871a063c05e91d705f145460ee824f04ae3f6401b82571fb207741c6828902fe091c10590171dae45448e391eb23da19a42c94e6180ce3982835c03905fd3ef66918b091e0718548dc894d9f7a3e52186c1511e05065e1e181971a21087e1df830c832f485c1708043043e095c0de819703ba0afc7ec80c320d5065e10f81bd02fa065c3df872f129a0f320cbc21f037a05f40cb894d86624874790920d0cce25320cbc1bd05c2010c04a821f06ee0f3439486cd1e9a47d403f8d330d2a06ec0cb8cdd096e12ac7234197877e47642ff8197233d48962ad8f1a843f087c90bc67d0d29087e90b9175043e2b9e1998c9e878b04dc865421fa37a0ddc1e287290d9a1c947df921703ba0b84021922500f21a540408ae70aca0f0410f824aa44b0774911d22105fd485e1708043012a0b2c90b833b16c212ac04084b51c71485e17080430596485a8fac38d23ea2d848e98081244304440ba521f877a3f3290ec33b10a1486e0618286a4330554192519b9fb20d8c17c518f8a92466a648c55f20c511a629f84690ce92b9e6488c1b231e2b9a90bc0951c6a01fc0408b60a41b0b4c8f58f210cd2483290ac33307910c067e5811106014236846864aa42715941e0821ea4231c9c81f520f85aa041417c520d85a63c841db866b22f1482e057920b04ce073c17f520b82ee1c0438e82cf05f948261c69172861b186430b830ca40f0d0c1e551dd83ca0bfa15dc2bb06e61c0c8ee4513894a33da0cecfbf01b6067428981a2a40b078c17c5203839e0bea900c5fb0cf547fe30c919ea3fb0efc2b28fd70b26195c30c82bc843f087c8cf51fb8432467a505cab122fa282a8a8c35d06c645428fccfbd03411bde37b81a0a3ef07348eb51f59e9a2daa8f9cf951e7a44328f8c0ab23df19d47f59142a3a314c48e851ed8cd6096c1b651eb871a07ac17d419d82f23efc384819d0e3946e62af91b88d03) (ReplayFast.packedGroup 6 0x21b6731808e8f8315341c791a48e0b444c8858198833b1b4c7f94187833a1a340c34515897e139427d873c861f0e3c092920484cf45845e04187985e0c3c3828267030e0b4c3408d130756342c66492251f6618920c3cc2f04ce094c0c3819d071e153c33d85e1061e037c1648ef50a2a335c65883730c4a0ccc39287271b6636c43818cf70e3914561298187033a0e3c2a7867b0bc20c3c332817d0cc61f0466483730c4a1c943938fbb0e0645a416783530a2a3c6a3e0c253033a061c1c7854f0cf617841ae82fb039e1f041b991010c491f061878cc88f270c2c0b74267830e1c14617819d071e153c33d85e1061e037c164866502fa21bc4368beb17820eac30a879305a60ee434082fd1c620db417d8be3024a047c0c7830d03ca156c01082670f82028c73f80f51d551e4e5f5861522c246ba3c7c2d323791c1618781ba8c4b0dcc1e5430f8d260672133c5d90c4a42241fb419d81be0674133879305921c145f48cd504a60e741b983cb0e4a1c9c384878f0aca0f0418790430d1607ec8c0430f86e6484c65783331b623cfc6d98353061e3d6a382c19d0f1e0f042b28667030e0e3c0be87050efb0b4c821836d0d1617242ee861e8e0b061c0ce82670f261e3c55880df059217bc1c082530cc20e3c9098ac5231e207438280ab0cea1df428687010e0648448f84ac5833a1e3c909818704ce1e4c55880df059217bc1c0867d05c21c1433a853b199e3294021903f066633943958f3f0956020436286ab01fa0a54317470587021eec3df87050e5e478c81f81cf23ea091c5aa4ab181be19f41c782e117820ddc021903f178e1c9c3958729095602047e186c50d9a03fc07e8f4d015603545e690cb0a9a04dc0cc811102dd243636681708f9338c417d81e50c091e4e348819c84cf037c5c98c3f0bde0e040ce867d030e0e3c170878f0aca0f040d88c170086306c25580810f26099c8ad868b186a183c8bf479381be2e4c1c08187071e1c9c3958fc30d8a19d407f853b0156463c61a478f833a1c3e34881ba833b061c0ce81b10d291a061dc921887ff24344878020853b333c669855b0ca6383425d81450ebd08e60be8fd70a9a243a0cec187071e037c34a8ab107fe0a741c0819d05a60ebc8ad82391a3217bc29d86750f761c1490191e2847306741c082530f261c3c57e85ef0c2a14ec11c87b30ce906760c3819d24850a763c98fbc833b094c3c9838f07020a74585819d0bde1c043d98f2b0cea02ac29d918f1a310a761c0866104a617bc30a86810f1e1ecc14e86750e1a14143e48f1a87ff037c5588695030e0e3c61f8ac518820e042f78fcb05a60ebc8ad86f7186a1ecc1ff4fcb81be2ac461f85ef070248fc8f38fcb0dbd479e5628c4119223032387c0db0e1d1bde2af83ad1f7e1bda8dec3b922d1462e039815e861b0ee4186517785a6462a8b4c2fb06da073c1288268a26b04a440e82ff05ae45da11cc7930cc21c2434082990472490a7e5cfc30cea14ec27e8c349e8b04dc7194ab195622e4a718c2fb0b5a476a67bd16904d105b637086cd02d92a3e123824f00ce404a0c3c1bd0d26061a522c3d91cf9282e887826c830f061c0de470b8b5a3fd20c3c187148a037c3488a35151a17bc1c08253151e282c1d58615076633dc14e870b0e1a3f0c3e48f450ce933de30a86610702094c06a878f1f761a049128a631e4e2a1a3c7c5ef0e021e3c89a468187561c2434046d7878606f235fc3a10795099e8de92151819061e0de91e7070a037c0c382d305f60bf40e7811104ce2fa435f837f19ed099e1d78383036a3f2c36886d71f761c143488e31015e094c1334e3197d6489490c8be2830f479c1c2922f04a638c465783a3030e198c9134187815e0dfc0bb920b0222061c36886d70e3a1c14167920304cd48be06f8bd499ef094c67b8186a447018c04651e781be479a90ec563035d47c616782d30e3a0e8c64351e7a3ce30fa8f7c2d3243146b61d58615053946762a2848ca32712ac07f51358efa03d43174f458a0a1a12793c56302aa06ba77ac3a3075632c20cecfbf033a46e46584e3385a644d2505cab1141638c47818a8e9c63094c05791830dae1c143be4e258f6617bc3384ab197d63c0c558470fa08646e40fd870e99ef443c1334cdd84623d12505ca0b16111e4e1d483ab16151c3e38782968d7f2fa40578a8c832f38c471282311c65037e1c6819704ae037c0ee82bf050e1afc3c94ae79cc600820cbc197071a1e4c06f919d02f60b4c2a7867b0e6a1a3466485e115ce0f34392872b1f761aac6178d130c2a3c6c317855b0956129467b84ff19b93a9e05e82812326008271fc6c501fd38be2b28fd68f2746740de43318a7a0cc2279c4f31e1a3bd471d44f39c5e08b41198ef6866304640c540df832e46740de80df09e6199486e8f210a9e33241988b71233a065c1c6867b19920f3439486cd04fa01fc91144f3a33a0b2c06f428580c6019c15940dfa33a065c14280df233a43e206fc0df233a065c142d0dd037a153c332838d0cf60a141b184f31e4e0bfa279c38d05ea47ba142c38d06da09d417d40dfa33a037c8ce8197071a06f40dd854f07821cd433d85e1050a2d545968b4916d62e0c7d684a50c2a1e4c3954285871a0d748ce81bb032e1cd40de854f0cf60bec14285e1035647c427991ad1c7e0cc47538e7923f3)))) (q (q (q (ReplayFast.packedGroup 6 0xaca3c8cfbf1f761bdc1b18648853f095c02487c50dbe192214dc29f06960a6a389c5e1028d1c2e71a80911e0909061208ec48a7b150c732411d86f614f408e818a8c9b0e6c1e440498706150c3698fc3009119261d691f28aeb44fc14ecfeb1e9901268a18fe90ce900b6024802c84cf1b5438982f08483444c01c80130259061e00580130119037e020803f05f101ae32685750c91010e02183910cca061c7258ef502fa153c0dd83bd1fc223bc03582d3061a42c41b6830f0352052c12e879080d73bd402183910a9e099c0cc829d05ea061c332817d1c9606ec1de8fe1023e049467b918f10de19ec47780df0d1a01ac2ea82a71fda47543038ae704960084385908680d73bd402183910a9e099c0cc829d05ae0d8c0c3866502fa392c0dd83bd1fc2047c0928cf710de19ec47782bd0416090403585f50bf61e8a035c4b3215a01ac7408e4701e63ab23c8cfd700410a760c38e4b03760ef477a817d00860e44332836d04ba09447f0854f04ce0664092918f0cf6178406f88ef0d1a0bec5e081cf053a01ac1e687270e062f54244c37304d1099e02183911dea153c33d818f11de477406f81871c9606ec1de82fd06c619940be8fe105aa09fc67b886f05fe08f415e85d50c0e122c244860f227a073c34680ab0bc20b84899844d0e72099c7668f7b1f06391c7c28f7d086640ba133c26704d61c0c3c8862e90df010c1c88ef50a9e037c72588ef02fa19940c381bb077a3f8471f8199024a047c67b83910a9e19ec33283bd0d1a21bc1b182b905661754105861a90df066408f812502fa0ef47f0836d1782097449283bd02fa463c437870b04120934843c0890a053f2e73c91f91d4538fe0218ef50a9e392c477817d030e06ec0c783910cf619941de8fe10d1a477417e827f06c60b5c16a8cf70572175471f4cd78c2e465a477c1870086199477a817d0722392c0dd83bd1fc2153c06f8cd70332047c0928cf70cf60b3434688ef06c60ae415985d51f7b172430d48ef80863bd42a780df1d510a76477870b0539335e1c8854f19ae19ea7afc37304d93c9611e82bc9deb392c0de4ee3800e04ba754c3911c6219ea73fc0d305f9397e17e804505f5392e34980429c7f0acc15c91d5211133de0d68fd70cad335e0c7911705fd2f360088007019d2f0632c82fb03ca181a585c01d001e032a56dc55f075a0682558c3910a8d213e1d6910c8f77151424a852909c91ce62558ce080d7327c1998cc880872b6c39c804315b601ac0c383b71836061c16981bd078a05fc1db80df109e476c0f782fd0b021eea427c00d11d63f84427808d067601fc69947bb823e063c437406b95b606ea021cd1100d62b6c1708cc90d2a19f4021808119c101ae64f818700d6437456d81bb037a1a5433385650f762ac4865813719920ddc1cd83cb0e521b34199817295630ef41c782a116151eee33e80df05c218243dd83770736010c1e587271f863d348c68e5f179a15242f78ab11c951eee5e08cbf070202cc7a684a51c7e1eea585ccd706d92b9e12e80bf21752b6e1ec806a8e1742441de8563035e039c07287c119ae008408f810e8473051409f8b0280d72b6c0358239030e037c0dd870b05a60f141db838f02fa0bf4092811f0322063c437858123b642c40d281a90dea0dac7eb486f8042195c12e92468e170edc0e49097034a3b8a1e2c1511e4908e66888e7f00d62b6c0c382e10e1607341b1836705ae0b540dd8cc9078a21bc33e856523fe010c8cf8617096a1e0411c859303de21b432b82b321960864038818f19ed21be0358694878b037c0c38cc906ee0d8c1678267176e2c2c15981fb0d2a0f14859470b9cfe01ac56d838f02fa061c06f82e10cb206ec385881d05fa0bec092811f0322063c0e3886f1c2a39f434a867d0aca010c7eb878d10da195c7ee84b7043121be43782670cae36d47518e7906da03cc12e8e3515ce1a5273ec5ef1b7d1c2e0dd838f02fa2f0447788eb190e17bc77a82fd05f6049408f818f0e16195c73e8f571b7e3aa407a80f3066a0db47b38e3d16aa097485484b49deb2f042f788eb11de0e3c17e8125023e195c8438021239a38c45aa83351ead335e16a8367039a117c3e082390cad07be09281ef05fd2c2e16a81cd10de195c09282ff03c600ec585429d990e0a7466b47798ef21a1240fc07f103d2c2e1338b0b1c6939fe03590f9030d01ae0358d108623072c0e482b480d7061c56d838f076205f418882d30cb2037c348915b05fa0bec092811f038e39fc0358fef1fda45e2035c0df030e39fc16982fb038e196491785ef00d6008412e8c171ebe45e4755c5ad1b7d01ae1098f2500d60ada73fc2d30b02306c8ed43118622344273dc2b9212a0ad2380c2331c690c460c383b115b606c4348922f070217bc73d85ef07020e3c0c382ff039e0c441c087010f6609ac8e88674929b25346484e7b8252341429d86750f660c466898c9f06222bda70ac5ad0c0933de8ee821c8cb319ac32c4adb9a2248bc8be8a7c86233eec56d8663074a05e47df8fbb221a0c4406a871d04a20ae2672c1510296008260dc20720850c461d3855f22ae0c440d04c178cd246ea13fc03f00820bfa10ec2b90566172410e40a3814609fa5e3d10b006e00440654b0b80fe2c7210cce15043203cc07b8e7a958b04dc87a4ab1871e21b409280370331) (ReplayFast.packedGroup 6 0x35d2530c35b06ce0bf41b083211956367c6bd8dc91aca0c4c2748c49022e2982655d2af195635dc6d18d611b5a0c2c27482ed189132ae1848cab1b1235746c0859905da18dc3d090289957197437c8763195613a40b38d6899570c2433281671956312432d863f1ae51eb62d787aca56f13dc35a52b5a56a10a42178dd8a56b37a42128ddc80b739b4034842100b547c6736842123e139b673692b3848636f2736d2b3048608fc11086211b3a36d432e8d791b8a0c248148db9088a39b2959c243047e08843c28dbd1b3a16ec86c8dc2a56319ac33481c707c616bc2c952af8b7216ec6d144279bd6377c2138d3ea55b166c2cc8de4a55712842f68ffca55317c42f789eaa54f166c21290b8a54b0bd402752a38b761742350c2ed0d41438e2a290e309c91e8e1b187a2a5431424326529f8c2a39a294ec4ad01b64a6294dc3810bde3ff210fc667043d4a662ac85370db94a5e1c38048a52b046473892939ffe453a948c38d1f9a47b430f508f84f6044a2e2c5c5211d026614980989e47151424a4e878aae3a1c79150558aae41524eec4a7095a2772771c0131dc54a3e8198188874b04fc1d28232a2e70e340ee91728e271db43698fc32286441c0558712a51b0b4418b528b86ee17bc77e8624a51318bc3558770a50f46c439652858a72258a8adc5f50bbd1c8633182530e423c6a3dccf1f0c8a1ee28a8c54122a116c61de85b0a153155c8545093871e456a264c37b21250b7616e84c8a2970eb48a54ed786223b5a7fec5371ff91ea603987a8a16b060485a4efb8aae3bec2b652838a6e14e44114f4186fe063271bce371e8208a47a7519d89c24672940c6d322a948ee06d923aa4ff155c2ac897aa4fb3fac794527b873e453293cc071215d49de369914301560e3414683631eed3ee67bb914306c63ee24cbcf29132d472e06d91caa4eb004400380caa4e7172c2c94e498dee1eca722c48b1c91390e72184251c8949c61c8867a9d0f3a1c3e55055a0aa15ba77dcefb0ed51dd67a98e391e863db43ba8f6aa4df0d741aa82faa4db155c1d0905ca4d715c4934c5090799499e00c800b019d49962a7867aa4c73a542265261874239a28e4c36305a64722091c2d502460bf28c7c38f231d497e0408172a2ef05fc8bb449b8fda126c3f5525ba49e496a92ec5350a6632ea92dcdb91a6236f492a8db6a4b314dc299893a8d7f0ddc35f52578b5a182a92ac0551d7d27a629a853313d148be917896aa4a738e41148f42a4a314d42998908a293155c8a444cb85aa0d9c16b84caa4970e3c8fb82fd05f6071c7b152498a9a1232923c1c70392092a922c5590d62067a921c5370a722882137c55904de067a06fc0df019946ce29b85390a6a29d27a4c5370a6a27aa074c009000e03a278cc5370a7214cc5414f018da6063277cc5ab080939262d591b29c5b0eec88643f380d21da2119c55904de0682112c66705a60fca0cbc2251c9238b41138233032d392611282350456065a716ce29045a3be2112ce2d044a088c1178196844b3d241128e489c5b3c6478082291c5948f691e92431c7608ac71a5243845a08a47aa52418a6e14d4660523f871e05f48ebcfe123ae0db27e3cfc707991b762b786dd034548ee1d49010a45f3ca44bc4cf38a6e14d42998cf2a3d30cec1998980a3631d3c2b84437810212a421b5181a3d20f32882c011236138fe05a85f11c7d07ce08981f3217a051a7f3c3830da63f0c8a191050156460223dcfe70ce908e611c847aa44f018c922808ea437081c1fb86f4a43316b40fc460d80320b64306521583be486a908c037213d3c9e0048f26a417006400980e8a3a70e4c8e9515d8a920e4c061915c883f036c20f51b9875646e23c8c3b70f2109560f990bd0b461e2c3dd416d82da0682056c255015a09b2902c3c30375480e0228286a3ff3c7c68251f986e20dcc5d351f585b242c28f9c3770ce947c601d906c893f127c07f51e7874a0eb465851e384a60de41a951dd8af616b45474e7789f2140a67ec0091ced13660b584d88ce3030c0cc42e59f8619c4381835305ca09a2293c52719fa17c45f445278bda149a89ec1df227947461ca836ca37b02948c651bb88ae46362a28495231a124a8d7c2870baa46962d68602a32f006400980ec9f07432c7c18326a31b0fec25a51818bc20a2a8bfc36d039e0b3c133c37b022e099c7324575870615d28b0c03f025944f606382868c7318e426382de853f0b041d88387053d3f6e1d08fdaa26718042a3510f82220bc2886c2db06454406225824ca1eb0afc10383b71fe11de61d087788993132431d50b58cd20b741b650b38032002c06646499f7e3eec32442f38c8a14ec08d82f2a153156c685509786fa3d3208ec11d1fd63c7a7edc3371fb639927c1c0d51f0542560e381c9048d40be8178d12a10f077c063828aa05f18546174fe981da06ba18bc145062d3e9e16c83249f0b1b4c7324f8383f60a6a7bdc39b074232c2363c6c707993cae03c81cf04950ade16182b68d170eec3454f27800e03b277acfbb1e35392e1dc8f269c7f3cac88790b499ef0edc10382c319ee1b943e58f950c1e3e9a67bc2c3075a157c42781a101aa04dc37a83632161243648686d481470abc0514bc1858621ba477c1fb053121be10383f71f56069437a4317874e194c18b8e0c8e17074438547a3863a)) (q (ReplayFast.packedGroup 6 0x167c701441980b214b428f911d211e124a0e0c203040a377c2d784210832353c01292b10b8e380421d8dff0ba6016408981c702c6369c0e08e050f1a133474d845f0b6600b417082631c0618dc325808100071e643cd86990d7a000c05c4203840a108421a82030b9e103c02c81c70ed216bc01692b10f1a058c17085c7099a1e7c2418df91c22383c31b864b0f3218848668f171b0d120e0e385af02c6103c02c8627090644743d68dce8f3f47c43138daa8ed31dcc6f18627083737846ae8db68407103c10192ac8657081469b92b10b8e350c2108d3f0c5634f495885c71a86016408985af1a7e0dac1ad843b08323624146420587ca19ac1b5866906c20d9c0e387a1086608140b185930b8e106c039806f00d234b419582bd1a5234bc6a38d4306260a54603441b8f4210cc0e382050842106c334866b07ca164c2e38d431b1234c220dc0590ed108163d08433084216b42bd859b07b6106c3cf804d00e601d40348d2d1a5e35046a28d290b761dcc6a185d3052a351c0e08637062615e437e820494c3016404947a180b21e8469f842107e51e862188421096a37d202dc32518b1016602d87a100b208f46dc47a1838e01640b185ad0b9608f46de8dbf0cd6199c313861b1b811bee6bf8dcc8b8318dc35041638cd619a41f2927280b7016c0b18059047a34c22cac78d09c20bf20b1c059047a058c6de44118cd6199c7de416380b208f4110866b0cd216e4216841107c616bc844816321aa104c241c66b0cca36fc2418dba882718ac6e0416380b21044958820f041619ac33485af07c6422421685b9047a1e14839841309ce37146e085c1209a35e40b18d54882301541108ebf0821107695382719fee09c2208cde5044210b42dc805508210c1e2cc842d226d09c62cd843321d9080e2cb85991c1237ec21d8df083ff3fdc95140b78cce03c202cc36106ce0c1c2ca805903fe0c8c1018deb04e2041405b42038442165402c8da703fe0c1c02d824d1c0a43bc37d90c506120d9c1b0832300a6103c5308ddf084e00a4101841d02d6139c882815d1ada06940228d5901e61e846a74a6180b207fc2ca805b049a369c110840f0cce4ac42e68a61057e03c2530ce0521de1be438d83090cca199c2d182e1067a19761e186948b8b411c0d9441d80b608840438421084e05ac530878c84e305ac6b64203a02a17120ffc05900b634fa02cc595060e016c110836106ce093432e82031a5e34dc2cd82711a76107402c8d290646351c18481ff254610846c482791a8507fe2dd82210f0a18840ff829309ee058a6b0c04104f6429a20ec05b04e234ec039859b09ee351c3ca84211b1210746a142718b36016c03084251ae1080e32e805b049a1654110820300aa3afc2168da11bce43bc84282708407197402d824d0b2a0c1c11082031b4237646f390ef0c421e1413884351e2e3772138c5bb21aa35746f042038b2a0c1c110859b086609c410190030f0e4a8c6d7420384420c1c2ca82711ad2166c014843320ea117c87684cd04420c1c2ca82710cd6199402281051b5e014c1018305026604bc0f281dd0c1602dc6f6818f1b16352a138c4330b360d841b385b7064617443c38785200618848778da31b5a01cc1388d6109ee40e26b4c16b1ae91e8613d8e968cbb35a43d0842d00aa088432e8dad256216cc208c41121b119766b487a1085a015420792b10b66016c12685950442199c2e68dd31c26197486c4dd3885a01543ca85970b3234ae6ae8e088f4335a402d85951a5e018402d82211a8a16646e9878d099a138469582ed1a8e426431b87a09ba701842108d718f2a351a6b4d2b100b609346b48d3b0b8e36246a14d698b2a016c12687ad9aba1eb46d18ded00a6165c6f9879508421e34270816b1ad11eb695885c71ba61eb40b58d709ba7189c6bdc7ad02d635ba32ec7850c424304100459580b609346e685950cca199c34a82c301e116566e886271aba373a183c5951baa016c2ca8d331b3e35ec6e6822106b60d9c86686210f0a0c1c32e8433085a371c6e487ad05fa168a32ed0b71ba50c1e32e85951b9a088402d8d3304fa373c183842d20523722183c30720531dcc3138dd09b1700942cb90d2989311b483a45958cba31242ca8d7f0cba31246c58d5d0b2a189c81451f19b4a36846d1843b1b51362e624865d0b2a08846c5502982d23612736c0530f29362e2db8d5d1b1636a46bb8dab0b2e40a42e8878520e617047365029885a39b63b98da29b1735742db8053213218843c281691b0e361486a842d0ee636026aec66b0cca35723b9c66b0ec7199c897459580b6088469f8d2f1a5a16546c48d430b8e34ec3b187729b1319ac33286271a82357613e8e148b2b088486686210f0a016c33586690cce071c9588d37254e34ec1f285930b5a3504313861b1a8510fe02983e50cd619a40e392b10b2616546ae8d7f087e362a6bfc1691b05357670284331bcd32ae21684331bb1312602d8d4702d2362a530c4e11ad91d8e210805b1a7e34b421281671a6e34ac270878c8cbb016c12643079b3e35ec6e487731ba9016e8f892b31cda1084121823f0442016c9578a61189236e42128d7f1b42371c32e830709d21be43b1865b0c6e3792624cdf3084a379a530c5250a5613e401d835b06ce16bc3c68409099a138417e81f923a629846ea8d8b02ce) (ReplayFast.packedGroup 6 0x1a42218a6083ff189c05bc031016e37b46ae8db8816f34a43358667225e070402c80b71aba106c6f08e0707b607fc2208e09000a199c5b288450b6a42dc31b87850c221a620ffcd5d00b207fc69b40b7838e02dc1028eab02c5081602c8d9d045a1eb40ffc44307e502de6db80b70b3607046e085b50ba102de0e080590f0e400c6df91171a9200bc893845f067901363358665065609c46fa82051b9600c46f48df5009a37742cd81c10cd6199c2e384610c3a36ec13d82a71a9a36940ff83f4809b00c46f48df50656070402c804d1a9a102c6fb8dfb1bba166c23683db1b96189c6fc841d016e118611a822b1b7634f48708da4883b19945b68cdf046a111469e440b8cd6199492b404d806237a46fa80591bf6445c6fb8ddd0b360f6c692832b0382197c33286671b96013405b8b63170a2db4222850108c211ac27f8d3d17022de45be855702d2133c3ae84ea816f37f485b86370b6e1e1405b8b171076179c34c40b78bd217cc4238698809b01646e582351a7a05846dd4031816e0cac02680311bea102c6fb866b0cce372c1158da51b76189c6558df8881709f46dd42058c4e37e2018c41d040a02dc195840b1b7a0cf46ff8d451b4e16840e080590cce3fb480380310e7e353c80183f4881710742058d45016e0cac19e804d0c5a36a41158dce8817107420584918cd60dac1b086670c3603c42e482b2881701640708d9d009a0164116840b1a61107620e8e01083a02dc195833d0c5a381a20ec0b7065618a419e862b1bfd10462338904840b377c05b8ddd065636dc102827d8cd619942d6827d0c15102e0318290840b18b46f0404d816e0134195866b0cca08148d28de0840b02dc0268ddd0c5a377a026c205009a044405b832b00b2147c332852b09ca10443168dfb09a6102a208cdf51c0611942698b688653400c3c392a6840b02dc195866b0cca0814138d1a51bed081605b832b040a013402c827108ce2da42698d2b1b8509c602680b70656081402c867f09a62da4252898a840b01640e0850116b5013605b832b038201640268411040a119c19442058822016402680b706560704248867f099a09c4280820484e309c46a0841d1bfd09c60e08059222e349c1388d4e8cff016470491171aa5124623283288823016405b804d0656070419e8df71b7610446a681610921104623683298a022d62138c27121c9013602c8329008a02dc195840f03820134208867f1a9a11345ac846d1bee3e1c6dd467f80b202dc88b8df71b76124605b832b081e070402c866504f611345b18b590be62c52208c04d016e0cac02c8dbb082235340b0c27b02c1104602680b706560cf46fb8dfb0b4a07041fa90030f0e4a9c6fa440b96f217b45b443f5805e312219ec66b0cca4692026c329067a119c232804d040a0fd46a78d2700aa365495343f580b2445c6e78d4102d240046c2404d80b2011405b840f089a01340c3812e809b119c02c8045011a01340c78ebf1a9d0cf605b832b00b22d9a194c3290a3e14ac2724329816e0cac6b58329016e103c0e0805906b619941b38d7305fa0c1c0fb803b08990ca602c835b0a3e19941b3852b0b5a0bf46b78d7309ca11945b48b6d0c8a2cda184c03b00b2023205bc32908961e8405b8de7061249546a343298f4202dc24c81c100b2199433383290613375411a822b1a8e0c246d7432996c62d945b085370aae15a43b5876d1f763f0c341867f067e189c33a430980b234b2183cb6316ba191459a40b7838219ac333879f060e02dc6f192ad1f7a34ba05bc307016e1e7c24c81c100b2081433386650d2a0f6492792a716ca2d8c5b087870a6e155c8018e69067e4aac1fa4307816e1e7c20781c100b214941b083670a5638046e683070652360c27c832508150c1e6e6836106ce34fc2088da7064608a483840b78f3e01641b086650cce0d9c22586950a020f0c05b8e011c0634fc6e684111b4e0c8c114876906121be45a58b470e36191419e40b78cce112c3cf866b016e0c1c7de8de2860f19ac3338fbd0382383c6a18dd1005208d41838e6f224d02de95684ff0cce199434a844b0f3e07046978491016e37446b48daa9a5f36846b48dc689230a4c1b3836106460dac2488d2f1b3e05a41ec8d7721a20aca248cd691a66124411686210f0a4a9a6b4c0610f293516335866719570a9c8db47ad9a823574698441b8b36165c20d43298076112c194479f8f42183c20787ad0b9a15ec9568cab0f3d34de6e782351a811e7e313879e9957070402c866b0cca35743018cab1a5b00ec22590e69957117c92790b90f0e400c1facd3107ea36da3d6c7ad00b2071c334866b0b26003c837840f0f42189c6968cab1a82357492d4d2d8c4e103c03c925b1aba1e7a694cdff1aba36f2655c44b01251e8633286670f411eb633286670b5a1e7c31387a18f3636f23cfc6650cce36fc3cdc3d90d291da611490ee8b3f1854671432b80b214b428f848f222e12320e0c76906560704210805906b60d9c2cf84268f3332ac69d84251a6d1da60e0832b084201641ad83670ed234ec212859f1a6d1da60e0842100b20d6c1b38433085a37642cfc5950059120e8408d3d085a37a221dc4191d350cae210820580b20252101cdeb1bbe108c6fa41c188420704195805907e50706102842100b2080c6ef8e9b1b7a447420c8dff0382))) (q (q (ReplayFast.packedGroup 6 0xf8c72784291ca508a605b80b907ca0f8c13882290eda15c4218842b086a3e2a114c0b907c61b4c7e182292286441c05585e1028e0214424427181720214428422981720f941f181c107f23e242168fd0816f0c2405b800f003e007400b827107fd02de184822910a20fcc49b84990172151405b86c30ff6020c21d843f815603fa21dc3e707c60fa42a284e5092a04442f080f981f239c220ec421083508a61f98309126e10741148e710db61efc1c18185003e005c00783e307d20074170812d09ca15147a683fe883b0fcc1848937022216342c48581003e005c007859107c60fa400e84e50a8a0ffc08b88af05fe07748d4927d22c50c2624c83f3083a15c43b686d3228602ac7e191070bc239c408883e30f761b4c3fa918310d63f0c88385e10611107605c84210961106e00b800f011d10663b685708827070c0e2835288170ea494e43f389320fcc1fac33d0ae109ee81f88f8817302e413d893707e70474114432b8db2441a102c38502c30b4c7bb40b982c223fc2a183f507e60cac10283e30eda1b4c7e180b91ce2450c8838111015617843dd891a87e708141f9876d07f31b4c7e1914308da441a1f9c16111fe150c1fa432b82c215c410288ff0eda02e42808908840b23fc280820507e6058447f83830a8624dc484832b0ade1db436991410fe90fd6195856e86131b4c2a181851cca06f445483d924ed081610288ff07e605841c18543030a162400f8017001e0f9c1f1844b0a020c242b8812f0fea0cac3b6917d1ffa1b4c43585e12286399405588a9092a45cc28f8521109a3af41fa43f382c223fc2a1811d07e608a21fac4dd1c6d0fce195856f067b4a043b6420591fe0e0c2a1830902c20f8c47f854304f6081419587130add0cae2aa84ff123d09ee28088fe840b05841f18ddb1bba150c0c281770cda19842a88fd70aa615bc3b5876d0da63f0c73891430c46441c10284630d96134448d416191fe0e0c2a1816104f60c2627f850112860c2449b430ba2821fea184c4bb0662046413ec6d50eae135a13dc54304f6070413e427b8a8609ec13ec76d09fe07fa13dc4990611058647f8161093209ec04c854304fa1db4184cfc3220e0f8c3699143015617840a3890484fb07fc27d891a813324dc4878545013109ee47f8543023a02e43b684ff045207fe0ff856c84e315d43fd42298ff6010c4574205a2aa24220ffc555123d07061c186d31f8611a48a14163894224120b0c46708ca387a07ccfeb220d02e63698fc31ce2134c31140b787c60fa43698e710222139204cc3e707c6420c24785e10156387a043c4d307f101d62ea85d90571016e2bd90f080b30e042f785370ce90136160929680633d941188f52804b49742b6400580b20014016835b06ce00942238594804b00940028059005a0d6c1b382fd09c23a5420c8dba804b001402c802508920252012c0311b7a00c40128db9000a4ac42e3841280630094018800500b244746f68d411af6373a012c499000a0094026843a804b016c00280250cd60f8c33485af2112493c209803100b237fc70091170b7e353a02dc66b000a0f8c33485af004a42242098d3e804b34c402d8055006201640e086671b7e367488b8d49004a36f42098e4d010e1acc310809901e1016e018805901f236fc88b8d4880a71994333879a80631264002803100b6013620c85011d2900c6002835b0f1a016401683670a5a178424c8e9b233a0bf2002c031000a172c75d4005800a0134029805b8c5a36f2029c00500b601340e080751bbe369c01485a108ca014c83a873b0d7202dc04382291b9902de02d804d09320cac07b80f91ab235846a74075800a18b4026400580b6013424c832b038200141388de11bfe00a42338d511c1201d46d485bb045a014c6df8d611ab603dc04390c50f12436203ac271006202dc703805900ea1ec46df40b784e208146ff4005809a126419580051bc209f46db4005809a126419580b700b600a402684990656419c8018787067a02e40e08e09216e001205cc03100b6013424c832b00b202e4116827d1b5201d43d8862b1c0d02e6018805b038e36f46df822d0b5a058c6ce4031809a12641958031017237b413e8db8817300c46ec8deb009a126402d8079089a0cac0e080590cd6199c2328b59045a36e46d18cab0c4e37ba02dc03100b2016c69d8deb007605846a5808d006209c46f6803b00c602e46ab416182c207fa05cc04d0062376423280590cce00bc7e980f501361cdc35e80b90c52098c6f78fed03e907fe0188db880b7016c13d81fe82c3013424c832b00b2058213dc20504e219ac3b18e0684e3013424c832b06790816315804c83ff016c0268499065602de6ff827d1b79016e026805b0c5a34fa02dc06906110136018804d00b602dc6f582051a7d02de02d80311bd6016c02681ff1b9a08a46d385cb016d07fe02d804d038201641b0866706ce110437d8b6509ee2d7c3d48e050ca62d0205bceff0df5016e0ff804d00b602dc10287731a8502de05b80310382016469d8def1b7200ec6a28da31b921e0c7998d8080b707fc026803100b637bc05b8597006207046dc8d451b46014c6e487951be5016e0ff804d016e165c3b98441038201641b083671ba208d41388eff00b60c846c38dab16820c2c21f42718b9636ac7368e1083ff07fc02642058076) (ReplayFast.packedGroup 6 0x169c44788230bce1cb43a791530ae20f942e545e78b420f347d6833b119643d442a45bf8742155c29b86fa8b23155c25685710ed63eec3ab8684801f0e842df85e7001e007e30a8efa801f007c00786070d6616449284607872a155c2a385010bc21a9482b45e78742155c2f385cb24b24a0c11480c90e2612642f08eb28b7f16fc2f385cb24b2461c94145e78742155c82d8377125516fe2ab873502c615c477a876a8b4f005c8064595895a15c2208c76d22a50fe676e876c83470dc42ca402b91be005e3f98925004a0fe401585a1002e007420881a287d30eb4815914c834724941fc8693034614dc1f443f983621a4c2f343e9906e254c781888e87cb126411441a3805624942d08017003a1b0c07585bf0ade11dc3b58fbf07f2169c418856f0ed63efc1f283e9034649141d481371dbe222c2b084f88b4f169c41845af8aae3c6a2c6c4ad0b030eac94f456787620b047f8441181d611da1fcc02b0b42005c00e80eb08ee1fcc49888312372221205bc55707f100ae3498411016e1264492892b0056201c94d8557004a2092208c925016e104401285810b5e12d40d884ff0acd160625980b687cf0eb48a6422f87b23c3471d822f1ea90f8e1ec824e833b06743b642238f6e1cfc1118cdc819f0eac39040b7819e16342c083e707c602dc92486930c090ade10382b689370dfc19843098aae24c2067c9250ec6126c2c685810c0e0c243b183e507c63e647c78f9d084a23ec42f800f003a033c74187ea86131a4c18447638b1a16041f2800f07c61da4303844d0ec601440fa82431ece428c2d08f688ec71a4c1f183e50b1a1604303876906123e647c78f9d1efe1d8c7d1476982c624923b1c2eb23f5104620884990cca199c49289311256219c2ab929a891b15a43b68fc300b11046332851f07c60f9c208848d0bc2199c49289311256219c2ab85370702182e3538674882319942c68581001e0f8c00e860b019e1d8c6f08df7082235423b1c665061111a61b584688ebb10a421a8e4e8eaf1854442474d8a7612ec08d87b88e7f3cfc1138f548937126c25184a911f51cee1d38e688e6f1184264447b88f63e5238dc39f0c490c2618488710be22442389c3e707c63c8a35cc39d0795197e16291648b43475401289248b2f4a242b844959e021db2234c0050511110e1d68efa831304440558188884f1e64213430ba066458a14ec37f1c7d0a66002836b06b60b04144422987ce0f8c2a680c9091d07fe1608270816f16342c083e707c62c2c24781470a961812012c6910e1e159433383e5001e0fa405b802511d213fc27c868d11aa0a7425388170b5e41b425b865e804b1c3c05b919f0c1e15540de85a10aca199c24a85af0a9223cc46b802502c617b494440b7803e005c387919f0b4214c405b81ff0eda3f0c3b886c5037a1524281844302be04dc21086670aca16bc24a87770e5e1aac3b587590e12183c1f2800f07c6058c185862f0c6208a414c84b3089a01e404680ff10de090c15f80510612099443842998aaa165c1e6846909763f542758d690d720e7490382988d7321fc2f6888e8887199c38785650b5e12541e083e507c606bc06a81630966113403c80fd06171fb43ff86b91e9902de387856507ca0fa427e84ff09f21a340aa87130616129c2b8876d0da6110c05b88088887110c7d747138e1e13fc33385650b5e058c1f483e509f205543468017001e15c43bb872f095e1c4c047865e8e2722fc23289008df70ddc82d464d86e20cdc32645bb8a7216ea37cd27b1f82432236cc53707491b0e25687f28d730ddc34687fe8d6714e4299881a8d4b12b425387ea8d0712844ee465f87ca0f8c32f8fd1084a19fe2168e508cbf0f941f18f8903b23e5a323c56b0e9a1dc230ec6b124f517a60a0823288d311a449d45098a120f222d0c17f0b41179e40b802b1255172e29b8535122116fe2ac88308b7715ac2dbcfff099116be0be854d1fad107e1d4841e8347068c2d3c0db110916863338e2e8b2b0cdc1e445918266474a2c4c397033114861c28f1489a30e4417e44cf85a60eec19244b19c8610b42198f78878f0df41e38f1e892b19940be854f1fad11ae8a2817a88d324243fa888911ca128c233d287207d11961bb91aa88c7077417f44619ffe15c2221c02b023224ea21dc3ab1df510761d0914888371db47e18f1e87ff0eec82143f9894615ba1f9c119251d0fb61bd8fda86570b047fc430b920200ac40843098bda17bc430429d805623ca138c3b120fd009e0138e9d0b4e0bac377879d0c8d08a648585ed128902e63a7915e816f1a4434684ff101a208c40884a706660ddc04cd2a10ae100ae05c83e504e200ac2188423085e107472b402b84e202dc114802b016e02e421083e5002e0f8c04c91091fa207662198e40813302dc05c801f002e003c1f1801d01320fb41ff81470bc20caa04cc0b70706026414e80b701320e0c185402b84420f8c2b8876d0da63f0c1fc8e712286188c883802b015616942f08147010e1cec35281d900a214f445081dd10c2460c3f64271816e02e421083e507c609c47c4841b1ca210b47c64271817210841f283e304e23e2c21a841b1c9d09c605c8429085610841f1841b1ca508a605c8421002e003c04980b7017208a41f283e304e2394472a84251fa109c61f28271084610bc72b427187ca)) (q (ReplayFast.packedGroup 6 0x32cc19a814506291c06380856f0ee21b143f6873b144641944b447ed92be419450b47018a6e4a149218a891522207c532431784ae0ec4380860b056601c40d78563095a41f44fb89cb062e27c2380c4ad12ea258c4fa829f13ed09c61b383b104ae1d047db81eb0cf2471c0208525043e183c7e691450fd63c843fa827109423254574894d19dd09c612b83671e4219e41d88fcd0e8245147db80410e021fb425980bd001e0a143fd80710de609c23fdc7fb1c423bc40b58eb68ff71fec70d81691d991fee0b381651c8d1fd61d881b10fd91fce15c851f05650c5e19a83168fdb427c3e8821c8fd7010c4f947418cf21c048ef467986ce3c8412b8fd907621fac10e87ed238216143a08385050e16b47f081e9238e182c38086788fdb0ec41c282571fb20a1c3f581e906ce3c8410e8fe10e82471c30585670baa1fb23f5c38504ae0a1c0f483b106ce1d0460b8fe1238e1fac13d85d50c161fb61c287010e82095c14385ad0cf31fb43018679033206d23f6d1d303691fae23b806d0acd1c0612b8367070a0ec438080a70fbf43741b6470186ce0ec412b8385031e1c047db82f521b60db2380c7df0762095c01f8367238e14943488fec845f08bc3f582310e011fae71387e3846a3c123efc3b106ce437412b8385182e3f8401f91c70a4a17540c7822b04e2182c0da4367870a0d9c3edc00505f50c4615c83110c151f5e123822310791f46008800701991ee64868e708f6f198429d86968f63097c8ad47ada3c22ac23d4c4a90ae11e8636480fc8f3f15543b9479b8032004c00747998ab2472a057c0af141641823cac3771dfa0f2a3c4c3970a9e049c80e46ad8aae14cc3538f1e8b0f0e840d1427b84ae0acc7ef827b050d0a0e35680fe84eb09d4141836c89bb161416985870af613722e3c5d50b8e080a3c1d299067e3ff23b9c5330ad91da625d855509d51d8e722867a8eaf175c050845c801f003c925473f801e47da390c00f23ad1c4e007923e8df7003c7b146a5801e3392335c00f19ad195e00791348c97003c753460b801e195a10fc00f043d0406007810086d3003c1b44593801e4832292c00f1dad147e00790f289bb003c8bc4427801e4242208c00f20110d86007909a8457003c8444203801e164a010c00f0041000e001864a820b13844f0405384061e84082800500a6091c25a80951a6210d46dd4203820a00141ad852506c2147c208822b0496091c1ec81bb035e019487b820284571e84082822b16c2199c3d0810504562d943328b63000a0d6c1b083670a6e155c2b6876b0eda3eec7e18323168238345af84fd05f61bea208c7a1020a08ac00286650cce109c1258b6316ca10445b085bf07b22d3a208c6670f4204141158005084e092c5b2866516c60dac1ad8411050e2c5435283810bc22d84241c5370aae182a208c4830f4204141158005084e092c3338b650cca2d8c0c784dd16c228647f385370821137601f8e9e89071e840828005084e092c115835b06ce120a213c7a1020a08ac002835b06ce018c21382472262120e17c86b31669109e031835b0a3e4464101c4dd22120662082c053000a080c127924f020a2d6a101c06700a6041424187a10a5a14941b0851f0a56080c88491192046023c0da80091fd1080e21390cf012a088410181a5244d080e0028d911b8236e46aa859d236a42e2082c6650cce1e6c0828067219e12d410144278cd6199c8db410589061e848678005249e093c8408427000a0d9c1ad82fb0a4a14ac38981050d651c4e332866716462cf459f8b3b075614dc94f4203a25a080a241c0530905124629d87b889071c4c24180e10921041627090410a06041427c44838f4214ac28f85250a5a433c1b58361057201b4390924f0e2612d42418b5a8e27433c002836b0a5a14941b0851f0a560824127871305721c8688c9109011e408c01e81b509ca069473b4713801e19a433581c90416164c3338fec8df72cd478f8b5c8457001411586fb1b2508ae00282310456363237dc231044e367a37cc6f90bde17b45cf46f998ce17c45d446c3800a36d46c882eb1b851ace00286b31b26366c1768d5e8d6741ec17582ef1ac91a960028d911a9209946df4607808e138409945e7a3c61c9a101d2b50405167e2cf8c188b9700f483645a7866e1be22d0c4ad20b91646007828d05120274805435986c60d6417c430983a209aa13dc00f0b5a43ca0b1c00b217d00ae0078e2d19ad009616986f6801f003c4924017895a49aa007c02b0b4e003c00b8665004a200c412817d0a9e0e5c25685710eda1ddc381872f1f5a0f344688337067622dc42b927105a617840bd887706e618941cc9168802f003c00b802512a614dc1bb81630eee1cbc13d8465079a0f2c44988d1066e0cec1cc88b71836215a0b1c3090ad9003e00781630b7e1ffa0b1c5a70fa219940be83a10aae058c2b8876b0eee3eec3978f1b1f5a0f3431287db0fc60cdc3eb8f210fbd058e0b186a50fae14041b987f50a66416a007c3a1001e219c1f2c62504531cb400ec74f0b29003e1d085a7001e0f942c882290eee1cbc1e583710b9605f41e686651f5a0cec00e88411e42210a00ec2570b42007415f90f5112e07747ec873521f60bfa2e5c3cd0b423eb419d880921ea2012114d1530ae214cc2548163103614044084163893208a40b143e58b7e) (q (ReplayFast.packedGroup 6 0x13ac1a68345026e05140b383c9099e22ea18cc1fd06311d6e1ed83e107ba1d6c2aa85330d1a20e441b84d7036223dc3b9876b0eee1d6439784eb02ce0f3241bc75520f11d6e346894e8a2f0f841ef8179026215740a0883710821d8435486e7107606841a785170a66253c476868f129509f61f083dd04f919162758167079113561ed83e11e3e191426a41318aba20dc098927a8d2f0ddc29f86968e470b4c340469787b60f7c25285ed0e463d3213ec6970eb613aa08cc54307b60f8408c827d22a9211e2f088089077157c41d48418aba05e41f083df0f6e2102422c8b52126233a421cadb03420e7c47b48418eb620da41fc5ed220d20f639786be907720dc3b086e707cd20de1f083dd028213aa418c07f067205d2415c18f240604ca412c32d035d205e8e78ab08fff15240e584e48fef1ffc50147e785a6134237dc5c71ffe143205bc53f016d1a5e1ef83e10d2d143e1c18ffc89233c7c24887bd0a1e1d3c3b946a5857e1bd2335c2b1013a448a32bc3b705863ea2305c5570ab22c022e3c535016d164e1b9926c8b230d747f140158bda00520edc2ef211a076a006c00d102d163e00685c684e3003413844dd801a1372285c00d0b2100ae006802a8a13003437d4427801a1a92208c00d0cd50f560068656878f0034284432d801a182a18bc00d0b25080e006850a839b003421341cb801a10420e4c00d040500860068020838f09d40fa400d801a07240e581c70445072e0069095109506e629a84a106e249b20c9c39b2515005629f8794801b00340c98926801b0f640c98695001a00542c783d511b5005600687e7001a0cb44128015057e0b0c42e882b003715644114015904a0efc33383d9037220c4166400d878606ec1e181930d2a1b5c41283bd065a00340e580150036199c3898831039a0f0c18b83cd0e4e3f0c02c8862865b0f640de83d903261a543338825077e1fdc02188ab129223ac006801510620b340e688c7065a0e6c1e389330a02023c923482587b2064c34a882507b240dc2c78393037920c60be83931fc11f9e1ec87e6904b0f641644823895a4a6a1a9c2d106a5207e1c682248fdf3efc7858ada8327064c3f740838b9e020c21c481ba32217847fe481781ce039401086a523e9204e12688118076091a18fc31f063a0db23a2c1c7004209741b087450435043e16c810e901b0b6c1924809872e4992403c00b000e057a402c3811f8e19d23ffca0d1e3e28223f5d293099100c601880508fb30dd482d47b9876e0d8c16d87f28f47066c9024275800a09d22d3c3710b4d1e6e0bf921e810f00cc04341d9885e07623abc35d0f4519e6197928c8c9700e4799460d80161e6a2f3c54b24010da61af836888d311fc3ab435b86b611a22d0c5f92329154e0028d908a1705fc8fe45098186192a265c1810c190aee1ce82ba86cb0d94265450586ba47221b4c36b06d113ce34981ba87a314dc5b943b58a1215b21c5c66523a1089e1df836c832719940c98395044e3f8433c90fc844f0f4c11343558aae415a113c1bd03760ef41138921032614141aa887a85730dc42d0422783260e542c78227076a154a113c193072a13ca0c9c00d00360e2c06581930572089c1e884f38b1e06ea1e8c3d1001a006c1c580cb0572089c46d800d00360e2c06582b9073224b43dc87cd0e5e189443143d1801a006c1c580cb057243e4113c3d1044d0e2e1c587eb12420e2c28581c9002a071c1cc83bd07820b2484a85e70b06141488984f3107d179e46d88130a723ec4431450b83760e2e285838b07a2154e15c81b48a1b0dec8a0438b8396071c1c58287044d142e0bf86650aa5141615c83b30732141428588f5095a4a7a282c2b907660e5c28285330a1a151c2f0850b095a415c47a450d85720ecc470850b872e153c1ce84ad0ffe1414285850d0a6614d42f385af20ae1f342f0872f0a8e49c41e583711149179e15c83b9073a23343ec891511660dc416887350796179c43947ff895a0e7494f892c8fb3071c937435587861a541dc83bd06aa223444888790fb21ffc2ab84ad0ade200e3bb872f1f591ffe2998535110e44cc43e454186ea15040c547f58c2a085a3dcc8810b5e24822bcc1170f710d9e321863f0af10aa68cf82a921950bce1b3834905e507360e481cd07760c8a3f6c55920c5163e0bf858e8fd70ae40de47df8a6e15b23ebcfbb0e83155c34247018a6e4a2a2c7c66707823f822c4c19306d9160e2a78588862f0c5c44a83371171089e1e98701044e425433288530e82163c2c186051cf9089e0e481c71b7a36441138d9c8e8307240e387d68e030f5c0e581cd0fbd19e60e581cd070e1f7a2a9c3b307163f82292c603051d125616882f286cf3c7c3df872f03450c5e197833311310ae60be8665072e3f82138c3b704ae0ae40be839306da0b6416d827b017a030c010421f894e277a0f5c0b3016228e20c6d2a9133217b44cf404da1ba0d9c1d891c704ae0e147f08fcd1e420b3c33c80ab0fd61d047db914503d60104292860f043e09c406480c10e6a1c8418b818d009a2a0402684950a6e29fa24ac73b22962812026c539009a155c734856f067e1252026c539009a15bc2ac8afa809b1db40268d14831b0ec412b82850c1e182c15981fb00e206bc2a985630e0214e42b7876b0eda1c5c369804d031a0cfc7348b851a42) (ReplayFast.packedGroup 6 0x1d6c34885590a6e0ec41c484ad104615bc5f3876b0ee2095c1608fbf0d8a418c656876316fe01fc07e80ff01aa02ac23b8fdf050e09ec16d82748ec70b0412b84ad0ab21bd402680d518f61e0c1be85ed103633ea3b0c6e713e21c2c3ad8691081630f23adc691160d1cf630787b48e171a4469046e79a161c2c0da89f10dce0b0412b83b11a1a1cf4324876b0eb51cf612b82c10aae1d6c256876d1f861cf41be804d15a11cf67a6881b15d91b9e37385370e7a1d6c3b58fbf237230b23adc5370eaf155c256856e8e7b1634561470b93e21cf40218b0318ee0f647818c390e1633dc654815d04720cbc774470b98ee2f8c5bd807f06721c2a39ec3d913e2155c686873d0a6e1d5c4118557095a15bc3b58fbf19221e445da47578aae1b9c39e88231e062e4239ec823155d1b9e5828f031875145e0778e8e886f2b9c01044199c6649e491443e187423ed478d43dd82160f721efc10b058207fc3ab83dd80e2057a1edd03d099105de0cd81b482630b04026411982624034348817702621a4c28b86e7023224fa0bbc6930a2e1fc449181310a720f841ef866102ee1adc26683db07ba12b42b887710e8e10dc49185550832247228bc6e712a20f0c28b46e7924604c429c83e107be198c0bb85570d6d1aa603790ca8d2f0b6c31d45158bfa19ea275d19f097e159434b90ca891704442c142f3866e0bca238c563039a06ba1a3c4710d52160a13ec0bf018a00820d0c5ef100904c6098881504fa248c0d083470a6e155c33184eb091614dc2b687710e8e0f6c1ee81b10fa610dc27f882c891714dc1a3855707b60f742b687710e8e16fc3f4843709fe234a1a3c6630aae14dc1f083df091620cc35b834503620d1c473448b8a6e13aa0d0c131123a06843498928834324a413e8923102a068446e848b095a1fc2245c48b09ca15c43bb872f0b0e228a245c57102221db43aa891907b60f8429984d688e3011c78988088343237440a892304fa068428a85830a9e19942ab866302fa0f841ef86e70d6e20241ed83dd091611fc2428dd6834309f449188150aae198c1ed83e107ba0f7c27e8471081a1adc0d08dd71ace13dc0b38d7c8dcf14cc48c44e5897e152427d8ab10252463c39e84e48d53391440445158b06153c28a88088d2f13e427d82788c8b0e6c1da45ab878247ba20cc91909f623f213ec81502621064497827d0d22237228bc69111e109f649487f10d2e09f448e92050a2e08a481f88828a2f14dc1bb84ad0ae21db43bb8fc30e5e47cc48185e10bde21941e5839301920e6c7ef88c302aa0aa213ec941008622b413e84fd126913ae1f083df02f2156435b446f898e053408f90e888331064346846f122e251c27e893f129e14cc1ed83e110121cd42f0887509d61db43bb87030eaa1cbc26b81110b0602ac312834b1ebd13ae4a78595100111be349868d11ed1066346894f094214d41ed83df0832211c23744198e96106226ac691037911c62998535120d0d1e29b866107c20f7c35b834d20b509f629d84d48263145c49185550262206413e880b0d26208429b856d07b60f743b887470a02203c21b87ce84fb04c436b41a187c20f7c2b684eb0ed60d1c1a286ca8263145c491813108e216ac46e8137028a09f43228537123205140d087fd1192424c4588647866e005a0d0c145072e151c34687f10c8e180400b8169066e12b42b887710eee1b1439780ff034202ac8c7885a8c8f23048498017066e227a322c5550c8e0f6c1ee856d0c8a1dc43a386a9086e1f8484987dc8d531aa4849850111791aa632285011139191e2aa864684fb155429a827d11c6191e462864507723a64453427d84fa237429a86450156463c451427d8a6a09f43f487e121261f74322c371066e13aa2d5c13108e206ea275c3e107be0ed41a6834f0d6d11c60a081b1105d09f61ed83df0a6a128c238413192462054098827d07ba0f842aa84eb0d521dbc2b885ab036223722d5c4ad0fa509f649183dd07c2155427586a90ede15b429b827d0d1a24a213ec9230aaa0f741f084eb0d521dbc2b685370a6a145c3b0872f04fa24fc483893907421cd4312886884fb248c2aa83dd07c213ac354876f0ada14dc40a87c70ec21cbc13e8951074238340d188c9212622c213ec9230aaa0f741f084eb0d521dbc2b685350ae220543b0872f072e12b40d0892f0742068c2a387d50f5a180444f41a18c4a0f347d683a1066e2112098c3dd07c2155427587610dce05e409881a1069e09f429b8adb0b56210c34989508b5716ac34789288b571a34478440d872e153c3b18583008e10342d588088a2f248c28b855b099a139c1ed83dd0a6619143238dd70a0611143ad8d348c8f133427385030a2e1914299855b07ba191c3adc56d07b60f841ee876b0eda1d643aa84eb02ca135a323c43d089234e2322c5330ab6198c1f083df0d6d11c632384708a2f145c40a875b1252191441c894f0aaa14ec1f083dd09aa1e7c45a876b0eb213ac09b81451b2e233a322c53b07c20f7432288350aaa13543cf88270ed61d642758137028a133c4144645836214ec26a83db07c2191426b87550eda1e7c3fc88ac8c8b14ec26a866107c20f741ef8837113622b41bb85550ee61adc3b58777069a1d643978644906f1fe42aa88370ee51fe602187f8906f0f841ee83df0ed61ddc3ac86cb0e5e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x158c1c9817d096608447258245029a054c0d388190012030c3ce858304320114165916f04ae17dc40d4245842201ac0dd8563072606bc1af83bd0596091400580c31056160a122c8090bfa06ec2b18211035e01ac1de82cb06be12cc1c981f7050e063c27f80950d061fea108c54f0cca06ec2b1839302fa06ac0d288090bee084400480070186117407685830a5e095c3e384c507160a94193804e842320242fe85f70a9e19942b1817d03ae03c48cb881900de01b427c84c50b9a07220ebc56301ca200c196406b837601ac2a786650ac605f425982451c96207c2a786650ac605f40d7835d07320ef462980f1101218ec2fe85f70392084441088090bee1ff4206854f0cca05f400481df0f3a1174028852f09de075c7e884b101020bac72d4821900a2062035c2451c96153c332856302fa12cc035881f829a054c0d388190012030c3ce8583043220242fb8273103711741c5852f098a013a035c4b30ac606bc1ae83bd00d51e7606186ef8072160a0ebc44d0b3e3bea035c54f0cca05f440485f7100a20242fb85fd01e20884206854f0cca19b40be82630c76072410888190012008c06181df08ba160c2978111007212e427783a10aae113434191531df6416c028876d0b3e0dc40eb87551fa21bbc0ec879d1f22135c0354211882e08442e648198266008405e8582902b1f4c404446984b60a3a122c469232e2024122880f8fc2202e8638132848b160c05e8281063603b40368063048911a60d5854f0cca158c1c9817d04ae0afc3e388010b060cb4263852f08d22022190c2d9064118ee262863a900b0064401c4c71c1520061c9921483ab02f40ea47f18a661fc23fec4a319711fe6299853515d51fc629a8cf483fb07f418a47e9808a0a3a24ac32f09291f86009800702651f1e0be82571056041c1c546ff826a1a4c1f246c1a0a620c2289c2131fc9115e1ee82b283ab030c01041d383a6075434f43e587ca342a071c0e30c261b042e843e5837a06ec4f884ad13e2144c66387c70dfe2f4c1b984570fc21fa41d083e48fd31fa43238c7a8fd3424c2db8cac8fc3340c299926d002e0cdc1998c7b05aa32b222bc9f117a6115c1f246ff8dfe1c1c67446ff895a2f2c5f385350b8e1bfc9368777077a0dc43978ba5079a3eb419d8bb518362c6a3eed0cb0ea32b9c213470786e612b429a80b30be21f848af851108ea1d4439787070fb91f861b9876d0eee1c0c39787dd84da0d2c31247ad823605c2136c0b30be209b2289c1bd1a1604d4289873513e21f1c66384ad02fa1f743f087ad0eee1cbc1e6833718d51f7618b87dd0fc314d467447dd8f5a200c64e47d580fe0ce40b947d38bfa17dc0e44513826a27c43e98cd31872010c63b839d03461cac35587350a261f1c68f8615108e18ba3e9c1bb0f8e331c4f884ad185a1f4c09a854f02fa0e5493885e106aa1f5465683b905a609d417d47d58b6e27c2186c1dd05a60c348bb47d39a1e31ac2ab837107c11f3e29a8580861b0d64186923304b2047c01047c78d1a04d23dacfef05bd02de89f8fff016d1d4e2bf905888af0e8422b469f8d3e1d4a3ccc6d31f711ac62ac86b10f31144e25685128f0717b42f78bca8cd319a4822477b877e199c12b9191057e474c064839302fa0d9c147857f182e01140fb436782fa0e4c06491d306da4a94147411982320d9a351c1190d451c7e08c871e8ea704643a9476182321dea3a4c1190e911a6608c86988d3f046434f46e784b2109a24fc081246d08ee040849e846f02048c94203851e40148cf41359a1627c42568d0d13e204d400ec059003a1ef209acd0d046e08ec37385bf1a1e1e0c5e989f1026a1d841018ce8826b0ddc8d081348f0730b411489f08ec3191c6354229845240fa2dbc333002d115e1ce8c3c846f08dc6634203877a199c8e38257072605fc60b881f06da159406491d30a9a461c3e092a506ca0cb4147845908ae432c2ff872100e2080a16ac7c1071e0b4c78a83c50c1a1424133c32d15cd08ee0de82378d2208dc68e86e713e2347c11d82d5076605fc2a1838322fa010c5f18c77070e095c1608e650db61efc33a85e11fbe0a64144804106da073c167826706720cbc5bd8ca9001a1bd216ac1b1150d08ee11b8d1d0dce30e40d889f1150e150c0218c771cca1b447dd90a91e3508de34882370ec21b9c4f881b1095a08ec160838714f601243b687b4847708ec29b83b314662f9c25685750aae1ed41fa8bcb0a1e1db45ed85e10da613248a18e71174a02ac08883850a420bfc3dd82fd176a100c089836305aa1cec161860f062108de34887610dce27c411b81b10b6d1d8e1be92aa8b6f12b429b8763151631ec2db87b48ec7155c2b7876d0da6160452184c917f11bfe25687628477208c2ab917d151508de25681b1070a14dc53d87830f6a1dac3b687711f761b4c7e18f770dfe450c738910705a602ac08885e122e648240e78237187a2cac605807f0e760cd4313823a846f16bc5bf8cad066a07f411b47b58a6e1eb62b785571a1d1e0e29b917d0ec72f9c2c08b908ec31a444f886e71a421d8c61d81b1095a34842ab876115120b0429c856f0eda1b4c264804d18f11d8e25683ab253e14e40d88a888dcf1b9c0dd47619512412c5f2475b80921db2385c0c906551b9e38586e70d22347a385c6e721ba06d44f887610e16) (ReplayFast.packedGroup 6 0x15bc3b58fbf0c92418c65141e999e618c40f4421187620b0412b838708ee39ec3799047042220ac7a3463584ae05f41c383b10cd20b04352847703fe09ec109818f03aa442c0a787fa8a5714ac31c836c8c63155c734873b067e2b649558adc8a3b13f428e40a98042075405445e58ab215bc3b58fbf15b630ca2e8c5590ade1dac7df9063180d16ce5648ac7156e19fc55e4529895a14a47b4861515f514a606d8ea48a3b009c34884ef0a3a14a4618806b17e91696563806b156d14a63058c3718421d8c5fb451d895a33cc27780270d221ac4679858103d114560a78361063d13be0d8802689c7046c360856a89a7046c2b582f10d5e1dda236c4a10b010cf619e8772880f04bc3fd440589a2397c06943c782ae053c0cb435584560fda18dc39b073a2692183c4ad06a908d654885af148d089e27e812483db010484f41e996022b5c0358b0c83b726a42c089e4839b0e5428a4027804e06f20cbc5d101820082092d12b12ca045c4df40a58942279a025c25b0519011e3338257044d00c60648601028d009e27e81bb008e009c018856109fe087c25a827909f2131c400856104f213e4294851b096a087c8658667072605f4273804b014a1a7440591190962277a05dc28d051601141b040478376009c0188667072605f434683c1029a0f1c0a9919f09fe13dc10f84b50ae21db43bb8fc30e5e02ec87b8047024a0d841b680fd050e18ec88d8f13032e092c2588984808f43dc27b8155029a139c30381330fa6076c0229213008d02ee01384ff02aa0f1c0a680310176147437981cd246a474c10f85710eee1cbc3b68fc3233e183c34687d30b2e07a42f68fad139d07a64f584651391076e1af809509620f3419989c6806313f401840bb87261e840cc409b8ab21b72025c5610332146c0dd827909f1011e12587748063009c34681bb095a13fc01384b509c60f1c8cf83930ae21dc4355804700623a5477c8407080a45bc2bd857d06be187a018c5710ee21aac27f8027096a467c30784e302a605340aa83c109ee13c41c9817d030a098c0d2804b00f221b404a9119004600ec110835f05fe01440df80310636026c77282df23da187c2d981910b3a1d9c37486ed0d7a02ec2cb846d0bca3e447c986370d3106467d08f9f1da63e3426985a50c6e076a025d19f008e05341e383c10ac2199c2588191078e08648cf860f029a0e4c0cc851d039a012c0f481df03da0b2c208863509de1a8431885c101e608d41838e848b83396c7288e5d0b82386a350ce4701e63a02277ce8b1d623ab43508eae8323183c1c9817d032214bc2ed845d00120964099836d0e2a18ea023c60f029a0f1c8e987fd008e1c540a344e389fe009c27181bb04f3467c13c90ca89c7009c27180c909fe13bc0dd80ab2196035481044e38ac213e4263851b09fe0e4c273819903760f048cf90cb096a12b4405911909c6200c154821089c70e4c0be84e70e460494271828106c21dd407e824a9017398c3f0806d01ce470c3bac2cb0ee920061e3818f03aa398c3fd44e58ab22ba205cc5ed0c5d009e0dd8027100202e44f684a10ae21ddc39789db09ca20164e187c7866e0f32272c7231f5a274205cc02710021a54402880b09ca155c4f387c701721cb2405c80b100a009c40089e922a61ddc39787c787421f1a405c805004e20044f481bb08de1c8c8a987770e5e0e8477d860f1016206415f91e90799206612b83bd23b20c42405c6151359201601389d48fa7275c4ec8f1f136d1f1e0d189bc8f430f1c0dd479d93ea26f403589ee892327ec4e1811b13fa27ec24889c28cff155c3b1463b86c645c22fcc5ff0bf207222e8c63b0041136e29b853313f10d7612b82bf050d009e4008026814b123c26d8492804f009c052818f032a1a548ef927086371e842b840fd800a48e2052c0270ba206ec27e86951c4611bc2b1854f081a160c93881250fa60a0427f84af0d060c6c07880a5082e01b42e640a581e203542b887710d8a160c2a7866502fa142488c80a5090a03f4258859f1de605a47c0431b835e0d74937817b223e0c6a2e8c69509fe13dc0dd83c702a6055427e840d0b06446425b86830ae21ddc39784b1196e0f341998c8c89633f440ec867f1f1107360a981cd06c202a21e3c0bd0961009e40080268637025410c4281877a20920d3c333066e313a035c11b0921009e0138694806315c436480fe804f06ec2a786650ac605f440485f7100a13fc341880909660e4c2a784fd00d6009c099819906360a041e3803116e9009e40485f709fe1a0c25983930a9e13f403587f10376069c332866d0ac605f413180090046030c3ce845d033214bc2428111008a12e426280510fa616cc01381ab1006095c3e3880b054a0c9a013c1af04320ef416582210ba23e7c72c8fa11efa18dc01345d18ae21db43aa87670b3a1bac3c385d103b2135c68441a78a9e19941c9817d02aa05340a981a709ea13f440c800908ba162c16f91ec9017153c332839302fa0e2c14782df0bee131470548038fc2465c405406b80d6200639a86948ffb054c0d281cd0c770d8485d45fd8c2a307a277c4a90946336a035c4fd00d614cc29a8ce68963030c0e6406b80d61a52108c257072620ac0cc851b042213e21afc257057e2002108c4ff0421091604787fa8423433c13c8ff080d701ac2a786650376)) (q (ReplayFast.packedGroup 6 0xa544d6435da196467c0a98f3486b307e402280410b0500de01b86ee85f318240c68f668563273c024895e84b71584158868a809b0554275401189fa009c00882c1009a009c00486930f3906467e18190844f485c2eb41db83ba45940ed824700ce003c05e851c83b700e41ac91c483233b843cc418392fa261c4c7853508d9004627e84ff004e0f6400480110d221a4c26d8183012a087c25a81db010e433c0c8418392fa263c0abc6150875012e4b6858112f5004627f80110096009c0ab82c5070e0ebc07781a50d020c9c406836305b201b4107913d0a19055e0ab85290021055e01383d300220b141c385a100da3b0486e83e322ca077c0c181570ac603ba0abc15909f1004627f804b004e00440ab8e4b041a089c04781b50072474a113c2c5075e0f1c0ef824e82af00440258027058a00241c38157047e019c047913d0072087c25a836323a60be41138ec682af004401383e303c2077c7608009043e12d44ef84b109fa4452008c027009600442d040cd92f23e6c4fe4011858a091c31881dd011e00442d291d309fa1f82025c0cd01de009c1628387080e0ebc066815704b6022c04490dd036a0d74248804b047e0a1c1b1836b0a2a0c92025c2c5075e02241ae910d048e078402580f1082a0722248d1ed05b2105a025c3870d1e012c1fb85850c060a3212dc157004e0b141c384070922083c11f825b0ba2002434180270d263d244d6858113ed12460ab8027080e0b141c383f7064e14ac8364157804e0b1420380cd0b42055c127425b84b6187a0abc20d041e0e1c1d7800503c2077c86e8515098e1a641b681c905b2105c0da404b8ac21a2c0258157064d101e01382c50012101c2488e61047e2a3c2bd85850966029434986032149124627f8639001203343418027058a1a4c1238f4903ba13f4248858109dd18e63488026880f18e42d0802709663b0427d84068c73002405284b30b423b0400480270d221a4c7a483e303b63a6c25845a1804e0b1412640cd804e0b140048387036203340d285a11b2e1a04193836305b212cc0528f27213e04b4143823f0ff5168601380cd058a0e1c1d981b10d2605fc2d080a71e4e427c1468287020e3f6433d82748b4303341628259014203b2066c2c5070e0ecc0d886930ac605fc0d78e4b029a054c2d080cd23ba180c2c5858523da0b7c0ee9013048d03362b181af02a605341b08e4b02fe0d6c146828906da077431c84fd0199168634982c5070e077c318901307c615ec01b85a084b7096c3434699875e19a233fd05324bd19ee3d382de84e30b040ff821304e107b61608257070e07b231dce4b02aa0ac615883268c6b084c0ff43f38a720fca2f2c51921ad012e875804a8baf444c14882fe8ba31584345455195e60e9464d452b83be48aa286c5f90489105620a85cc8a1734042868c8088bb38ac33d404b8096187a0abc15706b90f1e1e3845c898f0d8c192445d864e0c9416c820d032d101e93183e286bb392c0da81d5031e043e0a7810e848b0d842854183898e0d8429540cd8aa203340c1913a83db0cac0f682888423036c61840eb95f6036c61940a78032002c8cb8470810f494c7a94009814e009c34884fd09fe00240988097036a43740438095096a12b407581a50ff50646117878d096103ae1608e4b01d5021e1d882c104ae13fc1c38087050a023c88481df06b9021e1c384ff00a60ec412b90dd06da04c40da8bc10c72158c1608691049a433c27c85e5029a1ed423b4009814e06d4053802709fa13fc00484b5095a0f6404380950ba2465c79385e5080d021e01384fd09fe029c00483d9095a12d40438191232e1794050812f048906461d98563035e41b42e840878442009c27f80a700120f6425685710ede1b3425a845f0766158c131800700463c9c06381df035e17441088051026e01e401e81910ece1674378902d02de3dac0438f5c8013009c27f80a709fa12dc3418009232e3c9c09783d9034a117404a87fa88bb3c9c12280a180da018c1264009804e1a44078869309fa029c2a884ff0d0612dc1d9856302fe014c1ec81af09ea0284004845d0bae4292050c563035e054c047847101420862318c1df048d188e311866f0bda29da2f2c1a50369037e1b1825901bd09ee12b835d04f642ec0ef90b5004106060c090188ba3086406380c10b4b06d41e984708b431ebc145452980c639d2053c0270d26029a277c5710ed63efc277855920c62fbc604806b181d13be2d28ac088b717e414740eb87620e1c23b81ff01d63fbc7f686590455105e12d802108b602a2075c3b104ae087423b80130f69029e013869101d604c471184ef01e214a40d880c923a61f042d080ef023e029c0cb91eb039213fc25a8219082e019c2e64529896612b407584fd19e6009c098869101e213bc0d880ef0a522afc2f28f450ba1175654f8581152914760ee90511fb113be1ec8026820f0a342d6828681d705f4013838701d603248e983d307b213bc12b832b050e09d408384fd105513be075802703620f648e980c909fa03bc3f0821189fe446425a821881d7147427784fd01d507a61098157064d03ae25984ad004e07a41d882c104ae0e1c31a9047105603ac14281570ff503ae12b80eb213a0024143828d1dce16b430185d51f5107a667984ad004e0ec416082570d22084430781e90ab2) (ReplayFast.packedGroup 6 0x5fc29a85c70eda1dc43a586c50be211d407d844f01aa14bc90e84bf098a409a320c1551f5518e60d889d48ba306c40088bbe87e701740c6c6930379017602e8695036200d202ec0110c1203440c683f30166028c02e8473816617c452243f3802206341f9805d145602dc5e243f3802200d40cd86390aae11cc51b80b107e613f45ef4473802202dc517418d831a11cc2fe8557016a028c4fe447392b2267c4d085570a1d0ade89f8640847725647328992837f155c666407b86ee4aaa01ac70f094200d4008807b156a25ec05980a30e0e2c34071c69315c901ee0138011037e14d42ab856f0ee21aac362876d0e961c0c14982b70166437c2f8826b01fe08ec23a80fb0c5e18cc2ce807b08a6038a15bc011155506fe29a85570ade1ddc397876d1f8625ac917869312e20e843124035814a00d40dd8027002206fc29a8559056e15ba0dfc5590a6a15bc3bb872f0eda3f0c2f989a10e361a4c4ed4035804e174401a81ba827b2efc5d881a322f63eac6cc8b0e806b14d42ac856f0ed63efc42780d71f762b6c09c813d22ae418c3b886ab0d8a1db43a5870309ce1a8405990df0be211cc319826b04763cbc0df80350d451a8600885350ab215bc3b58fbf15b604dc8318bb11b322e843b1869317ad17460dd80110ab21a4c2e8469f840e092a15bc4a30ed63efc2ac906319461dc435586c517b202cc86f85f101f618bc5ba80d50c1e0ada0cac5f103291a763b989768d1f265c4ec4687953a1d945494683876e422a340d11305f919f6552876515b9196e5498ab50922196a33dd10f0b05196e2c38aa28c8339948b18ba88c271d8c52c4319a286458c5f641eb866a0c62013c1eb183e184c0f580270a6e18de3498cec8c3f39945cf461383d6009c05285810d2233ba288c6931a010a765f98e65147d07ae05281ea852b06c44bd41eb83d60a742888295016630c4051c53501450a5614e801103d6009c34882948a230a7400881eb0a6a009c2738991172a21642ba85ed144a1a445cb85570b8e4aac3b5876d067e3efc7e190551cd213f483b86370c22184c5c786410ec21e9432d8c910c3d0a760f58535004e1f3c28886b10d2218e47d28b0d053a06c454846398d2200445f68ab50aea06c451c45118f9e004434889fd1342144494d81b124fd18c60d8922e8c3f06c45504295852a26c22fec5710eda1b4c2fe461d932a1d944e745fda2c61d944b345f393fa3ca44d045d7961a3ca455a45d193361d944fa45c38aae2bea2d6cc431e522e5a2d2c83f0ec628ea2d0c5590a6a0e946598763189d167e586909715ad15de39b8bfc8a5717247ba4529806e023a28ac3d9049907ae3498026816b07ac4b480b5134114464b4829d134114361b98377179d13de0b383f8895703ac4fb40a986c202a2186c39306190bde1c88816810712ac04141c78b5a071a10fc4ad043d09e627b8278814b12b405240fd85ee03f227ac38d1e3913be336813489d7004437f44dd80c6442a263c2570d4912461db8c1a86ff0edc26e422f87b208ba188c3bd062102be1bf80ae88db157430e4467873a0e841cf8ac888bb0e741d089b2887700444cc44158a6e0ddc1da4027882a009c25689e6882b1284013402380461a8a1f8c5ed23e50fbe3128b8c878f0f848a383710bc2151c631430b87e20fbc34f42f9a07e31ba013c02703750a564c889ab078e26ca051c7651e5217cc2888c8e80bb49046608cd914da2f0c2ab830a804f0a5460f829500ba028c1ce802717921c04676429580ba028c013829505f22e346198c31078f155c3b242f98a6a10541e3856f0aae0be44fb44159a2a164c5eb4295804e028c02e8295171a30c43c089ac880f0dcc8d54295804e028c02e846705290f1e8ac8776852b2f5c1b5872b233e1aac307829486273eb45dc405d80ba028c0138313183e33bc2ab8bc906e60f82189c02700ba028c29a8313171a164c61943138a6a009c02e80a3078e155c2b787770e5e0dac18943c7878e27da1b5c39d0c490c4e2c08bd880bb01740de40a38146004418989d4814732e429a81bd00ba0dac60a405d872e158c0bf801100ba1a2c0268e4b1e4e028c85382251006160a1b5c58119990a562f8862e832b17b45f6415980b2340202ec05d014a017400882c909660a5434680f11ed203be4d6861513ed017625680ef00ba004416484b301e23da460a8615199903be02e819501de00443469213059212cc0ac84068627332c1b58c1482b33db47a1831302b23baa203cbad1912320c7d28c0080bb00440ca805d01aa0b2425980f11ed20f1c20385350bf9101e3ab859324da1dac5c683430e1246b21e3ccef0e0e2f6202ec0ef1e4e139c33e9213059212cc7a18f6d0b860564775831300ba15dc3d586fd1ce6088403f92231c710dae65c8fa5177d0d7693689f685f334545ec878119dd065627f8194852b12cc16480a505f106560de81bb0d0612cc00882c9052a065434683970a9e0d7401b845d01e23d847b48f5d1eca10942cf435d832a1a3414a80f10d0612cc00882c91c723d847b4859f085a3d920cac17f00220b2434a92132196467c0ca8095102221b20cac01105921a0c25982f900a608640ca8e8d09e90a56341801105923b041ae8695052a0dac01b90fe86d703c434184b3002208645e6901f00b6429214ac0f109660b247528f431ed2))) (q (q (ReplayFast.packedGroup 6 0x122a0f6c04b0d2906561af800d098d03ae29a858c816b42ac7d38132816306f4025c015009602c437f80b501d606c434985350aaa128c2b5876d1f861c0c2eb81950bd20d2c19f867504da2fb20c4cb850eca2c82075c0b5002a1bfc2aa85350d261a9c2f940b5802a02c437f8535016a128c0f6813101d606240d88535040a0b140ed41898a6a15542b6876f0d9a0344608802703622b7a075c131002a1bfc2aa856d0ee21b140d88e33245201c4857815b09ea062407591be83db06c429a85550ada07b43b68fc30d2616842cf41ed836207b434985350aaa15b43b68fc30ed63efc2cf916d1dbe035411a84c717fe1d8c6214235967e1d8c5c241ed836201fc34985350aaa15b43b786cd0eda3f0c2cf85e902820cfc0b983392556320205ac535002a02c437f81ed016907f619a81fc83db15543b181ec840b2a7c1d28b4c83132cc40138a9e81a3051426240b5938606c406840b1802a081425180b1016a06245458a390aaa1d9411d41898dfe453c3b686d30d260c62058c205094614d427585550ad61db43b886d30d8a08d454080b1227e41943498b85058a062211ac76d0da61a4c11a8613152108ee3498a90846b44fc2854205802a25a44f8914f0eda3f0c41f81ed8d2627f2068c97b004e04c44d9404b81a21a4c02540df8ca61d7a025c1b101be012c25180150dfe14d42ab856d0ed63eec7068099071205f433e83af0b0207040f682d31e2a397c17d80fd04ba003c109832283db128c29a856d0ee21b143b6870303da2acc56a80b321be0de4810868704da035416182510de907b63b28763154507065508765158d037e0d8804b002a1bfc29a85570ada1dac7dd8e0d0132037c09881c115ba1d8c56541c1826214d400a86ff01322be425185350aae005437f856d0ee21b143b68fc30ed63eec04c8f4d0ec60cfc342860f08ee43d406a91bf152d037e02584a3002a1bfc29a85570ada1dac7dd8e0d0132037c2c08ab881bf005437f804b094614d404c85810b66183471991252451012e25085350aae005437f856d0eda3f0c04c8631002a1bfc29a80990aae06c429a897900961d8c098896e81a31a4c06f85570a6a15b43b68fc301a2128c0e089591e52259a0e0c6d30382458c4cf40d1861214d42ab856d0ed63eec70680df01a207b41028609046a1d94517423588e628da102c5350aae15b43b58fbb1c1a1db436982b722a202dc81a81110a422ee20f6c5350ada1db4369861d0bfa08ec4ac8205133d037e34984a10612155c29a85690ed63eec706876d070e037c11a82c1056207b4532813106a107b605b813103d908d629a8235051a02dc2c08c0e851b160451e42358b02269206fc28d01be04c411a8a7f03db155c3b18a52808304c41608257070e0ecc0bf8299065607b4144836d0fa242cc263804105220f7c09684b30ff508d605b86fb18dd037e14685570a6a15a43b58fbb036a10ec06f84e50469037e3b786cd070e0ecc0bf82d323d647b43018d97026e05440a580df058a1434088816f00fe1634509450d85a60e1c17e40df86b645dc06f91a306c113962ab85350ad21db47e1858d0b4910ee2ab85350ad21db43699151016e0444290858d0aed0a362ab85350ad21db41c3843b058204c414689670ec6257221dc5570a6a15a43b6843b09ca13de2c089b089cb3f0c41f443b8b02256a1a8c0b70df63132146c5bb00922702145c28d05160d8c12c81df084e0c92184c0150dfd09a61bc833903a20c2413480ab06a219ea0c4c1dd0a3a062417f435d9cbe109c74c419d99963ca45df4099875a17a2013c3a90bd1005600a85d100220674346850d014a009c179833301310bce4e48baf003a3262013c027033a00442e884f7002a0bcc1ae8e4a833b174400a819d09ca13f421d83730c6e18e64f685b7193510ee008843b0b6e2eba31bc5570c6e416a272c3a10736326a0cec0110ba213dc0ce8015004e053c0dd8641097e13f427283a10c3f005c4f644e58c3e33ba179c4e50d1a053c27e8639073e2bc457582f3159d18e6679850d0c720cdc1da4639973e4a2c633461f8aae187c6308337076a18de2998ce6897f0cec19b8b3686ff0cdc25f41ef87420e7c579414f876e05f41c7837f05a6388c6cc81e90cb207240a782fd03de008417d825d01f9187e1b98371173d17460ce8015197113de0ce81bc84670dd429c8559073e15b41da84f7046514467328c50897f0ccc622419d8d2212fc0088015033a27b45e881b114ee45f428844c580fe0cd40b944bf833a1a44008801513da2bcc5e88559104614420cec0150aae02940ce929b0c6d0fce2488b16833b00445e4419392c239944dd413d940e399456740a3833a15c202ec61f145900d619787ac802b029402e8027006a1a3434880a3002a064c1ae813c8327028c725813d8e0e14d44e5819313e900563468011027a00541aec15504b504f60088e4b002b2f5c5d8839b0029028e0088bbf13aa02cc0518cca80bb029402e813d07e61c1c1f983730a6a0d7223ad17b131d0fce0088bd8827b017429a8557074215bc3bb872f0c4a04f402e85350aae15bc3bb872f1f5a00445d8413d80ba00d429a80270b26055418285350aae15bc3bb872f07420f0c008813c81f70dcc1b8899280bb029401a83f303623334013803500ba0fcc2e886390166153c3328563077a) (ReplayFast.packedGroup 6 0xbe62aa807a856f1a341ce81a300f60be41468fad19410a36333830d099e0ffc295919e84d715542b6422d830200820cec5f10b2d060e1e08457219502e61e183e481530e740d14055809614d400a8055094602e405483e50aaa15ac3b68fc30d1a067205cc04b0d1a012c02a810309d602a42aa8535094615ac3b886ab233e183c05c8cca80ab01540258015015227c4346818283fb0444093812102e204dc14041838a6a15542b6876d1f861a3a081c0a9037502c60a2803480ab012c29a8015030602c4054823507ca27142aa81450ada1dac3b687710ede1ddc38b87551f861aac36684a10d1a27642f68f4d0cde0cfc1a0834500aa118c4c1833502e60c54116863280ab19843ac81450aaa1f9429a8111025205bc4eb84bb0ed23f5431e84d70d96040c02a865508a2114c18541b7874607f20c1c04b0cce02c4169818302623c843cd817d036d060e0258535002a02a44f889a7004e25c40c18565077612842f691a70b2d08d605481bc83b71b4c18041838d1a2762058c04b002a02a44f88555136e1a343b189d881531a44025c04b0152060c15b80b1002e0ccc3838bba838f069c1e641899f5a09aa058c2b70096060c00a83c307ca128c2b887770e5e45ec2aa80b102fa02a40e3828d05a60e3c0dd8189046a09743ed868283130c640c441c7856e012c00a83c303060f9425185710eee1cbc3b68fc30a6a11b405880a9038e076c18783198a9e19941c7826c861f16b481f836b17d9076e0ed87c717fd0ade025818301520adc00b833319450ade0258183002a0f0c1f284a30ae21ddc397917b0a6a11b4058817d01520adc18b8afb032a191c59f42b78096060c25185710eee1cbc8bd80a9051a4814158903f22ea03ac5c242b1a2ea2cc2146c04b01520a3414bc33718e10a360258017030506e623381a2830702a40258535002a06e40c189f10aaa15b43bb872f1342101c4e8426b97760dac6084183878614d40c1826b07ca27442aa8333028a15b41da876b0ede1ddc1a087170d9a1cbc18a817322f607ec03c91c3131d09ae0c181a70a6a27c42aa83b506e2270a0dcc0b10152012c29a8015037209ac1c7828d13e215542b6876b0eda1ddc7df8fc30e5e49ec4bd85f30cca45dc12e823508e90a360dc853513e215542b687770e5e26841b589b284d7005402580a90a6a27c42aa856d0eee1cbc40241db873a0dac0d18baa838f2ad41b58ac8837314d44f885550ada1ddc39781b922ea11d20dcc9f10a6a15542b6876b1f7e49ec3bb872f0eda3f0c0be81b9076e095c4bd89c3212e27f41c582d922f6263c0e0c35f065a131a0dcc9f10a6a15542b687770e5e270c22e81a283070e6c4e840eb85a60ee40bf838b04b20e341ae40a980960f0c29a80150372060c25183e51d0e164c32980b101522ec400a804b0372060c05880a9071e171c3bb872f22f61db47e183c307ca14d4251859308da0b4c07581c10cca153c9388ea904d6124455041c185a60e3c0be853508da155c0e083b91b2e410c0a58151056214d410241c18cb60702054c5c70eee1cbc8bd853509460f0c1f28e870ca602a40758c07168a0afc0ed40a9871e05f42e387770e5e0f0c1f28535094611b416980a90cca153c790917524e248cc14682fb0772071a054c3c307ca14d4251846d0b8e1ddc397917b01520b4c0be8557062e47ac14b807b158d0a5e1699233071e05f41dc8d9723da410c0a5815106c219a435f81c9041e2cba054c5c70eee1cbc3b5870907860e8435c834303760b4c919838f0772365c821814b02a207ec1b0829722ee035429680a88307012c0c1853522a61ddc39783a10c4a266a158c49105f63c5472f874501f909b61359270840b0fc45ca4183809614d400a818313e2107432989ca8307081433281b9009614d400a89f10132454c3bb872f04da05f4790828d061a45ec0c1428d8a6a45ec25091750ba909b629a91530eee1cbc3b686d322f645d43f381110a82255a102c55700960f0c29a8015040a0f9420e865300f6273a102c04b037214d436b817d040a0c5c25084f684771b9c6cb4205a2a620f43bb41b9809614d40dc84a30b8e164c3bb872f0b0e2e8402581b90b8e1ddc39785870a6a128c00a83c307ca3a1c3298c470b8e1ddc39785870a6a128c930860f040a43d400b833b167108162e387770e5e161c0758bf483db43d459e41b980960e8429a8015037227c420e91531df6194c3bb860f0e5e26d40f684a10b0245ec4d190f512fd07b68a987770e5e0e8431289928097012c666801500960f94102823b03da27542e3876b1f7638340588c8510120e4433281bb04d745dc2ec901b20a108ee102801500960f944ea85c70ed61db43b88fbb0e061b147068bbf047632144ea84a30b8e1dc436290df0eda1c0c1db826d040e02ce05985f104d63cac07f426d8166128c1668b3306f217c413685972042094479e423b8946437c059853501fe01e411d82c90be2459c135423b8b1a2c9a11ac2d3061e109c85842058a6a005402583e5013202c44ea84a30b8e1dac7dd8e0d040a32141c9817d05a60c5c91991eb046a0ee48f690431d3201c40a581d506c245dc1c580050a4908d62c08aba840b005402583e513aa171c3b58fbb1c1a321402580b113aa171c3b786cd0ee21b1425181bb01d630540ca81ed18a62d4c03f8831087e)) (q (ReplayFast.packedGroup 6 0x3a3a06fc61508f502e61db8207221901761be8352808f05f41c9804680ab45740e584c300410056001868d0172037c0258015026a0104075805513d616dc6604055802a04d402580df01720104075853704d61db43bb8fc30e5e119402e804b01be02e400a81350082015407581450a6e09ac3b786cd0eee1cbc23289d301a2274c2568b5103ba098c29b826b0ede1b343b6875508c60444094816f1976020425984bb09ae3fec02840eb8aaa326464185370fbe0ddc3b687771f861cbc8f986b922f617846028b4305e60afc23540b980061a3400a86ff0aaa037c0258041017231146338c510a6e0ddc09e40b98dfe02e40a2832f01d61934396874f022903ae37f924101d6274c135876f0d9a497c2808cb4817302e4641413d86fe1912075ccbd198231443a68cba81bf000c34680150082000c02a813d02b20f941c7866722ee424c0258cf304d61db43bb8fc30e5e064c26783ff0092467c15685c91eea03ac8f985ef01bd064e02a813d02b2424c67980150082000c1f2826b0eda3f0c0258cc1009201720acc0030d1a05620c5c17d008e0b640e04159808204f402a804b002a04d408a876d0eee3f0c3978cb902b2062c633864713d5062e29b91f282b305641e684bf066e065437c415982b22fcc81f8c6682b30cdc0d1839d002e26aa09ec041037504561358571095a3d22075c049092208d206fd03f22f60fcc5c5405d80b22ef202ac041037901268cf83ff0b920b4c0bf83bb0cce4a42020c6910007012c0208003198618e40258041002a33ec00186950cca330c024805514ee017484987f104d61ddc397917b16de0c3418c405d8082012c0018cc318d20cdc30f40558096010400a8cfb00061a546618539229e0dd43b686d30316399408887e718d1012657981ef0b4e08cc2f48c6914ee424c3f840038d260054025804119f6012464d8d010a6e15440d88d010a6e09ac3b68fc302b22f443b786cd0da61dac38b81450aaa244c53b8623067a39c48a1910700aa044408a80ab0bc217ac2f18c6922e60cac5b78c2901a207ac32886550005012634980150096010467d8d010a6e09ac3b686d31f8605645e8804915e606c453b8e711cca04442908c6880930e1c29b826b0eda3f0c3b58fbf02824534013826f067e30a406a867505821784024835b04e229da020c05d008200541f2804b014a325205cc37f002e2722052c557074e194c06f85072291010602e80410cca02942a78397017204f40c980eb04d9064e020805d0096029405c813d072e155c0ed83a1032614cc10289bb0b2a005c2568777097e0f1c3978bf30c4a06545cf4205866e005c4f3419384d61ddc397819283b7012c65c413d809632e41d0813d21261e8c3fc826b1df61ddc30a872f157a45ec2488a98827b012c630804b0b4e2ba205cc05d002a0f92052c30900ba0104332804b014a05fc1dc80b907220b4c8bb813d080a3a6205cc04b017214e453840b984d61db43bb86d30e5e02e40c9c58718c102960c987e70222029429c8a070f4629a2052c0a5013209ac1fc8ae08327064c29c8a0714d2169c5284193814a026457083ed159d04f655885d905f609d480d405d8d2601060258557002a0104283853719f20174920823b19e646cc29b90931e92191c633405d808201748d940418d2a010402ec1b10279010600a804b027a04d4135876b1f7638343bb872f0eda1b4c020819300ba16fc641419394ea33047328faf074218948bd8c6702222f3c2318b6c80bb3f0c369817f0b5e01642df8a690172304c5de82d31e420e3400281da80830054025813504d61dac7dd8e0d0eda3f0c369804114ba32648a18731220e16bc0558baf0bc20cac60240418096005409e813504d61db4369876b1f76010453a8e65040a16bc6338131184d0106025826b0eda3f0c3b58fbb02fe155c2d7805900820e140b08a2d062e28fa020cfc300960164369801500ba064c1c384ad053a0b0402080490bc229441be8ffc827b012c09e853719d904f6025813d06120264578829f0b7e2b8214fc099009609ac3b58fbb0b5e2af4578876d1f86016455482570726383456c83b70ee21b140be8557002a04c44b98acf095a0df47fe85e1053209c41b680d505b246fc0d98fab153104f68d9804b053e029404c826b15e21dac3b68fbb0da63f0c706813d0e622b64554838d02c10a7e8d9804b002a29cc67c8aed04660a7c65e42b787b23ba214fc3830886120c30a8783053e308a11dcc9901bf38340a280de846b2f3c1b58c26840b2f3c7f989ea833b03f4081c25d004102e62888a68814b29dc04c8a0680f70e340bf83b905a63c5472f82fb047603f202ac32f0af1012e29a801500aa0f0c025872d0e9e09ac1f2404b802a012c02a807b020602e42aa868d040a029417c819d06260dcc8d587070c390676052853504d61dc4355919f0c1e45ec0ce80a513362c7c00b84910c5e0cdc37c42058a6a09ac3b68fc30d1a08d429a826b0eda3f0c8cf860f056e0814250819c856f0dac5eb42358a6a0fc203dc0550a6a005403d872d0e9e09ac05c407b802a012c02a823502061a3405c8555056e01ec18087c7072605f402382570782199c1e68fad067631345a591c706be0afc1968182860305f43468195062e0f3419d833716790ade2aa868d056e0be44d880171f5a0cdc607828d17f9) (ReplayFast.packedGroup 6 0x86a182c157003a25ea163c15716190ac602c8a9c84e3036c4fa423b8a66055a10dc5370a662bfa06fc5ef0702037a0b0c5370a66341a020c4ad12e900965fa801f00921a4c3488abf004a30c429b85590ada0e940208c1104e2026427540418eda1dac1c283af05a6058437b8a48804b010434980250a6e15642b683a50ede1b3410d84eb23a6050404c811102de26cc608807f0561086e2ac85370ada1dac7df821b15b604dc71989a510462e22012c5590d26310c4d880250ed61dcc11d8c3709fa30ea012cfbf0fda303c1d7802484e314dc2ac83a50ada09c45c487c30ed909c65008a470db228f210dc9b3172e208c62140498376007e00f821b0092012c5f94049803e086c4d184ad00920ecc1848bff0aae09c45fe8537253615bc5c3876d0ee20e1c0d884eb0da61d1c51d9295014a143c738914317ee2fbc2f08111015614043dd8bf107d6020c59182c5051509c634980488437012400f830900061a4c1c28271136626c429b821b132200440d8813512b609ac052876d02c2269210dc693136214dc02c87bd0e9e06c44ad826b043613f44f8427183621a4c1c282c709d615542ca876d0ee21dbc3698fc30e8e1b34185830d067a06440b08e712286441c16281110156178418282710a021eec0528c0307d6020c592430d9886029403d8c0e86172924052807b14790b1e16385950eda1b4c8308b8c858f0b1c52343098d220122182cc1101a22cc2163c01d1449012600f8049182909c660480d11651086e4d78271136502be29c8304803f007c34880af0092086c0de408d94ae208c513401f815e0124629801f0d2613ac637853704d61dac7dd808d095a1604638401f809202bc6298693003d088e126881320d902362d789c2803f02bc1118c6f00060124629808d058e007c29b821f096a15c43b68fc307c60f641238067011e442401e81470bc219d48838381144d0b1e11180af011a000c0248c53003e168c10f84b518ba0a7401d9219011e49d40a3429d8962433c28a401f853a12b44e1801f12b90a7627f8571026a1dac3b68fbb1f8616bc5d5829d14b1088e0578049043706c4629408d809202bc62981b100062ce416382230d7608bc04a8067178e086c046857b0b0a00f4302844b028d088e111809124790c1e750919e860b12b41e742bb83ca0bea0eec01d145102be057869103b90a3691e82231cc60a420eec0af00920c1c0de868d1996005429b82bb0aaa09ac180876f03ba474c3668111051a0c149098145246205ba183c0af00921a340de830706121554146c68d190a0a341804309826a16ac6424307809202bc1829213059649345a9430193aa332c4118bbe857713ac15d42f993062c4c4118b5685772754665801d177d05ee4cd873113e902be05780490576333417c817b13a90be634a82bb8362258c15d82f38b2a1dac7dd85ae85cb259c02c8958857706c4540429f895215aa129c081095203fa057c0af000503ee3a4871f097a115435b40af815e007e1d58539003d02be4fb829f1a2a152c39a8bd904a603ec057429f93ee12b41c1917d07ea2f6468484eb0aaa453c7fe876d0ee217843698747228639c405581110f7645cc1f583fb16ea020c671429d80b20a720c4c9fd031212b4230429d8aaa412c4fe42758096319a138c5570679096612c90ba84db28e47068a28845314dc9458ba083132a445f6906113f905ee2c683070a6203ee2f09270809305ec4d6817b009200541ce818901f60e5430085470d1a26fc4e18533003d03ee1ce80fb07961c947dd85af0d1a270a0c4c39d002a152c1e187350d1a49c42f0822907ca15541368189134225a41b982bb20b602ac299918f13f506262aa839d0c2a02941f081891df60dcc9429093132908a600a868d0e6a13f44fb81898aae3c6c1f087cb06e61d3c3b9899c82f7012400a873502f601245fa84ad002a152c332817f07221a3493885e10ae21db43bb87030e5e08a45cb818906e61e3a114c3a107dd05ee02480150e6a01240bd82290d1a31c2114c4ad0aae163482b83e10a6617841b783730a8e2e8a0bdc39d095a00542a5868d24e2178418385710eee1cbc3128bd8809301240bd8229134609c44c884eb046601ec4d242718a6e4a2c02c831b0f7a1c8c3a7826b026908a629b839d207e4a2c396874f04d613ac4cd417b80920ddc29b8015078612b4936822904e213ac0088555046615c482f8ffd002e1db41cc834d0bc20cec13a817b0dae153406491d3053a2fdc28184bb0f6e113c8f2429d8a0213847ee417b8cce01ec59281dd02f6414416b8367037909d6608807b17fd09c611480490a6e0ddc256926d003a0f0c0bf8b97170e199c1e08565037a0e3c138813504661df45c442718e4616dc5c4422984520126637804913e909be8e986cd1f91089627e83e4809330c432e82250092005c1998ca0844b19742b2839d095a05fc36b838f0ae21dac3bb87090e5e18947d68bb9044a1a2c307813c84db14e43ec423b8f521e7c60e8501186d08d66498501194d08ce199855507361052102d0eb0af63fd20f7c37d0cc20b9204fc57d013d04b6003812c817302e40e441eb8282085a0f0cee50d15076e0a384930806116401041c5872e153c796835883870d8c0e0c2d70fe5064e0e88b4882b30784127413d84a223bc1fb41158386071438e40eb81b6)))) (q (q (q (ReplayFast.packedGroup 6 0x1e0de83d9037a002c1708027070a048c01d800b070a0b84013812300b613f437f80070d22011c03e808706c6148c1888fed1fea4634055855500a615c42b684ad2509021e02d83bd065a01f418d828080fb016c1de817f0576196417e82fb0c0a03f412e80cb004246348e685230c360a04916833e800f002c1708027070a048c01d800680b7100c095827f0a0212d4871403b870a0ef40bf82d3078a148417d8e5f0339001e005869109fa1bfc1a882e1004e0ef41c2800b024613f434885710eda016c1b1807d000e0cb41888fed0385001e003812b100e00ec28084b50ff501f616b836302460ef403e832d06220acc0818fed045649d48dd407d880604ac13f87ba80b70b84013800b070a048c27e804723b638c472f831908020d741408501096a1792023c00b0d1a2ac434982e1004e0ef402382cd060601f402d81bd202e463c094881d214e0bfc1b18f2480fb002c3498047059a0c0c55885e105c2009c0c6881d0a02003c1b1821f0b6201263078596808f002c3468ab105c2009c0c6918f0252011c02d9267202e012418183d504be0c42024c50505ed011e0948ab107220ef42f387c1010e070c17e400b80160052007c60d04ce003a01dc29120d5002e170802700160b5416981bd070a148472f80d31b31002e1708027077a05fc00583d9037a0e3c02487c10076095c39a80c923a60afc60b80fd0d2a047c8b78565008e0a042fc83dd00e618642e6403b85c2009c00583d9037a01241c783bd059a00ec2b280af035e0d4c8cf8077877a05fc15182a7182e092c0f284108077002c1ec82cd05c2009c0de87c10d2a18341968ae7001e08242a692710bf6012437f838f077a140c8b5808900760d8c16b82f5057a163c0cc807708fe06a201dc2cd037a1f0417080270c1a0cb4573800f0092140c8b581cf084208242a692710bf617d42f0866504420e3c22f83bd02fe0db42688251054604440c7803b077a06bc1a58523088210f4247403b826e462c2e681c907fa12e401d807d0616272a03ec9c5014a276a01dc555095a15c43b5876d0ee21dbc3ac87030eaa1aac36684ed0c6605c40b7807d007633141858489176500ee29984d909ae42dc2cc874280170b84013800b0cce1a440de8049015e060c3cd803a815f199c1de80e501ce0d64157919e80770b84013800b0d2206f4024818315ce1bfc1c7868d00760ef40bf866703060db4865919f05fa0ab489c824c8077432c3488137071e0bf4088850900e20a342aa82f907a209ac3b786cd02e247a41998b4b003a2c42005c00b0076139c281408781ca039c007400b85c2009c00580e501ce021c0d887c10a121a5439f84d0810f00ec1708027037a04c434980870156002c1a1876b1f7606b407280d5077a05fc0808227015e12642568113068102be1a187710d8a1db47e180af237e05ec172400b85c2009c1de800b036215343e08ae70d2a49c439a85fb071e003c068820901120932068c1f51c6241440e0400b85c2009c01d81bd02621a4c04380ab01a20ef40bf800b02031a4c1c281310202112c045808908921cfc0a386590f9104061c2824d067e0f8c8c28209000a078c39f802105ba0402043cf1904d6014e3b68317068a014c052818900eb007451c405383ba2992005c1bd0d260e1409884e7077a0cd40d785190a46002c93a8ee323ca0bfc03a8e1480170874081836304ba002c71880cb23c900ee16382e1004e1bfc02481bd0d2613ac09782e1004e039c02981bd070a021c01d81b6810f0b84013821f096a069406a8053037a0e1404a80af0ff6021c17a822e825f1bfc1708027077a48740a68153009206f41c284f10206088c105812f0077023c01d906a825f1bfc1708027077a48740a68049037a388c2b1817f07c646140f1878d03920da4238812f00ea177c2ed80d1090e087c14e8f530b8205ac7634103843a040c1b18e5e858f13fc37f40af94360b1c0578b188207040c10e435d900e3ccc0af807124790d663e0871286a7090c90741a983520d9417e4351819a12b405289ca869708240448076862f3f0c3699285062e0b921a2c76d0da61dac7dd85391fe6450c5dc8e0d17d9021e07383bd02fe0db434082ab010d060e1b182d303050d0e3cf914f14f10d064c08e0d131d0cfe105824c8633286c7bb898d0da60c6219ac385077a06c44038e7f06370d8c22b4319a0c23ddc58f4317a2863d044cf4113a47a08bc62c811308990b1e4c6898b07ea255a0dbc0e701ca0ef40bf824f049a0aac0f1872080e701cc18340d184ba42ea066c4ad13ed01261de846f0f820cb45738470804f0c140248025003e03441d48027229a3efc3b585710dca1f2c29b86930d2212b406640d18092007c18280d109ce064620c852082af09ac3b58fbb2449034600a8049003e009418286930d220b1c29b826b0eda3f0c3b58717070a03440ab8adf028a016455a9187141e06447bb82c5059e06dc54f42c795ba029458640d1843609ac16381570eda1dbc5808adf1f861b3494a8059141e2ad4064897b01a22a7c162851c86270164556430f80b22a92186c4ad139d08ee571823b15c90c2e19986cf1f59012e22f804a860b1bfc1828049004a007c349869109fa05841d4923b202212ac0778442861300744aa43058092009400f86930d220c24163801102ae0c1455a430989fa) (ReplayFast.packedGroup 6 0x68c054895a8373012405489b281c71a4c07141a3804a06c4071412b815230aa077c3710255038e07180a9004a007c4d684ad0ae21ddc3978587182902a605482f301dd055e3b687770da61cbc264858714d601ac53640ef8372068c05483ab004a007c024815701de13ac3a087c50da63f0c264869305c906e601281b10347012405483ab004a007c07787410f9a1cbc2c389d4833b13f437f4157a50a055a054c025003e01240d1866d00d603f4054819d026a06e40e184c909f61b4c3b687a919c5070e0248a808373012468440a9804a06c405441a3817602a20cec0490fd62a02071c0fd004a007c32380df80923332054c0fd004a007c02484ad0ae21ddc39780a9199902ee02486931a29026e50687eb1609011e27d8c188083012429c8533150900960208047004a13ac06f855709e6026c5508823158d026e2c6853715f1009604d8015008212b402380490aaa037c17980250fd619e4500857115721db43b787771f861b3439781b915760e241d7819d158e14dc1be88230cea2a842f080c923a604440908831152a0b148c880bb06c6038a0cec025009212b42b887770e5e06e40d140df808e037a071c20d0645037e0248afa813701042568047013613ac07180df004a2b0455085330b262aec349806b158d038e04d819d008212b4023804916022b5c0358571161a1ddc39781b901c5026e0038041008e026c0e1821b0b1a0094563812f1581070e0238041002a026c256873505e62b0455085330b26068e3498aba81bf16342998af4813715540248ac916022b5c299812f013608ec3498b0c8137012423382b88083011c024927f12da25ec78d87cb0e9e01042b84047800e068c1d680df008e078c27584f3013614dc618409b895a026c0e1801b1719078e02384ad07d2068e06f80491865037e0238f03008e102c02484f31a29011e4d689bd01fa068c0f180470a6e27d2023c4eb0b02011c06f899a83c7156478d87cd0e5e161c34989d4834703f430a81ea81fb27dc024c00709aa1a340d186910092080c10880fd07ca26f40f1801d1741078e0f18f310d1a08740d18017066618ec62640fd8092068c07e8555043e4a6c5d0421f83461a34637421192de2a8c00e8ad48407068c10e868d073e0842024c1e303461a4400a81bb01fa012410191b10f2d08760d1869118a508461148c6e83c7068c00f870e8347068c26a41c38422078a0c8c191013a46f20d1c21d0c8e088c0d1821d0d220cdc10f8225043a070c111421f8a6e068410f42238d1a087419b83cd0e5a1d3c0fec0470ae1068e275821d0346070e29b833724d209aa0d1c21d0c8e070c387868d0aca087400a833723a6011c2b8876f0eee1b3439781fd03460e744d841c384461c3c10e864709d604bc29b85550466070c13589cd135e1ddc0ca872f22f6262a111c21d0c8e1c3c34684eb0aaa098c10e837105c2136c4fc804b002a0cdc13584bb02360ed43b687710ede1ddc1a4839d0e221d5435586cd0e5e0bc44d884d702ea45ec10184311ff5087e035899c843b087c27e868d0d223314035821c8093474c8ae8121065a1f743bd919f0bc2012210fc6910d1a0f942aa83010d221a341f28555002a087c17091d3019204844ea84ad043a0df47fe85e10c0e076a10fc69107ca1a3410f42038782199c1c991d30192095c0c08133008a080a10fc691043a04bc662421d8d22332a105c77319890826161820722023d4a0f2c67f03c906de0db86c904a507d685e878b033107962aa829e83c709c44d841dd8daa1b3441841db8a023f720ebc06502b5074e62787ed15ad070e19b839d082904ae19b812a8383159434541b78a660a7a0d6c54503b5062e1c9818a835300945fd419d85c20c120c8c0c104b1062629984d283070afc13d417b82fe075a0b0c53309c50236046895c8257155c095415395aa074454e414f975216fc5d5414d8c9e074a097c41b0f3d04ae1d083b482530efc79c412386ae066208fca651e3e297a03ec07d1279044e52789b920c22e72081ca3910462a42080c4ad0a720dd493640fd895a26f2073ca591c1a292a069ce0d1f661932068c4ad0919032e4068fab064e0c94070821506ae1ec490081c8815f12b44cd400b9f8602bc398800a815f0164532408784fa066203ec663082501de4118a82804f15642e1400b939e0c3481a8bb8800f001c0dd800b05c204c4013405b8f2605d2023c4ad13e9002e00381bb00ee1bfc02d8007001614dc13583a50eda3f0c02c81911761002e00580770dfe016c023807d099a463c84985010156021c2b8876b0ee23efc36287ed046a08dc4e74087895a129c4f1407d828201f429984db095a15c43b58fbf15b61a4468d407d800e02641d281910d2232ca03bc00b00b6011c170802709fa053c03b8537074a2ec42ac8823139501de0b083a51941016e00381bb008e001c02d853700ee1bfc135876b0eda3eec7e1805903220c3c7068691156901de003869109fa2aac03b801d24fd01de02c87bd0e9e208c34e405b800e2be2029c7ed1941011e3498007037500ee1588a92801f0a941098436801706d4003c01505c2009c00381312312002a003c015008e002c1708027000e0e3c0d881290f8200ec16682fd001e0bfc1b182430b6201dc34a403b85c2009c0058047000e1f0427e81b10c1a207419681830d29)) (q (ReplayFast.packedGroup 6 0x311c01a8027004a005c1d080110036002400380490006007c25685710eee1cbc8bd862501a22c3a01ac027004a005c1d08011003600240038049000613ac39a80a5006a16fc6264035a2ba007c024800323a60484196800f0396095c1de8213095a0af42b8860f0fae1daa00bc009000e01244e180250022007c001801b001e165400b8777034e0cec3978b3f032a2eac00e8c810f12109c01a4011804a006c00480070092000c00f8027008e0e842ca87770e5e18940258011029e02ec7d68b988097011c2ab80250742009c2ca876b1f761a1430787770e5e18948bd8009000e1bfc0528ba10012001c0248003003e1cd42df81ed1899011e0138025003e0124001801b001e00242a6800718ea165400b85330ed61ddc0d3833b0e5e2cfc0ca864117561bfc00e86250aaa12ec640834d069e0714365844f0076317c1a384b51f9e06da01dc207049645ac045842723ea0082012c01b0362001c0048c52803748140128009000e0124001801f004e006c2ab803b0a6e002400380468037009c01285370012001c0248003003e2b5c62d8559095a006c2b78bab0ed600447df800503a5011e04c84eb00362e8201dcacd10462a8c2758011014a001456540278012001c4de40258012001c2798c6e80471a4c640400f81ca2b9a004c00909fa003a004c009066e1bfc2aa80230742161c20a872d0e9e07f400486ff004615542c3872d0e9e15c433c833706e21de400780490006007c39a80250092000c2c387270e221c0c19b80170c5202bc4e5826901a241f2012d2050011008e0048337004649aa007c00f0aae00242c3872d0e9e1dcc2b884ad13dd003e0048049001e191c4fd806b13f9003e0128009066e003c01d801f0092000c05d8023250e009a01dc049002e25ea012c009066e1bfc2aa802524d21dca01ac01f1f56009e0038049038d0096024801713f5008e02480cc801f1e8c004c00906fa01ac29b8035004a009c2ab80490006007c2b684830eda17847e1870b0ce6190c31f800f0dfe06c401184fd0625008e2ab856d0ed63eec7df8663009605e41d6884f15b63e548ab811501ae04e42de85d301f5003e007801f0092000c012800906fa009c24185e10e16155c29b856d0eda3f0c3b58fbf0cf20f9c0d8830e801f00241be8537004e155c2b6876d1f86007c0248003004a120c2f0870b00761bfc00784fd008d003e0128049000600ec37f8027006a0024035801f06fa120c29b85570ada1db47e186730ed63eec7df8389076205e41d6884f15b63e548ab87ef0dee1e44043807d01b2035c09c85bd0ba60b640078023023100ee0128027006a002400f804900060df424185e10e1614dc2ab856d0eda3f0c3b58fbf07ce011c2808823003e012400180250012009c2ab85370ada1db47e1837d0906178438580350ed63efc1f381b10ce61dbc366866d071215340038aa70102038c09b8fab03ea00ec04a833910620bbc714404780d606c41894009806a009425685710ed63efc00486930362014c57c4009806a12b42b8876b00b200941c48027000e0124001801f03621a4c0568009010e07a402380a8815b0094349801f0092000c0d884ad004e001c37f800507d202a41618fab0b8a486a054cab304aa2a740a980a90d360142043cfbb1f7e15344278adb1f2a035409b860f15ce144c0e5810f010d016601281b1004a01643498af880b300d40138025095a15c43b58fbf0fda1a4c2ab801f1942341c67b816116e500d601280270092000c00f803506fa120c2f0870b0aae14dc2b6876d1f8601644cd4035804a1a4c4fa4025809200943368694804b009401a80cb033900d601289d501fa13ac6658027177e211c1bc855704161dbc36687710d561db438184ad0c5e02b431985b5198a18442998c8511b20e9c19782d1006a45240c481430276053207ec0250197009c33c8c84804b00944ea80cb199503461db854d040e003419180c5024e048a065c0490006007c1cb87890bce06ec25685710ede1b342a385f5098200340e4821516a63c2c3ea40bb9c9605541db854d019500960dd89d500921a540138557003e0124001820b0ede1b340038735038a02ec0888831004a2d4a05dc01f0092000c39a83b70a9a160c06280bf084e20242fd8fab059a032c3dc8324804f02ec29b804901a203f4095810709d606c4013882300922eec1d28ab4820f0df429b855504d61db47e186750bc2208c00f804900061c2c083412b81fa034405d85370092274402483a5052903f606880bb00d603f409584ef09d606c427e804917c2182c411412b800e0124001801f09ce15540028823020f01245ec40e38102079406fc2ed02dd034605d804901be322c19789db01c614dc02480030aaa09ac0a280d10ede09bc5e240df809202ec0358cd106fa276c06f80e389d62f140df882281bf01244ed84ad0a6e001c001801f0aaa03447fe8bc50bc20e4c12b81bb01920a3c0ca802d03b502ee05d80de81530ce403f81d11c51011e02482c30cae486c7f68ff5204a42748c64025840e092c01b800c800b0edc1c9817d04ae19a48e980c905820cac1438107000a01143f981f7030206cc7d5400d801a1d447d5401f804a007c05480e30372068c3f584c9026a1b4c618876d00d61ea4023812a834702a40d18a408373070c29c81b90aae00941ed801e8387) (ReplayFast.packedGroup 6 0x3ba2057c113036202ba105c0db00f9080e0ef824a83ff0ee41938323034a16420fec427064200820fac1f5020507de7b786291ee107d62f780ee83db044c10b80e6814b02ec89080a483d7046c41841e58c12068c7bf41e386660cdc0a941dd872619c20aac11d092a05520edc6630cc2016a0ecc5010969074e0e984b103b21d720e9c4b103a610c42118e5683a7394c2158f8a83970e542fb8468838f109c7d3802083870cbc07340e38206014c08c867901c5058624e8160837f045c0ee8e70814f0ee472580a7101d06e604b832f00ed06de0d186091ecd000e001902e8367000c11c41a78006479a0d1c0030a4d06760018f7a8327000c5c94189800630fa0b7c003151905860018cea82af000c60641558006298a0a9c0031895053e0018c96829b000c6434143800632ba09dc003196104e60018cf0825f000c57e412b80063292093c003199d04960018c348243000c68b411f8006346208cc00317c504560018aee8227000c569410f80063352083c003197d040e0018ba68203000c63240fd800631ca07dc00318ad03be0018c7c81cf000c63f40e380062eda06cc00317d1035e0018b3a81a3000c59640cd80062c72065c0031535031e0018b488183000c5aa40bb80062e0205bc003146902be0018a54815b000c5c140a980062dda052c003143d028e0018b6a8143000c688409b800629f204cc0031a09025e0018c9e811b000c5b84087800627ca041c003184901f60018c2e80ef000c636407580062c22035c00319fd016e0018d2280b3000c620405380062faa023c00319c1010e87a82bf008e3cec021404b850a023a024c2070499011e0238195057e131c050909c808f0afc2638207013a427c88881df0491010e12b91af1fbd01060018738806b000c5ea402780062bda012c00318ee2b4c0a48c4a8047000c5d38be91e3e2f7200fc0031a2247fc636401d8006332200dc0f71d45005e00191f8802b0e4c1b081d5050d004600180428017000c0c98bb6800f344c001c0070005002614c80348007007400d8003002a008c05b8557002e14dc008800b0012007c256917d0ade143c5cf876d0ee2178436986c50e8e39c48a1811101561eec1f583fb022602040418439161e189c161849f0e76035490d8b98803b000c00a801d002d008e00589bc8007006c2ab8017002a14dc336800b0012007c024895d011a12b42758003229615bc0528a030ee2292c0bf86c50081006e00b80150016002402489c314b245f400e8baa802b002c004801f002a14e400b80230aae006c4e08275095a412c2b78ba90ee213ac8a586c5014a2b54626817f00b207fc06a91bf17822cf2011c017001601240114011808e009429b80110aae002c004856d0eda1b4c7388027003a0494825833d1745009e02380250022155c005833d004d011e01285370cda00442ab800b0012007c024895d011a12b4275856f0ed61dc47dd86c501ce16fc526914b140605fc001804180b207fc06a91bf17822852013c9bf02023152012c015001601240018c6f0e6a14e400885570ada1db4369800b004a412c5d040259326126c4df40158016002400d8a568023002c0048049138631d452c84ad00220fd464040118092002c4e184ad0012010452c800301461cd45d5400b804e155c01280110036014c008801b002a009c023853706fa155c2b6876d0ee21b143b58fbb0906005c00480491c1a257c025800b04d9012e004804b0a02296a025c5e1003e0cac0558252808f002453280a500a5009e008801b002a009c004804914ce25a4548832f008e13ac03a40478a6e0124004814503ca140453740158022006c00a80278fd6014a00ec01f09d60b041c3875b229d005600d8011002a016c02940158092005c008801b0096155c023837d0906005429b856d0eda3f0c01380030ce61dbc366801f0586007412a833900fe20c41778501012a38a202dc017008e0df4008801b0096120c00a85370aae15b43b68fc3004e026402d8049000619cc3b786cd00d6095400e833910620bbc782401d80120074508406b9782007a02dc009061227fa013c00905c900562f08009003e009c00a40478036011a02cc257070e1a6410a85f9004d012e004804915220df4025805389fa04d2025c00900922a4429b800312d2007c2aa826b0eda3f0c33a85e10206009e14c8026808f002453f4027806a06d2008c0270aae0094004801b1e32009c2ab856d0eda3f0c3b58fbb0022047c70684eb008e002478c85570ada1dac7dd8e0d009613ac1d3914905a21dbc366876d0e22007c3568967146e046c19783791062016c1788a2100f2073c161824e809700240ab40118012006c78c80270aae15b43b686d30992009c2ab800900360044275804b008f011c4b2404b8036004409a80091e32009c07785570ada1dbc366876d1f86007c356896714da046c4188a2119ee19043fb40118012006c78c802701de025c2ab856d0ed63efc00a801f002229ac4b28a8307ce0df42418a090bc21acc01a804780ee28c201ac17f076e095c1c3832b06da031c06082d9065a18d4010401189ce002478c85570ada1dbc366876b1f7e007c356896714da0f9c08d809b10622f0400840278036012468a806b1a11009629c83da80371a4c00bc009037900460048a1d025e2882004c011033a005c0048007014a))) (q (q (ReplayFast.packedGroup 6 0xee40e680b5006e030c06380450396072416d80c0818f083c10140c180661a5402383970cca00b41dc817f06da2024139824e817b1a5410981c50592093c01b80b48113084c02b87e119fa00cc0238695005a065410381c503ca00dc34f40578066011c016821300ae022400e8641032a081c00b86ff011a1c947dd8095023e046c07340958ab60e84342860f03fd02361e583cd07420a5a044c21300ae00cc34a8047005a02340e282c90112091c127820d0a5102360198695008e160c2a7808723a6077405e8427000603c425990ad1f02059c7794089810e00cc023802d0d2a160c0e282c9049e00dc04481c7017e000c07884b3215a3da202bc0330d2a011c04681c5011a00cc34a80470b0600b404382210772024c00e8641040e140c01d916b0d3e02fc12e80e5081a12cc85682bd00ae3b347678ed31d420cdc2d48ed081270b2400180f11d9502360238087005a06548e984b3215a000c0788ed4808f06f4019c1b101361a4c04c808701b204740504031810205d2016c213005a06c41668047005a00cc0f9808c805b025401980470a9a06c40be83930192474c060802d028e123c01885ff0a5a1a541e080a700c21bfc049919f04e60b2c20881810552140433487e102bd00b6023809523a600b41fd90410212011c06483930a9a06c40be873522de1a5423e86670aca14ba04ac087008206c40608087010202547238033896a011c0d880c1006603248e9873502221a5405386ff00c2024c165801d05520f3439486cd013b04dc0b84093810e024c0d2864b1f95024e7a8809d1dd100ce0d880c1059a024c34a80a70dfe029c03080871ea2027477481a50d3614042238e351f961ccc7aa8f4f00fe42f476280010b3a00cc953409d89d23d6a049c1b1059a011c2a683971e6e02360008035011a074403b40478426011a045c0a70d29011e03b8087011a06c4060808b020e0f3439486cd03d604e428084b7012a0104023408b811a022c0d88087018212940498695014207042f6853f06fa1cf2049c54f072e021c252807f036200741e682370e5202ac36692210331022e0d880870182023403f808b0dfe021c25990ad1c8e41247788145012d022e04381b1011a01fc060817d0ac612cc8568f531b96391c166801d0596061c1c99181046e095c1de80d501560db40d782df0c9608442bf858b0b06180a019c0330f0e400c3759129046901ce039809a810b14ec0d04047810a011c72c4073822e0362037c08102e501a667b808c80cf019c06c808680cf063404c815502de0dec19886db0f7e007a030c0730d520c1a02fcea300f205a40b5824d1d1e3d2c744405183c6053419780fa807b0cbc19c80c6805f0edc12b8284805302a40978cf7023d008610c80868003008401e80010896389c2238f0700523c342cd84411e1200bc22f8329046500be2598000804300f4000844b0041000601e80011e121114713802f00de3c140b581691d723b6c0d29102805f00f40008f09088a019a010ce270fc63c32000c0691e0e014420780cf0126015c000802109ba39aa010c0011e1a00840708988804300bc77b8f0d0b36125c043400180c63c342dc803d0442022c08287870f0a400c3108fd31cd6027401080010c563c448cb866b0526080477b40019fa639ac2a98d8f0002017c030862d20ce3b6c77b8f0f08be042c90890c3072609dc18f836d03560572082c221254e3c32049c4ff007901a601e84491c4e3c140b4816b1db63ae4109810480cf389c0288e9301ee021a01ecf0d007a389c1138f09044600f47868e27026201441158f07044e3c242a98d8f00ce11e4240848502ca413c75c40679e1a00f4713822b1e0e3b0c11c403d9e0a3c34033803d00a1019e78680671e0e07f40348f0880cf172c76d809300ce091c34d406980d2024c111d2b71db5024e0b391191d7100f611482231e0e3c2401e80690126433c123423982ca3ae211bc283079908d621084de8467108483a40478b9e011a115c433008d08a62178046844f10b402342238852011a0fec425008d04c621a8046800b04c400241e5877207f20e3c3b9038d02ce25280b283070ee4145412d8306403a091c0130259029e27e81e50e1e1a3410980a71c96078c11340a78d2206f438783c1233e079410981a5044608a40f1832704b60c94053866b024508a60f2868d0426089e1e68727044b3f0c00f42238ac2146c27c84ff04f1087e06081e3066e010c0508b9b1d2204020f2c691003905860238161095e079210ec257070e0ec41b640818102011a0fbd0a503ee4294315862d1ee5006e7a9801b1c6908460329031052245ba0e9c15d03663bba0e7c0f100063d620dfc35b22fe0a2206cc01100ed033634880e6816f02dc0668103037e036207acf531cf203d41084085810a011a067c44d03a6011a065c39d0f2902961e983d706d9002e0e780a50196004406b800b05ce0bac06683870d221a4c19780ad01763c0c06383d901a20ebc12b864905121ecc34440a58362084c06b82e905d61a4c052400b81ae098c067832f0015033e06b82eb05c6033c34880ac819f032c0bc80d706f2157c06783d901a2035c1bc86930f22389405d421ba1664582060c0c106760ce407d40c181820cdc06b42158bba0d520dbd0ad036d084e00880868017002c0a9420b8416009a108cea3034a) (ReplayFast.packedGroup 6 0x148e9800f094a107c0d4818900b2392484b4021800206c40b18065011e002c1ec83890d22075c08680190d2604d40be80210efe008c1ec81b104163552011c2d900320f4c05284cb04c2176422581f68043088400883d90d2606c41038cf7048e016c07385a30ffe1d3401440018d26002c00081b10712006c1ec81350042008c1e9817d02b20934106820f063a056c8f6810d0d2e0722011c1411c3900860a08022800300840058693026a05041ec801b03620004024802382ba3872000c1350282004470e81630efe385c06d81930352062434885ef00b238f41f392190dbe00047e182eb20d100861ec801b1c69002e1ec801b004238d401086910d2604d40a083d300220f6400d8389036205f4011815d02c634c401281f1000208bc0054025804a0ce407381ed0fea183c0d48567063a0872012c0ad0fea034412b831f2335008e0a083d900363872010c6910d2604d40a0801107b206c40c381d70042008c0488001001608c477640238022008c19c80768047004406b80ad001600f43fa800101a200bc14840218362061c0eb8693026a050415b4005800a010a00dc02b01021a4c09a81b1030a006c0a0801100ea02bc3a68501025d006e015808100fe1a4c09a801b0426008a00dc1b1005600940b1807907b2008400d90af00e2093200dc213003601e4349838903321534127921903463d5c0b58ec88043008400d802b071206c40be818f0b8a084c0b1808100f200cc07b803902d6082410540399ac60f8c12681f9040e027c18f40339d4605ac744402587b2008401281b100f20adc0b58eb5031e0934733820701e6145a012c02b0022020403f8693026a008e06b80bb0a02008a010c1b100561a4c0088081026a008401280cc804305740d982b7065e140434880210275006e015808100fe1a4c09a85010036084c06b80bb00471d34054401b80f200ac040865f0a021a4c09a81b1030a006c05780750e9a04ba00dc0790056020432f85010d2604d42ae8141003603540cf82250dbd008601281430e9a04aa00dc2c500f200cc00d802102d6063c01140338102140403c82c5049e077c25980790cbe0b141c481b10192474c1e987e1016a04b4105805e805713fc04040239d1203dc763400f822a01ac7818082801b04540a7800980121a440118009037a003400e800f005a062c04390930aca1a3434585010c1e087c0b0400f801a00240de802d0382186430b812901720d5c16c800e801b008c00481bd005a01342b2806103c20034865815102961a343458573042a00ac1c9915d03aa105c0cb86030966060c1478243006500ae00485650d1606f4346800d010e0b24102802b096606da015c0092196052c0a8802304fa07640d6400d801206f40168565001a0e4c0d28f27232e078434583270ae6147c03690a1047a0912006c023001206f47939093005a1594164868b0ae607e4280886d049d002600680090d260282004c00d07b200340d88039010e01ec06c807300a6002402380ac8013003401c802309fa1bfc04386930362026c2ba80d90a7a1b447dd854300e603e42f0800900560112029c00d0072008c27e86ff010e1a4c0d8809b0aea01ec06c853d0da23eec2a1807301f2178400480450ab63c6c029802ba10e0644213802a80a7021c03980d1008f01fc19c82411c690116041922500d500261c381b101360ee40bf8257058200240df80430672028a01cc00d0072011434981b104262f0405b8086808b06c401d809a807300340d8809b007200ee8be80868073064c029802309fa04642ad800d0362026c2a18f1b04261f147c281028067140420480ce80573f140e3400d80461a5427e86ff098206f4016800d005600cc40a80f1041e173428086b5064d00ce109801d002e0a5c19b855b07c206a2015c1bd001a00b4109802309fa1bfc00e8195040e0a5c00b80951f660232006c1bd005a021c34a802309fa1bfc015801d032a081c1e687250e4e1cac7dd87030d8a025402980b300d61e24006402b810e1a5400180f11eb20b2439a84b3215a3e02011c047005a00cc043821300ae1594011801d0316081c00b868d014e1a2c094802b014204d4307835705b23a4400781a3027219dc080400f805a3eac0a8854d001a003c13e81e7033200ec88c869e8047015c346804700460e4c043803300ae084c1dc80a7026a0704307808500720cdc07e80ef035240fc29d83771d220e74392879502021c2402240398066084c02b80a7026a02140e0860f008e008c1c983b9079a1c9439387091f8600e407e80ef0352466429d839d02021e54022c13d23a603242f087e9016900e6019821300ae029c09a8085079a1ca436687250e1207043078047005a008c1dc817f007204840c4811b02e204dc7c140398e4e3f0c3928709072646643a68139024a474c064839d016a04f40228039018e19a422d4085824e03ec3a6810e804700cc10982c9003a02240608337079a36cc6d887271f86008c05e82cf01860624042812481870e748f140bd84260224019801d010e015c0608337079a1c9c7e180230592011c016872b0d5607043078667077205fc1928323026e02f473c80f5034a12647e5862f047e099400040c181fa03bc0fa81a90a76032a05ec0dd0b11022634680578426011c01680330772015c04480bd008e00cc34a854f005a)) (q (ReplayFast.packedGroup 5 0x2600081ba800f014419b80090225000e004809680031a440008011036a002403383d307b2001c06c80730136001437f818d001603e429e917d0aea178436880e31f76000c762832f007a003409d90870a02489404081571c32095c02540038002026c00880d9000a1bfc00381b500120634005853d0da23eec8be80e300e603e42f085750006086c19580448007001400081b50012004409183d901b2026c03986ff000e063400586c322fa038c07c85e100ce0f5c1e9800f000206d4004801107b203c400181b91eb1003e1958257032200fc116400b80b601d433c80090285001e0bb8001800e001400040078362009a002c00500220024005808b031a00b42a78665000e029c04b8077003a193439586ab10121cd42f085f7215a18bc3078003077a0d7c0bd900e801700140048011036213f40334007800a001c34981b1013600d401d80a0800f084c005800700ed002e0458213000a007400b800903c6029c0ce83c90e521b3439586c5031a42b4005811109fe00c2005c583015600ac07f40078116084c002801d0012078c053818d09fa001c2c180c5017e002c06a8471077a024c08d8098801702ac36384ff0081001e002808b042600240c684fd003a078c01681c519fa1f840038037001603b412782a50495002e002808b042600240c6801d03c6005c053819d0792158c27e8007006e044439486cd005a071412782c9077a02740d740078116084c3f08cfd038a029c8558133000e48741de82c9039d001e01683970cca06ac076818105420aac1234005804e00140088077033606d40dd80a700361a4c1c483d90022001c781807d03d233dc034879106721ecc71a801f0a921c12002c0a7000e004403b809719221b8438c813f042e183c36f819b0376029c0d3869303b60f4c1ec8179065e0b4418a81fb0006028415a825100b90006348817d03621a4c1ec8001001604d40a0855d0022006c0d3914d0dbe3f0c0078149000a016c073816d212e04448e9806a801f000404b400b82ba04d40a0817900221a440d380e3229a1b7c7748d791f8600140a981430bde074c0f790690ea6094417680a5009e3ad2002c1490385000600583d900361a4c00780011f5604d40a0855d00223ba4002916d01b6107c371870d064e07ec14d862b1dd900160a081930352062434885ef00b20f9c36f86e11f861b3406f90688003003c000800b0d2604d40a0801107b206c40028013002a1a4402c8003042d00561ec81b101b63a3c03180e9002a08fc193401382820064009920b00aa03ac0d481890e9a0492007c00100161a4c09a855d07a6004400d81b11db2075c16c86910042) (q (ReplayFast.packedGroup 1 0x1428083cd0e521b34040804100de2b148c040058022007a001c0d90022000400383cd0e521b3400286ff00121a3400180d3028a01bc0588501023d) (ReplayFast.packedGroup 0 0x87000240ec000801d0002004400383cd0e4e3f0c00186950376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30952 : (runProg 6 (evenMask 217) (s30952,get4 s30952 0) p30952).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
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
  have Z1496 := (m.upC 28 1 [20, 12] (by decide))
  have Z1497 := (m.upC 28 1 [20, 60] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2969 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4277 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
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
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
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
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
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
  have Z5922 := (m.poolC false [39] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [12] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [12] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [12] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [12] 0 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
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
  have Z6449 := (m.poolC false [23, 27] [12] 0 0 (by decide))
  have Z6451 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [12] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h24 h39 h56 h64 h72 h76 h80 h103 h108 h124 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u112 := (R u128 (R u108 (R u80 Z2480 80) 108) 128)
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u123 := (R u128 (R u124 (R u108 Z3084 108) 124) 128)
  have u122 := (R u128 (R u124 (R u108 Z3090 108) 124) 128)
  have u116 := (R u128 (R u124 (R u108 Z3095 108) 124) 128)
  have u92 := (R u128 (R u124 (R u108 Z3097 108) 124) 128)
  have good : Claims4 f s30952 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4047 u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z959,Z5059,Z959,Z959⟩,⟨Z1755,Z5521,Z1755,Z1755⟩,⟨Z2780,(R Z6660 u116 116),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z159 12),(R (R Z4390 u39 39) u103 103),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1137,(R (R Z5171 u39 39) u103 103),Z1137,Z1137⟩,⟨Z1961,Z5652,Z1961,Z1961⟩,⟨(R Z3233 u64 64),(R Z6984 u92 92),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z406,Z4584,Z406,Z406⟩,⟨(R Z1358 u122 122),Z5297,(R Z1358 u122 122),(R Z1358 u122 122)⟩,⟨(R u124 (R u108 Z2282 108) 124),Z5816,(R u124 (R u108 Z2282 108) 124),(R u124 (R u108 Z2282 108) 124)⟩,⟨Z3527,(R Z7495 u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4787 u72 72),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1509 29),(R Z5410 u112 112),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u113 Z2509 113),Z6260,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3773,(R Z7708 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4183,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z989,Z5086,Z989,Z989⟩,⟨Z1818,Z5552,Z1818,Z1818⟩,⟨(R (R Z2837 u103 103) u120 120),Z6771,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z227 65),Z4436,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1177,Z5208,Z1177,Z1177⟩,⟨(R u56 Z2044 56),(R (R Z5685 u39 39) u103 103),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3326,(R Z7092 u122 122),Z3326,Z3326⟩⟩,⟨⟨Z492,(R (R (R Z4630 u39 39) u103 103) u112 112),Z492,Z492⟩,⟨(R Z1407 u92 92),Z5326,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2317 109),Z5862,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3596,Z7523,Z3596,Z3596⟩⟩,⟨⟨(R Z747 u16 16),(R Z4812 u72 72),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1557 29),(R (R Z5435 u39 39) u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u49 Z2528 49),Z6412,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3849,(R (R Z7806 u116 116) u123 123),Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4264,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1021,(R (R Z5107 u39 39) u103 103),Z1021,Z1021⟩,⟨(R u108 Z1849 108),(R Z5580 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2963,(R (R Z6827 u24 24) u123 123),Z2963,Z2963⟩⟩,⟨⟨Z283,Z4479,Z283,Z283⟩,⟨Z1229,Z5228,Z1229,Z1229⟩,⟨(R u109 Z2115 109),Z5723,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3390,Z7207,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z519 12),(R Z4675 u112 112),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u29 Z1469 29),Z5353,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2338 45),Z6012,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3645,(R Z7568 u24 24),Z3645,Z3645⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4836 u72 72),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5459 u112 112),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u49 Z2589 49),(R Z6480 u24 24),(R u49 Z2589 49),(R u49 Z2589 49)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4336,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1091,Z5132,Z1091,Z1091⟩,⟨Z1930,(R (R Z5617 u39 39) u103 103),Z1930,Z1930⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6887,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z325 u39 39),Z4526,(R Z325 u39 39),(R Z325 u39 39)⟩,⟨Z1307,Z5259,Z1307,Z1307⟩,⟨(R u108 Z2177 108),(R (R (R Z5763 u39 39) u103 103) u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3463,Z7311,Z3463,Z3463⟩⟩,⟨⟨(R Z563 u76 76),(R Z4759 u72 72),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1492 93),(R Z5377 u112 112),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2420 109),Z6184,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3724,(R Z7652 u24 24),Z3724,Z3724⟩⟩,⟨⟨Z922,(R Z4861 u72 72),Z922,Z922⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2734,Z6552,Z2734,Z2734⟩,(R Z4003 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4144,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z968,Z5066,Z968,Z968⟩,⟨Z1761,Z5525,Z1761,Z1761⟩,⟨(R Z2784 u120 120),(R Z6680 u122 122),(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z177,Z4396,Z177,Z177⟩,⟨Z1143,Z5181,Z1143,Z1143⟩,⟨Z1966,Z5661,Z1966,Z1966⟩,⟨(R u128 Z3246 128),(R Z7041 u24 24),(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨(R u65 Z441 65),Z4596,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1369,(R Z5305 u112 112),Z1369,Z1369⟩,⟨(R u45 Z2299 45),(R (R Z5822 u39 39) u103 103),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3536,(R Z7503 u24 24),Z3536,Z3536⟩⟩,⟨⟨(R Z693 u16 16),(R (R (R Z4791 u39 39) u72 72) u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1529 93),Z5419,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u113 Z2513 113),(R Z6284 u122 122),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3799,Z7733,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4207,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z997,Z5090,Z997,Z997⟩,⟨Z1824,Z5558,Z1824,Z1824⟩,⟨(R u56 Z2843 56),(R Z6795 u92 92),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z244,Z4444,Z244,Z244⟩,⟨Z1184,Z5213,Z1184,Z1184⟩,⟨Z2048,(R Z5693 u112 112),Z2048,Z2048⟩,⟨Z3333,(R Z7113 u24 24),Z3333,Z3333⟩⟩,⟨⟨Z504,(R (R Z4643 u39 39) u103 103),Z504,Z504⟩,⟨(R (R Z1411 u92 92) u123 123),Z5333,(R (R Z1411 u92 92) u123 123),(R (R Z1411 u92 92) u123 123)⟩,⟨(R u109 Z2322 109),Z5960,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3616,(R Z7533 u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u80 Z757 80),(R Z4816 u72 72),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u29 Z1567 29),Z5441,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2532 49),Z6432,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3855,(R Z7844 u123 123),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4280,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1038 u116 116),Z5114,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u108 Z1859 108),Z5592,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R Z2969 u60 60),(R (R Z6833 u92 92) u116 116),(R Z2969 u60 60),(R Z2969 u60 60)⟩⟩,⟨⟨Z293,Z4507,Z293,Z293⟩,⟨(R (R Z1251 u72 72) u120 120),Z5234,(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u109 Z2128 109),(R (R (R Z5727 u39 39) u103 103) u112 112),(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z3399,(R Z7233 u24 24),Z3399,Z3399⟩⟩,⟨⟨Z531,(R Z4702 u112 112),Z531,Z531⟩,⟨(R u29 Z1473 29),(R Z5358 u112 112),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2362 109),(R Z6056 u24 24),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3665,(R (R Z7582 u92 92) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4840 u72 72),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R Z5473 u39 39) u103 103),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R Z6500 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4343,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1117 u24 24),Z5139,(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨Z1940,Z5624,Z1940,Z1940⟩,⟨(R u109 (R u93 Z3150 93) 109),Z6946,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z347 u72 72),Z4532,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1321,(R (R Z5277 u39 39) u103 103),Z1321,Z1321⟩,⟨Z2209,(R (R Z5790 u39 39) u103 103),Z2209,Z2209⟩,⟨Z3488,(R (R Z7332 u24 24) u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u12 Z573 12),(R Z4767 u72 72),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u93 Z1496 93),Z5383,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R (R Z2456 u44 44) u64 64),Z6200,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,⟨Z3756,(R Z7663 u24 24),Z3756,Z3756⟩⟩,⟨⟨Z926,(R Z4869 u72 72),Z926,Z926⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5501 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2743,Z6572,Z2743,Z2743⟩,(R Z4007 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4152,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z972,Z5073,Z972,Z972⟩,⟨(R Z1788 u39 39),Z5531,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u56 Z2789 56),(R Z6696 u123 123),(R u56 Z2789 56),(R u56 Z2789 56)⟩⟩,⟨⟨(R Z190 u72 72),Z4418,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1147,Z5192,Z1147,Z1147⟩,⟨Z1973,(R Z5667 u112 112),Z1973,Z1973⟩,⟨(R u128 (R u124 Z3297 124) 128),Z7082,(R u128 (R u124 Z3297 124) 128),(R u128 (R u124 Z3297 124) 128)⟩⟩,⟨⟨Z459,Z4616,Z459,Z459⟩,⟨Z1376,Z5315,Z1376,Z1376⟩,⟨(R u45 Z2303 45),(R (R (R Z5830 u39 39) u103 103) u112 112),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3564,(R Z7508 u24 24),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z710 80),(R Z4799 u72 72),(R u80 Z710 80),(R u80 Z710 80)⟩,⟨(R u93 Z1533 93),Z5425,(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u113 Z2518 113),(R Z6356 u24 24),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3827,(R Z7745 u122 122),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4224 u39 39) u103 103),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1004,Z5095,Z1004,Z1004⟩,⟨Z1831,(R (R Z5564 u39 39) u103 103),Z1831,Z1831⟩,⟨(R (R u56 (R Z2865 u24 24) 56) u64 64),(R Z6807 u92 92),(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R u56 (R Z2865 u24 24) 56) u64 64)⟩⟩,⟨⟨Z262,Z4463,Z262,Z262⟩,⟨Z1193,(R Z5217 u112 112),Z1193,Z1193⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),(R Z5701 u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩,⟨Z3341,(R Z7149 u122 122),Z3341,Z3341⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4648 u39 39) u103 103),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1418,Z5339,Z1418,Z1418⟩,⟨Z2329,(R Z5984 u24 24),Z2329,Z2329⟩,⟨Z3620,Z7542,Z3620,Z3620⟩⟩,⟨⟨(R u80 Z806 80),(R Z4824 u72 72),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u93 Z1581 93),(R (R Z5446 u39 39) u103 103),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2574 u116 116) u122 122),(R (R Z6449 u24 24) u92 92),(R (R Z2574 u116 116) u122 122),(R (R Z2574 u116 116) u122 122)⟩,Z3868⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z4296 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1042,Z5118,Z1042,Z1042⟩,⟨(R u45 Z1879 45),Z5599,(R u45 Z1879 45),(R u45 Z1879 45)⟩,⟨Z3015,Z6840,Z3015,Z3015⟩⟩,⟨⟨(R Z297 u72 72),Z4512,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u29 Z1255 29),Z5241,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2146,Z5737,Z2146,Z2146⟩,⟨Z3451,Z7257,Z3451,Z3451⟩⟩,⟨⟨Z555,Z4731,Z555,Z555⟩,⟨(R u29 Z1477 29),Z5364,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R Z2381 u112 112),Z6084,(R Z2381 u112 112),(R Z2381 u112 112)⟩,⟨Z3679,(R (R Z7634 u24 24) u92 92),Z3679,Z3679⟩⟩,⟨⟨Z894,(R Z4848 u72 72),Z894,Z894⟩,⟨(R u80 Z1640 80),Z5480,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R Z2652 u60 60),(R Z6520 u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4364,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1124,(R (R Z5157 u39 39) u103 103),Z1124,Z1124⟩,⟨Z1946,(R (R Z5631 u39 39) u103 103),Z1946,Z1946⟩,⟨(R Z3180 u64 64),Z6950,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4547,(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1328,Z5283,Z1328,Z1328⟩,⟨(R u108 Z2219 108),(R Z5797 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3495,(R Z7345 u92 92),Z3495,Z3495⟩⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z4773 u72 72),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨(R u29 Z1501 29),(R (R (R Z5392 u39 39) u103 103) u112 112),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z6220,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,⟨Z3761,(R (R Z7674 u24 24) u116 116),Z3761,Z3761⟩⟩,⟨⟨Z930,(R (R (R Z4877 u39 39) u72 72) u103 103),Z930,Z930⟩,⟨Z1730,Z5511,Z1730,Z1730⟩,⟨(R u56 Z2750 56),(R Z6592 u122 122),(R u56 Z2750 56),(R u56 Z2750 56)⟩,(R (R (R Z4019 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4163,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z984,Z5078,Z984,Z984⟩,⟨(R Z1813 u103 103),(R (R Z5543 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2831,(R Z6752 u24 24),Z2831,Z2831⟩⟩,⟨⟨Z194,Z4426,Z194,Z194⟩,⟨(R Z1170 u24 24),Z5199,(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨Z3318,Z7086,Z3318,Z3318⟩⟩,⟨⟨(R u12 Z472 12),(R (R Z4623 u39 39) u103 103),(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1384,(R (R Z5319 u39 39) u103 103),Z1384,Z1384⟩,⟨(R u109 Z2313 109),(R Z5846 u112 112),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3575,(R (R Z7516 u92 92) u116 116),Z3575,Z3575⟩⟩,⟨⟨Z722,(R Z4804 u72 72),Z722,Z722⟩,⟨Z1553,Z5431,Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z6372,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3842,Z7771,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4251,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1014 u24 24),Z5101,(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨(R Z1844 u44 44),(R Z5572 u112 112),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u113 Z2939 113),(R Z6821 u24 24),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z270,Z4470,Z270,Z270⟩,⟨Z1198,Z5223,Z1198,Z1198⟩,⟨Z2083,(R (R Z5717 u39 39) u103 103),Z2083,Z2083⟩,⟨Z3359,(R Z7203 u24 24),Z3359,Z3359⟩⟩,⟨⟨(R u12 Z513 12),Z4667,(R u12 Z513 12),(R u12 Z513 12)⟩,⟨(R u12 Z1427 12),(R (R Z5344 u39 39) u103 103),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u45 Z2333 45),Z5993,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3639,(R (R Z7554 u116 116) u122 122),Z3639,Z3639⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u112 112),(R Z4828 u72 72),(R (R u80 (R Z827 u72 72) 80) u112 112),(R (R u80 (R Z827 u72 72) 80) u112 112)⟩,⟨(R u93 Z1591 93),Z5452,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2578 49),(R Z6460 u24 24),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4313,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u93 Z1076 93),Z5126,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u109 Z1906 109),Z5606,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R Z3022 u60 60),(R Z6857 u116 116),(R Z3022 u60 60),(R Z3022 u60 60)⟩⟩,⟨⟨Z305,(R (R Z4521 u39 39) u103 103),Z305,Z305⟩,⟨(R u93 Z1292 93),Z5249,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2159 u44 44),Z5752,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3456,Z7307,Z3456,Z3456⟩⟩,⟨⟨(R Z559 u76 76),(R Z4753 u72 72),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u93 Z1486 93),Z5373,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2386 45),(R Z6148 u116 116),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3716,(R (R Z7639 u24 24) u92 92),Z3716,Z3716⟩⟩,⟨⟨Z906,(R Z4857 u72 72),Z906,Z906⟩,⟨(R u128 (R u80 Z1652 80) 128),(R (R Z5487 u39 39) u103 103),(R u128 (R u80 Z1652 80) 128),(R u128 (R u80 Z1652 80) 128)⟩,⟨(R u113 Z2714 113),Z6536,(R u113 Z2714 113),(R u113 Z2714 113)⟩,(R Z3994 u72 72)⟩⟩,⟨⟨⟨Z141,Z4374,Z141,Z141⟩,⟨Z1132,(R (R Z5165 u39 39) u103 103),Z1132,Z1132⟩,⟨Z1951,Z5641,Z1951,Z1951⟩,⟨(R u128 Z3198 128),(R (R Z6971 u24 24) u92 92),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z366,Z4552,Z366,Z366⟩,⟨(R Z1354 u92 92),(R (R Z5290 u39 39) u103 103),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R Z2241 u123 123),Z5805,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3503,(R Z7490 u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4782 u72 72),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1505 29),Z5401,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u49 Z2505 49),(R Z6248 u24 24),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3765,(R Z7688 u92 92),Z3765,Z3765⟩⟩,⟨⟨Z934,(R Z4887 u72 72),Z934,Z934⟩,⟨Z1737,Z5515,Z1737,Z1737⟩,⟨Z2770,Z6616,Z2770,Z2770⟩,(R (R Z4031 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4048 u72 72),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z960,Z5060,Z960,Z960⟩,⟨Z1756,Z5522,Z1756,Z1756⟩,⟨(R Z2781 u120 120),(R (R Z6664 u116 116) u122 122),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z160,(R (R Z4391 u39 39) u103 103),Z160,Z160⟩,⟨Z1139,Z5176,Z1139,Z1139⟩,⟨Z1962,Z5654,Z1962,Z1962⟩,⟨(R Z3234 u64 64),Z7011,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z429,(R (R Z4591 u39 39) u103 103),Z429,Z429⟩,⟨(R (R Z1359 u92 92) u122 122),(R Z5298 u112 112),(R (R Z1359 u92 92) u122 122),(R (R Z1359 u92 92) u122 122)⟩,⟨(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R Z5817 u39 39) u103 103),(R (R u108 (R Z2290 u76 76) 108) u112 112),(R (R u108 (R Z2290 u76 76) 108) u112 112)⟩,⟨Z3528,Z7496,Z3528,Z3528⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4788 u72 72),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1510 29),(R Z5411 u112 112),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u113 Z2510 113),(R Z6272 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3774,(R (R Z7709 u92 92) u122 122),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z35,Z4184,Z35,Z35⟩,⟨Z991,Z5087,Z991,Z991⟩,⟨Z1819,Z5553,Z1819,Z1819⟩,⟨(R (R Z2838 u103 103) u120 120),(R Z6777 u123 123),(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4439 u39 39) u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1178,Z5209,Z1178,Z1178⟩,⟨Z2045,(R (R Z5686 u39 39) u103 103),Z2045,Z2045⟩,⟨Z3327,(R (R Z7107 u24 24) u92 92),Z3327,Z3327⟩⟩,⟨⟨Z495,(R (R (R Z4631 u39 39) u103 103) u112 112),Z495,Z495⟩,⟨(R (R Z1408 u92 92) u123 123),Z5327,(R (R Z1408 u92 92) u123 123),(R (R Z1408 u92 92) u123 123)⟩,⟨(R u109 Z2319 109),(R Z5868 u112 112),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3613,(R Z7525 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R Z748 u16 16),(R Z4813 u72 72),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1564 29),Z5436,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u49 Z2529 49),Z6416,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3850,(R Z7809 u122 122),Z3850,Z3850⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4268,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1027,Z5109,Z1027,Z1027⟩,⟨Z1851,Z5586,Z1851,Z1851⟩,⟨Z2964,(R Z6829 u92 92),Z2964,Z2964⟩⟩,⟨⟨Z290,(R (R Z4483 u39 39) u103 103),Z290,Z290⟩,⟨Z1232,Z5229,Z1232,Z1232⟩,⟨(R u109 Z2116 109),Z5724,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3393,(R Z7209 u116 116),Z3393,Z3393⟩⟩,⟨⟨(R u12 Z520 12),(R Z4676 u112 112),(R u12 Z520 12),(R u12 Z520 12)⟩,⟨(R u29 Z1470 29),Z5354,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2339 45),Z6016,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3649,(R Z7570 u24 24),Z3649,Z3649⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4837 u72 72),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1606,Z5462,Z1606,Z1606⟩,⟨(R u49 Z2590 49),(R (R Z6484 u24 24) u122 122),(R u49 Z2590 49),(R u49 Z2590 49)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4338 u39 39) u103 103),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1095,(R Z5133 u112 112),Z1095,Z1095⟩,⟨Z1934,Z5618,Z1934,Z1934⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6889 u24 24),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z326 u39 39),Z4527,(R Z326 u39 39),(R Z326 u39 39)⟩,⟨Z1309,Z5261,Z1309,Z1309⟩,⟨Z2180,(R (R Z5767 u39 39) u103 103),Z2180,Z2180⟩,⟨Z3464,Z7312,Z3464,Z3464⟩⟩,⟨⟨Z564,(R (R (R Z4760 u39 39) u72 72) u103 103),Z564,Z564⟩,⟨(R u93 Z1493 93),Z5380,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2421 109),(R Z6188 u24 24),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3733,(R Z7655 u24 24),Z3733,Z3733⟩⟩,⟨⟨Z923,(R Z4866 u72 72),Z923,Z923⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5494 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u56 Z2736 56),Z6556,(R u56 Z2736 56),(R u56 Z2736 56)⟩,(R Z4004 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4147,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,(R Z5068 u112 112),Z969,Z969⟩,⟨Z1762,Z5526,Z1762,Z1762⟩,⟨Z2785,(R Z6682 u123 123),Z2785,Z2785⟩⟩,⟨⟨Z183,Z4400,Z183,Z183⟩,⟨Z1144,Z5182,Z1144,Z1144⟩,⟨Z1969,Z5662,Z1969,Z1969⟩,⟨(R Z3263 u123 123),Z7045,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u65 Z446 65),Z4600,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1370,(R Z5306 u112 112),Z1370,Z1370⟩,⟨(R u45 Z2300 45),(R (R (R Z5823 u39 39) u103 103) u112 112),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3538,(R Z7504 u24 24),Z3538,Z3538⟩⟩,⟨⟨(R Z694 u16 16),(R Z4792 u72 72),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1530 93),Z5422,(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u113 Z2515 113),(R Z6288 u123 123),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3800,(R Z7735 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4210,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z998,Z5091,Z998,Z998⟩,⟨Z1825,(R (R Z5559 u39 39) u103 103),Z1825,Z1825⟩,⟨(R u56 Z2846 56),Z6798,(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z247,(R Z4450 u112 112),Z247,Z247⟩,⟨Z1186,(R (R Z5214 u39 39) u103 103),Z1186,Z1186⟩,⟨(R u56 Z2049 56),Z5696,(R u56 Z2049 56),(R u56 Z2049 56)⟩,⟨Z3335,(R Z7114 u24 24),Z3335,Z3335⟩⟩,⟨⟨Z505,(R (R Z4644 u39 39) u103 103),Z505,Z505⟩,⟨(R Z1412 u123 123),Z5334,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u109 Z2323 109),Z5964,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3617,Z7535,Z3617,Z3617⟩⟩,⟨⟨(R u80 Z758 80),(R Z4817 u72 72),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u29 Z1568 29),Z5442,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2554 113),Z6436,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3857,(R (R Z7846 u122 122) u123 123),Z3857,Z3857⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4282 u39 39) u103 103),Z87,Z87⟩,⟨(R (R Z1039 u92 92) u116 116),Z5115,(R (R Z1039 u92 92) u116 116),(R (R Z1039 u92 92) u116 116)⟩,⟨(R u108 Z1862 108),(R Z5593 u112 112),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2970 u60 60),(R Z6834 u92 92),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R Z294 u72 72),Z4508,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R Z1252 u72 72) u120 120),Z5235,(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨Z2133,(R (R Z5730 u39 39) u103 103),Z2133,Z2133⟩,⟨Z3410,(R Z7234 u24 24),Z3410,Z3410⟩⟩,⟨⟨Z550,(R Z4703 u112 112),Z550,Z550⟩,⟨(R u29 Z1474 29),Z5361,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2363 109),Z6068,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3672,Z7597,Z3672,Z3672⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4841 u39 39) u72 72) u103 103),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1630 u16 16) u24 24) u64 64),Z5475,(R (R (R Z1630 u16 16) u24 24) u64 64),(R (R (R Z1630 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),(R Z6504 u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4344,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1118 u24 24),Z5141,(R Z1118 u24 24),(R Z1118 u24 24)⟩,⟨Z1941,(R (R Z5626 u39 39) u103 103),Z1941,Z1941⟩,⟨(R u109 (R u93 Z3151 93) 109),(R Z6947 u24 24),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4534 u112 112),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1322,Z5278,Z1322,Z1322⟩,⟨(R Z2211 u44 44),(R (R (R Z5791 u39 39) u103 103) u112 112),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3489,(R Z7335 u24 24),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z579 12),(R Z4769 u72 72),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u93 Z1497 93),(R Z5385 u112 112),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6204,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3758,(R (R Z7664 u24 24) u122 122),Z3758,Z3758⟩⟩,⟨⟨Z927,(R Z4874 u72 72),Z927,Z927⟩,⟨Z1712,(R Z5502 u112 112),Z1712,Z1712⟩,⟨(R u56 Z2745 56),(R Z6580 u116 116),(R u56 Z2745 56),(R u56 Z2745 56)⟩,(R Z4012 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4158 u39 39) u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z979,Z5074,Z979,Z979⟩,⟨Z1789,Z5533,Z1789,Z1789⟩,⟨(R u56 Z2792 56),(R (R Z6704 u122 122) u123 123),(R u56 Z2792 56),(R u56 Z2792 56)⟩⟩,⟨⟨(R Z191 u76 76),Z4420,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1148,Z5193,Z1148,Z1148⟩,⟨Z1974,Z5670,Z1974,Z1974⟩,⟨(R u128 (R u124 Z3303 124) 128),(R Z7083 u24 24),(R u128 (R u124 Z3303 124) 128),(R u128 (R u124 Z3303 124) 128)⟩⟩,⟨⟨Z469,Z4617,Z469,Z469⟩,⟨Z1380,Z5316,Z1380,Z1380⟩,⟨(R u45 Z2304 45),(R (R (R Z5831 u39 39) u103 103) u112 112),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3566,(R Z7512 u92 92),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z711 80),(R Z4800 u72 72),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u93 Z1534 93),(R Z5426 u112 112),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u113 Z2521 113),(R Z6360 u92 92),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3829,(R Z7746 u123 123),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4231,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1005,Z5096,Z1005,Z1005⟩,⟨Z1834,(R (R Z5565 u39 39) u103 103),Z1834,Z1834⟩,⟨(R (R u56 (R Z2866 u24 24) 56) u64 64),(R Z6812 u116 116),(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R u56 (R Z2866 u24 24) 56) u64 64)⟩⟩,⟨⟨Z263,Z4466,Z263,Z263⟩,⟨Z1195,Z5220,Z1195,Z1195⟩,⟨(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),Z5707,(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2080 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3351,(R Z7165 u123 123),Z3351,Z3351⟩⟩,⟨⟨(R Z509 u76 76),(R Z4654 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u12 Z1419 12),Z5341,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2330 45),(R Z5988 u92 92),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3632,(R Z7543 u122 122),Z3632,Z3632⟩⟩,⟨⟨(R u80 (R (R Z824 u72 72) u76 76) 80),(R Z4825 u72 72),(R u80 (R (R Z824 u72 72) u76 76) 80),(R u80 (R (R Z824 u72 72) u76 76) 80)⟩,⟨(R u93 Z1582 93),Z5447,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2575,(R (R Z6451 u24 24) u92 92),Z2575,Z2575⟩,Z3873⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4306,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u29 Z1044 29),(R (R Z5119 u39 39) u103 103),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R u45 Z1880 45),(R (R Z5600 u39 39) u103 103),(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z3018,(R Z6842 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R Z299 u72 72),Z4515,(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R u93 Z1281 93),(R Z5242 u112 112),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2156,(R Z5738 u112 112),Z2156,Z2156⟩,⟨Z3452,(R Z7266 u116 116),Z3452,Z3452⟩⟩,⟨⟨Z556,Z4732,Z556,Z556⟩,⟨(R u29 Z1483 29),(R (R Z5365 u39 39) u103 103),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨Z2382,(R Z6092 u122 122),Z2382,Z2382⟩,⟨Z3703,(R (R Z7635 u24 24) u92 92),Z3703,Z3703⟩⟩,⟨⟨Z900,(R Z4850 u72 72),Z900,Z900⟩,⟨(R u128 (R u80 Z1642 80) 128),(R (R Z5482 u39 39) u103 103),(R u128 (R u80 Z1642 80) 128),(R u128 (R u80 Z1642 80) 128)⟩,⟨(R u49 Z2682 49),(R (R Z6524 u92 92) u122 122),(R u49 Z2682 49),(R u49 Z2682 49)⟩,(R Z3983 u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4366,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1125,Z5159,Z1125,Z1125⟩,⟨Z1947,(R Z5633 u112 112),Z1947,Z1947⟩,⟨(R Z3181 u64 64),Z6951,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z354,Z4548,Z354,Z354⟩,⟨Z1330,Z5284,Z1330,Z1330⟩,⟨(R u108 Z2220 108),Z5800,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3496,Z7373,Z3496,Z3496⟩⟩,⟨⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R Z4775 u72 72),(R (R (R u12 Z590 12) u16 16) u44 44),(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨(R u29 Z1502 29),(R (R Z5395 u39 39) u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R (R (R Z2461 u16 16) u44 44) u64 64),(R Z6224 u122 122),(R (R (R Z2461 u16 16) u44 44) u64 64),(R (R (R Z2461 u16 16) u44 44) u64 64)⟩,⟨Z3762,(R Z7678 u24 24),Z3762,Z3762⟩⟩,⟨⟨Z931,(R (R (R (R Z4878 u39 39) u72 72) u103 103) u112 112),Z931,Z931⟩,⟨Z1733,Z5512,Z1733,Z1733⟩,⟨Z2754,(R Z6596 u123 123),Z2754,Z2754⟩,(R (R (R Z4020 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4164,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z985,(R (R Z5080 u39 39) u103 103),Z985,Z985⟩,⟨(R Z1814 u103 103),(R Z5546 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2834 u103 103) u120 120),Z6756,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨(R u1 Z195 1),Z4427,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1171 u24 24),(R Z5203 u112 112),(R Z1171 u24 24),(R Z1171 u24 24)⟩,⟨Z2041,Z5679,Z2041,Z2041⟩,⟨Z3319,Z7087,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z475 12),(R (R Z4624 u39 39) u103 103),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1385,Z5321,Z1385,Z1385⟩,⟨(R u109 Z2314 109),Z5852,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3585,(R Z7517 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z724,(R (R (R Z4805 u39 39) u72 72) u103 103),Z724,Z724⟩,⟨(R u29 Z1554 29),Z5432,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u49 Z2525 49),(R Z6392 u122 122),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3845,(R Z7789 u123 123),Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4253,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1015 u24 24),Z5102,(R Z1015 u24 24),(R Z1015 u24 24)⟩,⟨Z1845,Z5575,Z1845,Z1845⟩,⟨(R (R Z2942 u122 122) u123 123),(R (R Z6823 u24 24) u116 116),(R (R Z2942 u122 122) u123 123),(R (R Z2942 u122 122) u123 123)⟩⟩,⟨⟨Z272,Z4471,Z272,Z272⟩,⟨Z1199,Z5224,Z1199,Z1199⟩,⟨(R u45 Z2084 45),Z5718,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z3373,(R Z7204 u92 92),Z3373,Z3373⟩⟩,⟨⟨(R u12 Z515 12),Z4668,(R u12 Z515 12),(R u12 Z515 12)⟩,⟨(R u12 Z1430 12),(R Z5347 u112 112),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u45 Z2335 45),Z5996,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3641,(R (R Z7555 u116 116) u123 123),Z3641,Z3641⟩⟩,⟨⟨(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R Z4829 u72 72),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z828 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1592 93),Z5453,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2579 49),(R Z6464 u24 24),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4319,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u93 Z1077 93),Z5128,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u109 Z1917 109),Z5607,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R Z3023 u60 60),(R Z6860 u122 122),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z308,(R (R Z4522 u39 39) u103 103),Z308,Z308⟩,⟨(R u93 Z1293 93),(R Z5253 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u108 Z2166 108),(R (R Z5753 u39 39) u103 103),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3458,(R Z7308 u24 24),Z3458,Z3458⟩⟩,⟨⟨(R Z560 u76 76),(R Z4754 u72 72),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u93 Z1488 93),(R (R Z5374 u39 39) u103 103),(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2394 45),Z6152,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3718,(R (R (R Z7641 u24 24) u92 92) u123 123),Z3718,Z3718⟩⟩,⟨⟨Z907,(R Z4858 u72 72),Z907,Z907⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5488,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2719 113),Z6538,(R u113 Z2719 113),(R u113 Z2719 113)⟩,(R Z3996 u72 72)⟩⟩,⟨⟨⟨(R u12 Z146 12),Z4378,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1133,(R (R Z5166 u39 39) u103 103),Z1133,Z1133⟩,⟨Z1953,Z5642,Z1953,Z1953⟩,⟨(R Z3209 u122 122),(R Z6974 u24 24),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4556,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1355 u92 92) u122 122),(R (R Z5291 u39 39) u103 103),(R (R Z1355 u92 92) u122 122),(R (R Z1355 u92 92) u122 122)⟩,⟨(R u108 Z2270 108),Z5806,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3505,Z7491,Z3505,Z3505⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R Z4783 u72 72),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u29 Z1506 29),(R Z5403 u112 112),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u113 Z2506 113),(R Z6252 u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3767,(R Z7689 u92 92),Z3767,Z3767⟩⟩,⟨⟨Z936,(R Z4888 u72 72),Z936,Z936⟩,⟨Z1749,(R Z5516 u112 112),Z1749,Z1749⟩,⟨Z2777,(R Z6620 u122 122),Z2777,Z2777⟩,(R (R Z4032 u72 72) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4128,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z962,Z5061,Z962,Z962⟩,⟨Z1759,Z5523,Z1759,Z1759⟩,⟨(R Z2782 u120 120),(R (R Z6668 u116 116) u123 123),(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u12 Z161 12),(R (R Z4392 u39 39) u103 103),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1140,Z5177,Z1140,Z1140⟩,⟨Z1963,(R (R Z5655 u39 39) u103 103),Z1963,Z1963⟩,⟨(R Z3235 u64 64),(R Z7013 u122 122),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4592 u39 39) u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1360,Z5301,Z1360,Z1360⟩,⟨(R u45 Z2297 45),(R (R (R Z5818 u39 39) u103 103) u112 112),(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3531,(R (R Z7501 u24 24) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z671,(R Z4789 u72 72),Z671,Z671⟩,⟨(R u93 Z1527 93),Z5417,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u113 Z2511 113),Z6276,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3793,(R (R Z7710 u92 92) u123 123),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4188,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z992,Z5088,Z992,Z992⟩,⟨Z1821,(R Z5554 u112 112),Z1821,Z1821⟩,⟨(R Z2839 u103 103),Z6793,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z4442,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1180,Z5210,Z1180,Z1180⟩,⟨(R u56 Z2046 56),(R Z5688 u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨Z3328,(R Z7110 u24 24),Z3328,Z3328⟩⟩,⟨⟨Z502,(R (R (R Z4632 u39 39) u103 103) u112 112),Z502,Z502⟩,⟨(R (R Z1409 u92 92) u123 123),Z5328,(R (R Z1409 u92 92) u123 123),(R (R Z1409 u92 92) u123 123)⟩,⟨(R u109 Z2320 109),Z5922,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3614,(R Z7529 u123 123),Z3614,Z3614⟩⟩,⟨⟨(R u80 Z755 80),(R Z4814 u72 72),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u29 Z1565 29),Z5437,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u49 Z2530 49),Z6420,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3852,(R Z7810 u123 123),Z3852,Z3852⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4273,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u92 92),(R Z5110 u112 112),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u108 Z1853 108),Z5589,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2965,(R Z6830 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z291,Z4487,Z291,Z291⟩,⟨Z1238,(R Z5230 u112 112),Z1238,Z1238⟩,⟨(R u109 Z2121 109),(R (R Z5725 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3395,(R (R Z7227 u24 24) u92 92),Z3395,Z3395⟩⟩,⟨⟨(R u12 Z522 12),Z4688,(R u12 Z522 12),(R u12 Z522 12)⟩,⟨(R u29 Z1471 29),(R (R Z5355 u39 39) u103 103),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2360 109),(R Z6020 u122 122),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3651,(R (R Z7572 u24 24) u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4838 u72 72),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1627 u16 16) u24 24),Z5463,(R (R Z1627 u16 16) u24 24),(R (R Z1627 u16 16) u24 24)⟩,⟨(R u49 Z2591 49),(R (R Z6488 u24 24) u123 123),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4339 u39 39) u103 103),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1114,Z5136,Z1114,Z1114⟩,⟨Z1936,(R Z5620 u112 112),Z1936,Z1936⟩,⟨(R u109 (R u93 Z3141 93) 109),Z6903,(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z340,Z4528,Z340,Z340⟩,⟨Z1316,Z5267,Z1316,Z1316⟩,⟨(R Z2187 u122 122),(R Z5769 u112 112),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3465,(R Z7314 u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u12 Z567 12),(R Z4761 u72 72),(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u93 Z1494 93),Z5381,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2424 109),(R Z6192 u92 92),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3735,(R (R Z7661 u24 24) u116 116),Z3735,Z3735⟩⟩,⟨⟨Z924,(R Z4867 u72 72),Z924,Z924⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5497,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u56 Z2737 56),(R Z6560 u122 122),(R u56 Z2737 56),(R u56 Z2737 56)⟩,(R Z4005 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4148,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z970,Z5071,Z970,Z970⟩,⟨Z1763,(R Z5527 u112 112),Z1763,Z1763⟩,⟨(R Z2786 u120 120),(R Z6684 u123 123),(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R (R Z188 u72 72) u76 76),(R Z4402 u112 112),(R (R Z188 u72 72) u76 76),(R (R Z188 u72 72) u76 76)⟩,⟨Z1145,(R Z5185 u112 112),Z1145,Z1145⟩,⟨Z1971,(R (R Z5664 u39 39) u103 103),Z1971,Z1971⟩,⟨(R u128 (R u124 Z3291 124) 128),Z7054,(R u128 (R u124 Z3291 124) 128),(R u128 (R u124 Z3291 124) 128)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4602 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1374,Z5312,Z1374,Z1374⟩,⟨(R u45 Z2301 45),(R (R Z5826 u39 39) u103 103),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3540,(R (R Z7506 u24 24) u116 116),Z3540,Z3540⟩⟩,⟨⟨(R Z695 u16 16),(R Z4797 u72 72),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1531 93),(R (R Z5423 u39 39) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u113 Z2516 113),Z6352,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3823,(R Z7742 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4215,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z999,Z5093,Z999,Z999⟩,⟨Z1828,(R (R Z5560 u39 39) u103 103),Z1828,Z1828⟩,⟨(R u56 Z2852 56),(R Z6800 u116 116),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨Z250,(R Z4451 u112 112),Z250,Z250⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨(R u56 Z2050 56),Z5697,(R u56 Z2050 56),(R u56 Z2050 56)⟩,⟨Z3337,(R Z7120 u92 92),Z3337,Z3337⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4646 u39 39) u103 103),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1414,(R Z5335 u112 112),Z1414,Z1414⟩,⟨(R u109 Z2325 109),Z5968,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3618,(R Z7540 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4818 u39 39) u72 72) u103 103),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u29 Z1569 29),Z5443,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2555 113),(R Z6440 u122 122),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3861⟩⟩,⟨⟨⟨Z88,Z4288,Z88,Z88⟩,⟨(R (R Z1040 u92 92) u116 116),Z5116,(R (R Z1040 u92 92) u116 116),(R (R Z1040 u92 92) u116 116)⟩,⟨(R Z1867 u116 116),Z5596,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R Z2972 u60 60),(R (R Z6837 u92 92) u123 123),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z295 u72 72),Z4510,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R Z1253 u72 72) u120 120),Z5236,(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨Z2136,(R (R Z5731 u39 39) u103 103),Z2136,Z2136⟩,⟨Z3434,(R Z7240 u92 92),Z3434,Z3434⟩⟩,⟨⟨Z551,(R Z4706 u112 112),Z551,Z551⟩,⟨(R u29 Z1475 29),Z5362,(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u109 Z2364 109),Z6072,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3675,(R Z7625 u123 123),Z3675,Z3675⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4842 u72 72),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R (R Z1631 u16 16) u24 24) u64 64),(R Z5476 u112 112),(R (R (R Z1631 u16 16) u24 24) u64 64),(R (R (R Z1631 u16 16) u24 24) u64 64)⟩,⟨(R (R Z2626 u116 116) u123 123),(R (R Z6512 u92 92) u116 116),(R (R Z2626 u116 116) u123 123),(R (R Z2626 u116 116) u123 123)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4350 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1119 u24 24),Z5146,(R Z1119 u24 24),(R Z1119 u24 24)⟩,⟨Z1943,(R (R (R Z5627 u39 39) u103 103) u112 112),Z1943,Z1943⟩,⟨Z3158,(R Z6948 u92 92),Z3158,Z3158⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4535 u112 112),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1323,Z5279,Z1323,Z1323⟩,⟨(R Z2212 u44 44),(R (R Z5794 u39 39) u103 103),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3491,(R (R Z7337 u24 24) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),(R Z4770 u72 72),(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u93 Z1499 93),Z5388,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),(R Z6212 u116 116),(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,⟨Z3759,(R (R Z7665 u24 24) u123 123),Z3759,Z3759⟩⟩,⟨⟨Z928,(R Z4875 u72 72),Z928,Z928⟩,⟨Z1723,Z5508,Z1723,Z1723⟩,⟨(R u56 Z2748 56),Z6584,(R u56 Z2748 56),(R u56 Z2748 56)⟩,(R Z4016 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4159 u39 39) u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z980,Z5075,Z980,Z980⟩,⟨Z1799,(R (R Z5534 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u56 Z2796 56),(R Z6719 u24 24),(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨(R (R Z192 u72 72) u76 76),Z4422,(R (R Z192 u72 72) u76 76),(R (R Z192 u72 72) u76 76)⟩,⟨Z1167,Z5194,Z1167,Z1167⟩,⟨Z1975,(R (R Z5672 u39 39) u103 103),Z1975,Z1975⟩,⟨(R u128 (R (R Z3314 u112 112) u120 120) 128),(R Z7084 u92 92),(R u128 (R (R Z3314 u112 112) u120 120) 128),(R u128 (R (R Z3314 u112 112) u120 120) 128)⟩⟩,⟨⟨(R u12 Z470 12),Z4618,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1381,Z5317,Z1381,Z1381⟩,⟨(R u45 Z2305 45),(R (R Z5837 u39 39) u103 103),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3570,(R Z7513 u92 92),Z3570,Z3570⟩⟩,⟨⟨(R u80 Z712 80),(R Z4801 u72 72),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u93 Z1535 93),Z5429,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨Z2522,Z6368,Z2522,Z2522⟩,⟨Z3830,(R Z7761 u123 123),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4235 u112 112),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1009,(R Z5097 u112 112),Z1009,Z1009⟩,⟨Z1837,(R Z5567 u112 112),Z1837,Z1837⟩,⟨Z2893,(R (R Z6818 u24 24) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z267,Z4467,Z267,Z267⟩,⟨Z1196,Z5221,Z1196,Z1196⟩,⟨(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),Z5708,(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120),(R (R (R (R Z2081 u72 72) u103 103) u112 112) u120 120)⟩,⟨Z3352,(R Z7176 u24 24),Z3352,Z3352⟩⟩,⟨⟨(R Z511 u76 76),(R Z4655 u112 112),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u12 Z1421 12),Z5342,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2331 45),Z5989,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3633,(R Z7544 u123 123),Z3633,Z3633⟩⟩,⟨⟨(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R Z4826 u72 72),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z825 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1583 93),Z5448,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2576 49),(R (R Z6452 u24 24) u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4308,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u29 Z1050 29),(R Z5122 u112 112),(R u29 Z1050 29),(R u29 Z1050 29)⟩,⟨(R Z1894 u39 39),Z5601,(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z3019,Z6848,Z3019,Z3019⟩⟩,⟨⟨Z300,Z4516,Z300,Z300⟩,⟨(R u93 Z1286 93),Z5245,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2157 u44 44),(R Z5745 u112 112),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3454,Z7268,Z3454,Z3454⟩⟩,⟨⟨Z557,(R Z4751 u72 72),Z557,Z557⟩,⟨(R u93 Z1484 93),(R Z5368 u112 112),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2383 45),(R Z6124 u24 24),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3708,(R (R (R Z7637 u24 24) u92 92) u116 116),Z3708,Z3708⟩⟩,⟨⟨Z901,(R (R (R Z4851 u39 39) u72 72) u103 103),Z901,Z901⟩,⟨(R u80 Z1646 80),(R (R (R Z5483 u39 39) u103 103) u112 112),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2708 113),(R (R Z6528 u92 92) u123 123),(R u113 Z2708 113),(R u113 Z2708 113)⟩,(R Z3991 u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4367,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z5163,Z1128,Z1128⟩,⟨Z1948,Z5637,Z1948,Z1948⟩,⟨(R Z3182 u64 64),(R Z6953 u116 116),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z357,Z4550,Z357,Z357⟩,⟨Z1341,(R (R Z5285 u39 39) u103 103),Z1341,Z1341⟩,⟨(R u108 Z2222 108),Z5801,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3498,(R Z7390 u123 123),Z3498,Z3498⟩⟩,⟨⟨(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R Z4776 u39 39) u72 72) u103 103),(R (R (R u12 Z591 12) u16 16) u44 44),(R (R (R u12 Z591 12) u16 16) u44 44)⟩,⟨(R u29 Z1503 29),(R (R Z5396 u39 39) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u49 Z2492 49),(R Z6228 u123 123),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3763,(R (R Z7679 u24 24) u122 122),Z3763,Z3763⟩⟩,⟨⟨Z932,(R (R (R Z4881 u39 39) u72 72) u103 103),Z932,Z932⟩,⟨Z1735,(R (R Z5513 u39 39) u103 103),Z1735,Z1735⟩,⟨Z2768,(R Z6608 u116 116),Z2768,Z2768⟩,(R Z4024 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4170 u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z986,Z5081,Z986,Z986⟩,⟨Z1815,Z5549,Z1815,Z1815⟩,⟨(R Z2835 u120 120),(R Z6767 u24 24),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨(R u65 Z221 65),Z4431,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1172 u24 24),Z5206,(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨(R u56 Z2042 56),(R (R Z5681 u39 39) u103 103),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3320,(R Z7089 u116 116),Z3320,Z3320⟩⟩,⟨⟨Z478,(R (R Z4627 u39 39) u103 103),Z478,Z478⟩,⟨Z1400,(R Z5322 u112 112),Z1400,Z1400⟩,⟨(R u109 Z2315 109),(R Z5855 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3589,(R (R Z7520 u92 92) u123 123),Z3589,Z3589⟩⟩,⟨⟨(R Z745 u16 16),(R Z4806 u72 72),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1555 29),Z5433,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u49 Z2526 49),(R Z6404 u24 24),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3847,(R Z7803 u116 116),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4254,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1016,Z5103,Z1016,Z1016⟩,⟨(R u108 Z1846 108),Z5576,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2952,(R Z6824 u24 24),Z2952,Z2952⟩⟩,⟨⟨Z281,Z4475,Z281,Z281⟩,⟨Z1200,Z5226,Z1200,Z1200⟩,⟨Z2107,Z5719,Z2107,Z2107⟩,⟨Z3375,Z7205,Z3375,Z3375⟩⟩,⟨⟨(R u12 Z517 12),Z4669,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R Z1435 u60 60),Z5350,(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u45 Z2336 45),Z6000,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3642,(R Z7559 u123 123),Z3642,Z3642⟩⟩,⟨⟨(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R (R Z4830 u39 39) u72 72) u103 103),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112),(R (R u80 (R (R Z829 u72 72) u76 76) 80) u112 112)⟩,⟨(R u93 Z1593 93),Z5455,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2586 49),(R (R Z6472 u24 24) u116 116),(R u49 Z2586 49),(R u49 Z2586 49)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4326,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u93 Z1082 93),Z5129,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R Z1920 u103 103),(R (R Z5609 u39 39) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R Z3024 u60 60),(R Z6861 u123 123),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨Z314,(R (R Z4523 u39 39) u103 103),Z314,Z314⟩,⟨(R u93 Z1299 93),Z5256,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2171,(R Z5756 u112 112),Z2171,Z2171⟩,⟨Z3460,(R Z7309 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R Z561 u76 76),(R Z4755 u72 72),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1489 93),Z5375,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2395 45),Z6172,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3719,(R Z7644 u24 24),Z3719,Z3719⟩⟩,⟨⟨Z920,(R Z4859 u72 72),Z920,Z920⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5489 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2720 113),Z6540,(R u113 Z2720 113),(R u113 Z2720 113)⟩,(R Z3999 u72 72)⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4386,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1134,(R (R (R Z5167 u39 39) u103 103) u112 112),Z1134,Z1134⟩,⟨Z1956,(R Z5645 u112 112),Z1956,Z1956⟩,⟨Z3211,(R Z6977 u24 24),Z3211,Z3211⟩⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z4559 u39 39) u103 103),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R (R Z1356 u92 92) u122 122),(R Z5293 u112 112),(R (R Z1356 u92 92) u122 122),(R (R Z1356 u92 92) u122 122)⟩,⟨(R u124 (R u108 Z2271 108) 124),(R Z5809 u112 112),(R u124 (R u108 Z2271 108) 124),(R u124 (R u108 Z2271 108) 124)⟩,⟨Z3506,Z7492,Z3506,Z3506⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z4785 u72 72),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1507 29),Z5406,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2507 113),Z6253,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3769,(R (R Z7706 u92 92) u116 116),Z3769,Z3769⟩⟩,⟨⟨Z941,(R Z4903 u72 72),Z941,Z941⟩,⟨Z1750,Z5519,Z1750,Z1750⟩,⟨Z2778,(R Z6624 u123 123),Z2778,Z2778⟩,(R Z4043 u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4132,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z967,Z5064,Z967,Z967⟩,⟨Z1760,(R (R Z5524 u39 39) u103 103),Z1760,Z1760⟩,⟨(R Z2783 u120 120),Z6676,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z164,Z4394,Z164,Z164⟩,⟨Z1142,(R Z5178 u112 112),Z1142,Z1142⟩,⟨Z1965,(R Z5658 u112 112),Z1965,Z1965⟩,⟨(R u128 Z3245 128),(R Z7029 u123 123),(R u128 Z3245 128),(R u128 Z3245 128)⟩⟩,⟨⟨(R u65 Z440 65),Z4595,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1368,Z5302,Z1368,Z1368⟩,⟨(R u45 Z2298 45),(R (R Z5821 u39 39) u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3534,(R Z7502 u24 24),Z3534,Z3534⟩⟩,⟨⟨(R Z692 u16 16),(R Z4790 u72 72),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1528 93),Z5418,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u113 Z2512 113),Z6280,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3794,(R (R Z7725 u92 92) u123 123),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4203,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z993,Z5089,Z993,Z993⟩,⟨Z1822,Z5557,Z1822,Z1822⟩,⟨(R u56 Z2841 56),(R Z6794 u24 24),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u65 Z239 65),Z4443,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1181,Z5212,Z1181,Z1181⟩,⟨(R u56 Z2047 56),Z5691,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3331,(R (R Z7112 u24 24) u116 116),Z3331,Z3331⟩⟩,⟨⟨Z503,(R (R Z4642 u39 39) u103 103),Z503,Z503⟩,⟨(R (R Z1410 u92 92) u123 123),Z5329,(R (R Z1410 u92 92) u123 123),(R (R Z1410 u92 92) u123 123)⟩,⟨(R u109 Z2321 109),Z5956,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3615,Z7531,Z3615,Z3615⟩⟩,⟨⟨(R u80 Z756 80),(R Z4815 u72 72),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u29 Z1566 29),(R Z5438 u112 112),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u49 Z2531 49),(R Z6428 u116 116),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3854,(R (R Z7835 u116 116) u123 123),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4277,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1037 u92 92) u116 116),Z5113,(R (R Z1037 u92 92) u116 116),(R (R Z1037 u92 92) u116 116)⟩,⟨(R u108 Z1855 108),(R (R Z5590 u39 39) u103 103),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R Z2968 u60 60),(R Z6831 u92 92),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z292,(R Z4494 u112 112),Z292,Z292⟩,⟨(R (R Z1250 u72 72) u120 120),Z5233,(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u109 Z2122 109),(R (R Z5726 u39 39) u103 103),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3397,(R Z7230 u24 24),Z3397,Z3397⟩⟩,⟨⟨Z528,Z4691,Z528,Z528⟩,⟨(R u29 Z1472 29),Z5356,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2361 109),(R Z6024 u123 123),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3656,(R Z7573 u24 24),Z3656,Z3656⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4839 u72 72),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1628 u24 24) u64 64),(R Z5468 u112 112),(R (R Z1628 u24 24) u64 64),(R (R Z1628 u24 24) u64 64)⟩,⟨(R u113 Z2613 113),(R Z6496 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4340 u39 39) u103 103),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1116 u24 24),Z5137,(R Z1116 u24 24),(R Z1116 u24 24)⟩,⟨Z1937,Z5623,Z1937,Z1937⟩,⟨(R u109 (R u93 Z3147 93) 109),(R Z6920 u24 24),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z343,Z4531,Z343,Z343⟩,⟨Z1318,(R Z5272 u112 112),Z1318,Z1318⟩,⟨Z2189,(R (R Z5789 u39 39) u103 103),Z2189,Z2189⟩,⟨Z3467,(R Z7318 u123 123),Z3467,Z3467⟩⟩,⟨⟨(R u12 Z568 12),(R Z4766 u72 72),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨(R u93 Z1495 93),(R (R Z5382 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R (R Z2433 u103 103) u112 112),Z6193,(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,⟨Z3737,(R Z7662 u24 24),Z3737,Z3737⟩⟩,⟨⟨Z925,(R (R (R Z4868 u39 39) u72 72) u103 103),Z925,Z925⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5498,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2742,(R Z6564 u123 123),Z2742,Z2742⟩,(R Z4006 u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4151,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z971,Z5072,Z971,Z971⟩,⟨Z1765,Z5530,Z1765,Z1765⟩,⟨Z2787,(R Z6692 u122 122),Z2787,Z2787⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z4416,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1146,(R Z5186 u112 112),Z1146,Z1146⟩,⟨Z1972,Z5666,Z1972,Z1972⟩,⟨(R u128 Z3294 128),(R Z7056 u24 24),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨Z455,(R Z4604 u112 112),Z455,Z455⟩,⟨Z1375,Z5314,Z1375,Z1375⟩,⟨(R u45 Z2302 45),(R (R Z5827 u39 39) u103 103),(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3542,(R Z7507 u24 24),Z3542,Z3542⟩⟩,⟨⟨(R u80 Z708 80),(R Z4798 u72 72),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1532 93),Z5424,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u113 Z2517 113),(R Z6354 u24 24),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3826,Z7743,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4223 u39 39) u103 103),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1003,(R (R Z5094 u39 39) u103 103),Z1003,Z1003⟩,⟨Z1830,(R (R (R Z5561 u39 39) u103 103) u112 112),Z1830,Z1830⟩,⟨(R (R u56 (R Z2864 u24 24) 56) u64 64),(R Z6806 u24 24),(R (R u56 (R Z2864 u24 24) 56) u64 64),(R (R u56 (R Z2864 u24 24) 56) u64 64)⟩⟩,⟨⟨Z261,(R Z4452 u112 112),Z261,Z261⟩,⟨Z1190,Z5216,Z1190,Z1190⟩,⟨(R (R (R Z2077 u103 103) u112 112) u120 120),(R Z5700 u112 112),(R (R (R Z2077 u103 103) u112 112) u120 120),(R (R (R Z2077 u103 103) u112 112) u120 120)⟩,⟨Z3339,Z7129,Z3339,Z3339⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4647 u39 39) u103 103),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u12 Z1416 12),Z5338,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u109 Z2328 109),Z5980,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3619,Z7541,Z3619,Z3619⟩⟩,⟨⟨Z776,(R Z4819 u72 72),Z776,Z776⟩,⟨(R u93 Z1580 93),Z5445,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2558 113),(R Z6444 u123 123),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3866⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4294 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1041 u92 92) u116 116),Z5117,(R (R Z1041 u92 92) u116 116),(R (R Z1041 u92 92) u116 116)⟩,⟨Z1871,Z5597,Z1871,Z1871⟩,⟨Z3012,Z6839,Z3012,Z3012⟩⟩,⟨⟨(R Z296 u72 72),Z4511,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1254,Z5238,Z1254,Z1254⟩,⟨Z2144,(R Z5733 u112 112),Z2144,Z2144⟩,⟨Z3437,Z7249,Z3437,Z3437⟩⟩,⟨⟨Z554,(R Z4707 u112 112),Z554,Z554⟩,⟨(R u29 Z1476 29),Z5363,(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u109 Z2365 109),(R Z6080 u116 116),(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3677,(R (R Z7633 u24 24) u92 92),Z3677,Z3677⟩⟩,⟨⟨Z883,(R Z4847 u72 72),Z883,Z883⟩,⟨(R (R (R Z1632 u16 16) u24 24) u64 64),Z5479,(R (R (R Z1632 u16 16) u24 24) u64 64),(R (R (R Z1632 u16 16) u24 24) u64 64)⟩,⟨(R u56 Z2647 56),(R Z6516 u92 92),(R u56 Z2647 56),(R u56 Z2647 56)⟩,(R Z3979 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4352 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1121 u24 24),Z5156,(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨Z1945,(R (R Z5630 u39 39) u103 103),Z1945,Z1945⟩,⟨(R Z3179 u64 64),Z6949,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4536 u112 112),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1327,(R Z5280 u112 112),Z1327,Z1327⟩,⟨(R u108 Z2217 108),(R (R Z5795 u39 39) u103 103),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3493,(R Z7338 u24 24),Z3493,Z3493⟩⟩,⟨⟨(R (R (R u12 Z587 12) u16 16) u44 44),(R Z4771 u72 72),(R (R (R u12 Z587 12) u16 16) u44 44),(R (R (R u12 Z587 12) u16 16) u44 44)⟩,⟨Z1500,Z5389,Z1500,Z1500⟩,⟨(R (R Z2459 u16 16) u64 64),Z6216,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3760,(R (R Z7673 u24 24) u116 116),Z3760,Z3760⟩⟩,⟨⟨Z929,(R (R (R Z4876 u39 39) u72 72) u103 103),Z929,Z929⟩,⟨Z1729,Z5509,Z1729,Z1729⟩,⟨(R u56 Z2749 56),Z6588,(R u56 Z2749 56),(R u56 Z2749 56)⟩,(R (R (R Z4018 u39 39) u72 72) u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4160 u39 39) u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z983,Z5076,Z983,Z983⟩,⟨Z1811,(R Z5537 u112 112),Z1811,Z1811⟩,⟨Z2828,(R Z6736 u24 24),Z2828,Z2828⟩⟩,⟨⟨(R (R Z193 u72 72) u76 76),Z4424,(R (R Z193 u72 72) u76 76),(R (R Z193 u72 72) u76 76)⟩,⟨(R Z1169 u24 24),Z5195,(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z1976,(R Z5675 u112 112),Z1976,Z1976⟩,⟨Z3317,Z7085,Z3317,Z3317⟩⟩,⟨⟨(R u12 Z471 12),Z4619,(R u12 Z471 12),(R u12 Z471 12)⟩,⟨Z1383,Z5318,Z1383,Z1383⟩,⟨(R u45 Z2312 45),(R Z5845 u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3572,(R Z7514 u92 92),Z3572,Z3572⟩⟩,⟨⟨Z715,(R Z4802 u72 72),Z715,Z715⟩,⟨(R u93 Z1536 93),Z5430,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u49 Z2523 49),Z6370,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3831,(R Z7770 u116 116),Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4248,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1010 u24 24),Z5100,(R Z1010 u24 24),(R Z1010 u24 24)⟩,⟨(R Z1840 u44 44),Z5570,(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u49 Z2895 49),(R Z6819 u24 24),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z269,Z4468,Z269,Z269⟩,⟨Z1197,Z5222,Z1197,Z1197⟩,⟨(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R Z5709 u39 39) u103 103),(R (R (R Z2082 u72 72) u112 112) u120 120),(R (R (R Z2082 u72 72) u112 112) u120 120)⟩,⟨Z3357,Z7180,Z3357,Z3357⟩⟩,⟨⟨Z512,(R Z4656 u112 112),Z512,Z512⟩,⟨(R u12 Z1425 12),Z5343,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2332 45),Z5992,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3635,(R Z7552 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R u80 (R Z826 u76 76) 80) u112 112),(R Z4827 u72 72),(R (R u80 (R Z826 u76 76) 80) u112 112),(R (R u80 (R Z826 u76 76) 80) u112 112)⟩,⟨(R u93 Z1590 93),(R Z5449 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2577 49),(R Z6456 u24 24),(R u49 Z2577 49),(R u49 Z2577 49)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4312,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u93 Z1070 93),Z5125,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u109 Z1905 109),(R Z5603 u112 112),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z3021 u60 60),(R Z6850 u116 116),(R Z3021 u60 60),(R Z3021 u60 60)⟩⟩,⟨⟨Z302,Z4520,Z302,Z302⟩,⟨(R u93 Z1287 93),Z5246,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2158 u44 44),(R Z5746 u112 112),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3455,(R Z7285 u123 123),Z3455,Z3455⟩⟩,⟨⟨Z558,(R Z4752 u72 72),Z558,Z558⟩,⟨(R u93 Z1485 93),Z5371,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2385 45),Z6136,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3710,(R (R Z7638 u24 24) u92 92),Z3710,Z3710⟩⟩,⟨⟨Z904,(R Z4852 u72 72),Z904,Z904⟩,⟨(R u128 (R u80 Z1648 80) 128),(R (R Z5486 u39 39) u103 103),(R u128 (R u80 Z1648 80) 128),(R u128 (R u80 Z1648 80) 128)⟩,⟨(R u113 Z2713 113),Z6533,(R u113 Z2713 113),(R u113 Z2713 113)⟩,(R Z3992 u72 72)⟩⟩,⟨⟨⟨Z139,Z4368,Z139,Z139⟩,⟨Z1131,Z5164,Z1131,Z1131⟩,⟨Z1950,(R Z5638 u112 112),Z1950,Z1950⟩,⟨Z3183,Z6955,Z3183,Z3183⟩⟩,⟨⟨Z360,Z4551,Z360,Z360⟩,⟨Z1350,(R (R (R Z5287 u39 39) u103 103) u112 112),Z1350,Z1350⟩,⟨(R u108 Z2224 108),(R Z5802 u112 112),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3500,(R Z7489 u24 24),Z3500,Z3500⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R Z4777 u72 72),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1504 29),(R Z5398 u112 112),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u49 Z2496 49),Z6244,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3764,(R (R Z7680 u24 24) u123 123),Z3764,Z3764⟩⟩,⟨⟨Z933,(R (R (R Z4882 u39 39) u72 72) u103 103),Z933,Z933⟩,⟨Z1736,Z5514,Z1736,Z1736⟩,⟨Z2769,Z6612,Z2769,Z2769⟩,(R (R Z4030 u72 72) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4172 u112 112),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z988,(R Z5083 u112 112),Z988,Z988⟩,⟨(R Z1817 u103 103),(R (R Z5551 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R Z2836 u103 103) u120 120),(R Z6768 u92 92),(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z226 65),Z4435,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1173 u24 24),Z5207,(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2043,(R (R (R Z5682 u39 39) u103 103) u112 112),Z2043,Z2043⟩,⟨Z3325,Z7091,Z3325,Z3325⟩⟩,⟨⟨Z491,(R (R Z4628 u39 39) u103 103),Z491,Z491⟩,⟨Z1403,Z5325,Z1403,Z1403⟩,⟨(R u109 Z2316 109),(R Z5856 u112 112),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3591,Z7522,Z3591,Z3591⟩⟩,⟨⟨(R Z746 u16 16),(R Z4811 u72 72),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1556 29),Z5434,(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u49 Z2527 49),(R Z6408 u92 92),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3848,(R (R Z7805 u116 116) u122 122),Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4258,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1018,Z5106,Z1018,Z1018⟩,⟨Z1848,(R Z5579 u112 112),Z1848,Z1848⟩,⟨Z2953,(R Z6825 u24 24),Z2953,Z2953⟩⟩,⟨⟨Z282,Z4476,Z282,Z282⟩,⟨Z1228,(R (R Z5227 u39 39) u103 103),Z1228,Z1228⟩,⟨(R u109 Z2110 109),(R Z5720 u112 112),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3385,Z7206,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z518 12),Z4671,(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R u29 Z1468 29),Z5351,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2337 45),(R Z6008 u116 116),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3644,(R (R Z7567 u24 24) u92 92),Z3644,Z3644⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4831 u72 72),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1594 93),(R (R Z5456 u39 39) u103 103),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2587 49),(R Z6476 u24 24),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4332,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u93 Z1083 93),Z5131,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1924,Z5616,Z1924,Z1924⟩,⟨Z3105,(R Z6876 u123 123),Z3105,Z3105⟩⟩,⟨⟨(R Z322 u39 39),(R (R Z4524 u39 39) u103 103),(R Z322 u39 39),(R Z322 u39 39)⟩,⟨Z1304,Z5257,Z1304,Z1304⟩,⟨(R u108 Z2175 108),Z5759,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3462,Z7310,Z3462,Z3462⟩⟩,⟨⟨(R Z562 u76 76),(R Z4756 u72 72),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1490 93),Z5376,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2398 45),Z6180,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3722,(R Z7647 u24 24),Z3722,Z3722⟩⟩,⟨⟨Z921,(R (R (R Z4860 u39 39) u72 72) u103 103),Z921,Z921⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5492,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2731,(R Z6548 u116 116),Z2731,Z2731⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4388,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1135,(R (R Z5170 u39 39) u103 103),Z1135,Z1135⟩,⟨Z1960,(R Z5646 u112 112),Z1960,Z1960⟩,⟨(R Z3232 u64 64),(R Z6978 u24 24),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R (R Z379 u16 16) u24 24),(R (R Z4560 u39 39) u103 103),(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R Z1357 u92 92) u122 122),Z5296,(R (R Z1357 u92 92) u122 122),(R (R Z1357 u92 92) u122 122)⟩,⟨(R u124 (R u108 Z2276 108) 124),(R Z5810 u112 112),(R u124 (R u108 Z2276 108) 124),(R u124 (R u108 Z2276 108) 124)⟩,⟨Z3512,Z7493,Z3512,Z3512⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4786 u72 72),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1508 29),Z5407,(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u113 Z2508 113),Z6256,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3771,(R Z7707 u92 92),Z3771,Z3771⟩⟩,⟨⟨Z958,Z5058,Z958,Z958⟩,⟨Z1752,Z5520,Z1752,Z1752⟩,⟨Z2779,(R Z6656 u116 116),Z2779,Z2779⟩,(R Z4044 u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30952 ok30952)
