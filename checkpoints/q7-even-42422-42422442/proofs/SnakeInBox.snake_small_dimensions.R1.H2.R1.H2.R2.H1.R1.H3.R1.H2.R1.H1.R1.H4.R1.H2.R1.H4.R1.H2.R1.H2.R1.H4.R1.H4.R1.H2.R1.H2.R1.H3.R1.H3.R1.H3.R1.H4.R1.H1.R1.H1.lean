import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1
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
private def s36240 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 1044943975603830854) (lf 155653)) (node (lf 10920940896786848202760) (lf 109964250038344) (lf 114360215797796) (lf 10920940896786848202760)) (node (lf 117111478853765) (lf 95668115193886) (lf 117111478853765) (lf 117111478853765)) (node (lf 15503777959) (lf 1135012667670364224) (lf 15503777959) (lf 15503777959))) (node (node (lf 4899086345) (lf 3383707) (lf 7231871349203642138632) (lf 4899086345)) (node (lf 26941189365777) (lf 783712100156669968) (lf 8560181064089500958776) (lf 26941189365777)) (node (lf 100344827885064449117683724) (lf 9150368781461153497132) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 130857723298000) (lf 1117015861346893920) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 12013723795) (lf 107212853723164) (lf 7674638245168773726220) (lf 12013723795)) (node (lf 135802102669491) (lf 954868679756480528) (lf 135802102669491) (lf 135802102669491)) (node (lf 12617996332616565440534) (lf 819750798149206062) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147497) (lf 792718756098211854) (lf 8121147497) (lf 8121147497))) (node (node (lf 8191210140077751713934) (lf 1135014320159031342) (lf 134149948997646) (lf 8191210140077751713934)) (node (lf 4362575917) (lf 7084360458003596869660) (lf 4362575917) (lf 4362575917)) (node (lf 15101321431) (lf 9150548929844295155764) (lf 15101321431) (lf 15101321431)) (node (lf 3211535) (lf 1130512369261789222) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3408215) (lf 15838961772) (lf 1597579)) (node (lf 59926672416805) (lf 112161125810252) (lf 9076590809066900946982) (lf 59926672416805)) (node (lf 127008023044231) (lf 100066161770526) (lf 127008023044231) (lf 127008023044231)) (node (lf 15906726091) (lf 1117002667207360584) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582149) (lf 100066497314832) (lf 101164197019656) (lf 24740152582149)) (node (lf 7717953587) (lf 918821190502694928) (lf 134153572876356) (lf 7717953587)) (node (lf 8117504253868195217548) (lf 7379562415175108132908) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727329415253) (lf 882790748243132424) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1237015) (lf 1134996726899245086) (lf 108861046964236) (lf 1237015)) (node (lf 9076653868811560468630) (lf 14227767312) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778323) (lf 9150503890549486485550) (lf 778323) (lf 778323)) (node (lf 136905574121656) (lf 747682760227078164) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 1400995) (lf 1116999922052169780) (lf 8707908119275567382548) (lf 1400995)) (node (lf 16980091053) (lf 7822284264148849655836) (lf 16980091053) (lf 16980091053)) (node (lf 1892581) (lf 9298059833138968330294) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 882802294390292528) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3309923) (lf 1130538762775740532) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 1335422) (lf 9076734924254977064998) (lf 8707709976289488486564)) (node (lf 57729796874249) (lf 9298059819944828796958) (lf 57729796874249) (lf 57729796874249)) (node (lf 15906726093) (lf 9298167931624653324364) (lf 15906726093) (lf 15906726093))) (node (node (lf 17043571204107) (lf 138549404860432) (lf 9003056017858387312648) (lf 17043571204107)) (node (lf 93091568025198314593337380) (lf 94566456066064) (lf 134155988795496) (lf 93091568025198314593337380)) (node (lf 15101206733) (lf 7896125292435443646508) (lf 15101206733) (lf 15101206733)) (node (lf 136905641074869) (lf 698139315498287116) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 1237129) (lf 918841537910636588) (lf 7674521152677973508110) (lf 1237129)) (node (lf 136902151184567) (lf 6346391615862070296604) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728667) (lf 1008901982499110958) (lf 1728667) (lf 1728667)) (node (lf 9335178535360133824700) (lf 891797948437413910) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3154436103) (lf 1135007172595253302) (lf 114359276273686) (lf 3154436103)) (node (lf 12953575583) (lf 918820094346887196) (lf 12953575583) (lf 12953575583)) (node (lf 7852597349) (lf 9150593966940080570422) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 1130511270958104632) (lf 3375405) (lf 3375405)))) (node (node (node (lf 2617434119) (lf 3359091) (lf 7674485120582419595272) (lf 2617434119)) (node (lf 105015240155303) (lf 1117015863829921888) (lf 107763951239216) (lf 105015240155303)) (node (lf 1044949476249731208) (lf 9298113863140357341214) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 69826438324271) (lf 15033417824) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 44531361898509) (lf 918823944650850332) (lf 6125057699778824273932) (lf 44531361898509)) (node (lf 9002857885867424759956) (lf 1008905279020367888) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12544308438262509879316) (lf 963864886713696300) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 136905775538391) (lf 936833944040112140) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 10478164980977407000588) (lf 810743601377476654) (lf 7231916388498450808846) (lf 10478164980977407000588)) (node (lf 1548459) (lf 94568469331996) (lf 1548459) (lf 1548459)) (node (lf 15101305037) (lf 8265042163909842763828) (lf 15101305037) (lf 15101305037)) (node (lf 3219847) (lf 16845668388) (lf 3219847) (lf 3219847))) (node (node (lf 3288653833) (lf 1116998268757762112) (lf 7305703376888051138596) (lf 3288653833)) (node (lf 614467) (lf 1116978477951549468) (lf 614467) (lf 614467)) (node (lf 1892455) (lf 116561118134336) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1130517868833275972) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 1130537660177088582) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 13691805772) (lf 134151425392676) (lf 90068884478223274941366282)) (node (lf 7822338331541218279556) (lf 9150368773764572102686) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13282196222757368004680) (lf 918844283602698312) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 109960357789828) (lf 3539327) (lf 8707610875103090622472) (lf 109960357789828)) (node (lf 4362477613) (lf 900805692213133328) (lf 129754720993336) (lf 4362477613)) (node (lf 114912724082885) (lf 7527082324569524437036) (lf 114912724082885) (lf 114912724082885)) (node (lf 130857454665904) (lf 1130480481410842632) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 46732801187861) (lf 819744752982736926) (lf 7231952416195958210572) (lf 46732801187861)) (node (lf 135802102669479) (lf 105561572507664) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116164759) (lf 7822284274044454305838) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121131065) (lf 882790748645785614) (lf 8121131065) (lf 8121131065))) (node (node (lf 1581215) (lf 819754099167117364) (lf 6494001592850987663380) (lf 1581215)) (node (lf 4094074909) (lf 9150395794262824747036) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1008905281033994292) (lf 1843297) (lf 1843297)) (node (lf 3408145) (lf 16845684774) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1089541) (lf 3391835) (lf 16846323828) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 14227767363) (lf 8560118003799113007142) (lf 90673421238059478307651620)) (node (lf 8486466154191170060422) (lf 9297978755151535980574) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 123158993305676) (lf 15772246187) (lf 15772246187))) (node (node (lf 42334217805837) (lf 109964249595920) (lf 107761266884616) (lf 42334217805837)) (node (lf 12282388627) (lf 1134993975837704208) (lf 8707800060372300988486) (lf 12282388627)) (node (lf 8707854109071898083468) (lf 7896071249239915102252) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329169461) (lf 936833943771676680) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159251) (lf 86869874860062) (lf 8707800028486463782924) (lf 12282159251)) (node (lf 66524279136309) (lf 16912449552) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608356753915930) (lf 123156980039726) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2072827) (lf 10403086356) (lf 2072827) (lf 2072827))) (node (node (lf 6778363941) (lf 98964502765620) (lf 6494001593950499291158) (lf 6778363941)) (node (lf 4362592311) (lf 864776898818342940) (lf 4362592311) (lf 4362592311)) (node (lf 1876131) (lf 8265060179407863906358) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 936845489918836784) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074183301) (lf 3309929) (lf 6124949611188743929864) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1008922871206674499) (lf 135251071254566) (lf 8707709976289488437388)) (node (lf 128107132035271) (lf 8265060166213724373022) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980484325) (lf 1135019264740130892) (lf 16980484325) (lf 16980484325))) (node (node (lf 9961448974183116652550) (lf 8456265744) (lf 6789041407241773760524) (lf 9961448974183116652550)) (node (lf 99517816152213) (lf 11677319184) (lf 135255768875116) (lf 99517816152213)) (node (lf 5839167571) (lf 918828890439909420) (lf 5839167571) (lf 5839167571)) (node (lf 9298276040563618513108) (lf 738675560435449868) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1515669) (lf 954857689941966892) (lf 6125057700878335901710) (lf 1515669)) (node (lf 16711622837) (lf 7526983236581629083676) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 8264961099116549947444) (lf 1810525) (lf 1810525)) (node (lf 8523849825) (lf 16845553686) (lf 8523849825) (lf 8523849825))) (node (node (lf 100617059360903) (lf 918839888039215168) (lf 134150485868566) (lf 100617059360903)) (node (lf 864796144030826654) (lf 138548935098396) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6778560549) (lf 1116992771602710582) (lf 6778560549) (lf 6778560549)) (node (lf 3506477) (lf 1130517868027969592) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10134560903) (lf 3309943) (lf 9002650693891923230728) (lf 10134560903)) (node (lf 105015105872015) (lf 123156242088032) (lf 108863462883376) (lf 105015105872015)) (node (lf 15772246155) (lf 9150593953745941037086) (lf 15772246155) (lf 15772246155)) (node (lf 16040911023) (lf 9150548947436481200212) (lf 16040911023) (lf 16040911023))) (node (node (lf 26939175837705) (lf 954852741669879836) (lf 90169349013516) (lf 26939175837705)) (node (lf 1499191) (lf 864791188308672528) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 9298276000423524368428) (lf 121510330671253) (lf 121510330671253)) (node (lf 136905775308983) (lf 1130531059214909452) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 10537312397) (lf 900827139535339566) (lf 8707655914397899292686) (lf 10537312397)) (node (lf 1564843) (lf 9297933718055750565916) (lf 1564843) (lf 1564843)) (node (lf 16980353237) (lf 7896125296833490157620) (lf 16980353237) (lf 16980353237)) (node (lf 3326211) (lf 1130533259848810532) (lf 3326211) (lf 3326211))) (node (node (lf 7046750217) (lf 105564056043584) (lf 8781442902787499622436) (lf 7046750217)) (node (lf 1663171) (lf 7084324430306089467934) (lf 1663171) (lf 1663171)) (node (lf 7449927751) (lf 138551351017536) (lf 7449927751) (lf 7449927751)) (node (lf 3522875) (lf 16845930564) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3211601) (lf 16846028880) (lf 1335429)) (node (lf 11745452171) (lf 1008918477656555596) (lf 9076897052742051069988) (lf 11745452171)) (node (lf 1630279) (lf 7379508364282998194206) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 138551887888456) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 89620801110032) (lf 7674638242969750470664) (lf 11476770955)) (node (lf 106114751783085) (lf 1008892084880637968) (lf 8707908139066776682552) (lf 106114751783085)) (node (lf 130305886871693) (lf 9150395803058917769260) (lf 130305886871693) (lf 130305886871693)) (node (lf 16577896691) (lf 738675560167014408) (lf 16577896691) (lf 16577896691))) (node (node (lf 14295408787) (lf 918823944785068062) (lf 8560117989505461846028) (lf 14295408787)) (node (lf 105015642742935) (lf 1135017065582231568) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951430) (lf 864786794422992942) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554745) (lf 10403037198) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 1843393) (lf 918833290969448500) (lf 101165002326036) (lf 1843393)) (node (lf 8389107741) (lf 7527091322972686172188) (lf 8389107741) (lf 8389107741)) (node (lf 123709958095056) (lf 7527136373262611120182) (lf 123709958095056) (lf 123709958095056)) (node (lf 3162391) (lf 1130533259983028262) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 1130534363923857512) (lf 1409392645)) (node (lf 97318390292621) (lf 15033720928) (lf 107763280150566) (lf 97318390292621)) (node (lf 57729259987013) (lf 105563719991326) (lf 57729259987013) (lf 57729259987013)) (node (lf 68726792429613) (lf 7896161338824648720460) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 112711552835717) (lf 1335312) (lf 8560226073697495678984) (lf 112711552835717)) (node (lf 31339638579237) (lf 864785690750451728) (lf 134153707094086) (lf 31339638579237)) (node (lf 53331750395921) (lf 864785694911365164) (lf 53331750395921) (lf 53331750395921)) (node (lf 136905641320629) (lf 1044920334828765192) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 12282159239) (lf 810742501865848876) (lf 134149814779916) (lf 12282159239)) (node (lf 4362543157) (lf 1135023662652096528) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 8265096203806836424750) (lf 2056413) (lf 2056413)) (node (lf 8389566573) (lf 1130533258775068692) (lf 8389566573) (lf 8389566573))) (node (node (lf 125906229502117) (lf 918834390481076278) (lf 6789194535126662774806) (lf 125906229502117)) (node (lf 4228309039) (lf 9298059818845317169180) (lf 4228309039) (lf 4228309039)) (node (lf 1892515) (lf 117659958689846) (lf 1892515) (lf 1892515)) (node (lf 3195173) (lf 1130531061630828592) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3309933) (lf 76974940848136) (lf 1105927)) (node (lf 61026184060943) (lf 1135023662652096579) (lf 7231952435987167510576) (lf 61026184060943)) (node (lf 114912455598217) (lf 116558836432926) (lf 114912455598217) (lf 114912455598217)) (node (lf 16980484269) (lf 138552693194836) (lf 16980484269) (lf 16980484269))) (node (node (lf 783713206178758790) (lf 878296495806578716) (lf 6051198665889813790732) (lf 783713206178758790)) (node (lf 101716973625493) (lf 1135002771930857488) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 138550008840236) (lf 16309215443) (lf 16309215443)) (node (lf 9298262528114529304756) (lf 792718755963994124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 237595) (lf 1116987276527599660) (lf 6494001589552452780046) (lf 237595)) (node (lf 499755) (lf 9150296715071022415900) (lf 499755) (lf 499755)) (node (lf 6510321693) (lf 105565196386356) (lf 6510321693) (lf 6510321693)) (node (lf 8523620417) (lf 792723704772952100) (lf 8523620417) (lf 8523620417))) (node (node (lf 1035923583015338118) (lf 12885450816) (lf 6789149506826970382372) (lf 1035923583015338118)) (node (lf 12953575609) (lf 954848891365916700) (lf 12953575609) (lf 12953575609)) (node (lf 15638241445) (lf 7822320312737077985344) (lf 15638241445) (lf 15638241445)) (node (lf 3506479) (lf 1130531062167699512) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208351879) (lf 3375485) (lf 6493992579054663139336) (lf 11208351879)) (node (lf 8781505959783715651750) (lf 1135043458626453624) (lf 130853695766576) (lf 8781505959783715651750)) (node (lf 59928551710789) (lf 1116979577463177246) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960177) (lf 1008922873220038740) (lf 16040960177) (lf 16040960177))) (node (node (lf 10035244958226898321416) (lf 1116982328255512604) (lf 6494001588452941152268) (lf 10035244958226898321416)) (node (lf 65424767508503) (lf 954863182198259728) (lf 65424767508503) (lf 65424767508503)) (node (lf 990909030104334484) (lf 98967723868206) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1117028513516142774) (lf 1098963530625744908) (lf 1117028513516142774) (lf 1117028513516142774))) (node (node (lf 8117414155484147122316) (lf 13087653934) (lf 107761669537806) (lf 8117414155484147122316)) (node (lf 1466523) (lf 7527055294175667142684) (lf 1466523) (lf 1466523)) (node (lf 9298167940976408625308) (lf 918833288486420532) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 3514795) (lf 792724804284579878) (lf 3514795) (lf 3514795))) (node (node (lf 3825508361) (lf 918844288233209928) (lf 101166076067876) (lf 3825508361)) (node (lf 97926681115943860034904130) (lf 7895981169550786134046) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 16577798375) (lf 9298113881832055013440) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 1071964473856475204) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335431) (lf 3424597) (lf 1107999867945271376) (lf 1335431)) (node (lf 1417261) (lf 1117004865827602499) (lf 96768163708966) (lf 1417261)) (node (lf 12027736550504384708614) (lf 9150395795362336374814) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1925227) (lf 9150593976835685220424) (lf 1925227) (lf 1925227))) (node (node (lf 7453250302387237781643) (lf 95668450738192) (lf 9002803816279254106120) (lf 7453250302387237781643)) (node (lf 105564995961004) (lf 774706000279355408) (lf 8707800059272789360708) (lf 105564995961004)) (node (lf 130306155323533) (lf 7527091331768779194412) (lf 130306155323533) (lf 130306155323533)) (node (lf 16577880243) (lf 792718755695558664) (lf 16577880243) (lf 16577880243))) (node (node (lf 12147925125) (lf 954852741804097566) (lf 7674728317161321299980) (lf 12147925125)) (node (lf 9076653869361651925158) (lf 1008918473160097808) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108007568553853078) (lf 900815591442022446) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1121531563521933496) (lf 1130533258372415502) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 352291) (lf 954862082686738484) (lf 127553281785876) (lf 352291)) (node (lf 16980123837) (lf 819740902544556060) (lf 16980123837) (lf 16980123837)) (node (lf 827459) (lf 9150449851752004452406) (lf 827459) (lf 827459)) (node (lf 3375389) (lf 1130537658029604902) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630814725) (lf 3514795) (lf 1130538761970434152) (lf 4630814725)) (node (lf 103915728511117) (lf 16644595832) (lf 8560181054193896308774) (lf 103915728511117)) (node (lf 57729259986953) (lf 9298023791147809767454) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788191944845590572) (lf 954875279644983372) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 918828892453707914) (lf 116553870237712) (lf 130851011411976) (lf 918828892453707914)) (node (lf 64325255864357) (lf 954857684640038928) (lf 130855843250256) (lf 64325255864357)) (node (lf 1513262256791027728) (lf 9298059827641410191404) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 139104933028053) (lf 1130534357481406472) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 118209782210711) (lf 878307491996762156) (lf 9076842996352382992396) (lf 118209782210711)) (node (lf 106115288719541) (lf 123153758814224) (lf 106115288719541) (lf 106115288719541)) (node (lf 2056415) (lf 9150548926545760272430) (lf 2056415) (lf 2056415)) (node (lf 1139548161054703836) (lf 792718756635082774) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1026919682161262724) (lf 1008906383028650038) (lf 7674674279463350894614) (lf 1026919682161262724)) (node (lf 8523341871) (lf 7896125283639350624284) (lf 8523341871) (lf 8523341871)) (node (lf 1990851) (lf 12214845494) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 1130534360165761072) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764803079) (lf 3285391) (lf 6051171642093026263048) (lf 4764803079)) (node (lf 91277957880799342247591950) (lf 116561319805012) (lf 8560118009296671146032) (lf 91277957880799342247591950)) (node (lf 936859236700815496) (lf 138549069316126) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497500845) (lf 138552827412566) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 95668115988614) (lf 864780749122306076) (lf 81373255860236) (lf 95668115988614)) (node (lf 134702859460757) (lf 900818886352863248) (lf 134702859460757) (lf 134702859460757)) (node (lf 46734814781461) (lf 9150539918246993887276) (lf 46734814781461) (lf 46734814781461)) (node (lf 69827109511223) (lf 882790748511567884) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1269907) (lf 1135014320024813612) (lf 8560036925811680657422) (lf 1269907)) (node (lf 417835) (lf 6715389547731715719196) (lf 417835) (lf 417835)) (node (lf 8389369933) (lf 9298023803242437673012) (lf 8389369933) (lf 8389369933)) (node (lf 8120967233) (lf 882795697320525860) (lf 8120967233) (lf 8120967233))) (node (node (lf 3825524773) (lf 954870336271843392) (lf 8707610890496253411364) (lf 3825524773)) (node (lf 12953526449) (lf 9150593952646429409308) (lf 12953526449) (lf 12953526449)) (node (lf 16443547845) (lf 8265060184905422045248) (lf 16443547845) (lf 16443547845)) (node (lf 3359031) (lf 1130538758749208632) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3473789) (lf 8707601867903835865096) (lf 13356032135)) (node (lf 8781505959233624260750) (lf 138546921832515) (lf 7305793459875714990136) (lf 8781505959233624260750)) (node (lf 59928820162573) (lf 7527055302971760164908) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906709713) (lf 9150593984532266614870) (lf 15906709713) (lf 15906709713))) (node (node (lf 10035389090457605734408) (lf 1134992876326379548) (lf 8560036924712169029644) (lf 10035389090457605734408)) (node (lf 93696104730989123407855654) (lf 100064014286864) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 7896026214343152943150) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2039929) (lf 738675560569667598) (lf 2039929) (lf 2039929))) (node (node (lf 10551960965571011592206) (lf 1116988376039227438) (lf 9076734911060837531662) (lf 10551960965571011592206)) (node (lf 2056347) (lf 8264925057125391384604) (lf 2056347) (lf 2056347)) (node (lf 6510338079) (lf 138550545711156) (lf 6510338079) (lf 6510338079)) (node (lf 3227913) (lf 1130504672680280102) (lf 3227913) (lf 3227913))) (node (node (lf 7046897713) (lf 1117002669690388552) (lf 9076626836764408348708) (lf 7046897713)) (node (lf 117111747322053) (lf 774706005782396958) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040911047) (lf 9298167925027583557696) (lf 16040911047) (lf 16040911047)) (node (lf 3195205) (lf 936857584546742342) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 1130531063107223622) (lf 286725)) (node (lf 1400875) (lf 13690830883) (lf 127554355527716) (lf 1400875)) (node (lf 125908377247941) (lf 7822203200455068467230) (lf 125908377247941) (lf 125908377247941)) (node (lf 1908841) (lf 112163608428616) (lf 1908841) (lf 1908841))) (node (node (lf 9740205138888510980100) (lf 3408255) (lf 7674593206973476683784) (lf 9740205138888510980100)) (node (lf 4362477615) (lf 810733698323546128) (lf 114361557975096) (lf 4362477615)) (node (lf 100344827939109294114947084) (lf 9297942734051098345516) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 130857723297968) (lf 1135030259856408672) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 7748434236364146507923) (lf 774708756708950046) (lf 96766418878476) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 1008911876090232848) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104422856248672278) (lf 7379562416274619760686) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147449) (lf 1130500273023090702) (lf 8121147449) (lf 8121147449))) (node (node (lf 1302685) (lf 95668451393582) (lf 135249460641806) (lf 1302685)) (node (lf 4362575901) (lf 7527082315773431414812) (lf 4362575901) (lf 4362575901)) (node (lf 15101321375) (lf 963869284760207412) (lf 15101321375) (lf 15101321375)) (node (lf 3244303) (lf 936839992360697894) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3424599) (lf 16846258284) (lf 1335443)) (node (lf 59926672416781) (lf 112158642372675) (lf 7231952430489609371686) (lf 59926672416781)) (node (lf 1035945575462789314) (lf 7896026205547059920926) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15906726059) (lf 1135017065716875336) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957921293) (lf 105564055535632) (lf 8560117987306438590472) (lf 24740957921293)) (node (lf 12282405043) (lf 10603446288) (lf 135253084520516) (lf 12282405043)) (node (lf 8707800064226900869260) (lf 7527136367765052981292) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 68727597867093) (lf 1130511267736879112) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 47832447049751) (lf 1134993975838007326) (lf 8560181039900245147660) (lf 47832447049751)) (node (lf 1515577) (lf 14362001424) (lf 1515577) (lf 1515577)) (node (lf 778315) (lf 9298077843139431333934) (lf 778315) (lf 778315)) (node (lf 1024123) (lf 1130494775867523092) (lf 1024123) (lf 1024123))) (node (node (lf 1466531) (lf 1135006073083625524) (lf 7305649325995941199894) (lf 1466531)) (node (lf 16980091037) (lf 8265006121918684200988) (lf 16980091037) (lf 16980091037)) (node (lf 1925349) (lf 900819989488533558) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1130511270421233712) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10000375941) (lf 3178857) (lf 5239505895649074839560) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 1032259) (lf 127554489745446) (lf 8707655931444491223180)) (node (lf 114912455614661) (lf 900806795349000222) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906726061) (lf 1008918475173527628) (lf 15906726061) (lf 15906726061))) (node (node (lf 25840603766799) (lf 138546787147792) (lf 6051171644292049518604) (lf 25840603766799)) (node (lf 93091568025198314593337364) (lf 864786790262095888) (lf 135255500439656) (lf 93091568025198314593337364)) (node (lf 15101206729) (lf 8265060173910305767468) (lf 15101206729) (lf 15101206729)) (node (lf 139104664461525) (lf 666609718919331852) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1515671) (lf 11544059948) (lf 82472901722126) (lf 1515671)) (node (lf 16711622839) (lf 6420178592157042720796) (lf 16711622839) (lf 16711622839)) (node (lf 2056395) (lf 9298276001523035996206) (lf 2056395) (lf 2056395)) (node (lf 8523800687) (lf 1130512368188047382) (lf 8523800687) (lf 8523800687))) (node (node (lf 6912598055) (lf 100066497904694) (lf 127553416003606) (lf 6912598055)) (node (lf 12819292335) (lf 117658213859356) (lf 12819292335) (lf 12819292335)) (node (lf 7047258181) (lf 9298167919530025418806) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 891813891691561016) (lf 3391789) (lf 3391789)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 78074452492296) (lf 4764917767)) (node (lf 97318524477583) (lf 1117015860944044099) (lf 8707746005082144538672) (lf 97318524477583)) (node (lf 1663051) (lf 954849990877544478) (lf 1663051) (lf 1663051)) (node (lf 69826438291503) (lf 138555109113976) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 26939175854089) (lf 918841536836894748) (lf 6493992581253686394892) (lf 26939175854089)) (node (lf 9002839869819446395028) (lf 1116991671687872528) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319301) (lf 9150593961442522431532) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775538359) (lf 10403020812) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 10478164998020038606868) (lf 819750800632234030) (lf 7674638246268285353998) (lf 10478164998020038606868)) (node (lf 1548443) (lf 7895981168451274506268) (lf 1548443) (lf 1548443)) (node (lf 16980386013) (lf 900818889976905780) (lf 16980386013) (lf 16980386013)) (node (lf 3260675) (lf 1044925283906158628) (lf 3260675) (lf 3260675))) (node (node (lf 7046832167) (lf 1116999922857476160) (lf 96768029491236) (lf 7046832167)) (node (lf 680003) (lf 1134992876461064220) (lf 680003) (lf 680003)) (node (lf 7449944167) (lf 117660629778496) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 13153894427) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 1130538759688732742) (lf 1106053)) (node (lf 11745468587) (lf 954875276826345507) (lf 135250937036836) (lf 11745468587)) (node (lf 8412634141899923931268) (lf 9297942726354516951070) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16712016103) (lf 117661166649416) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3211649) (lf 9002758780282980319240) (lf 1138699)) (node (lf 3288702993) (lf 918820090991050768) (lf 130854232637496) (lf 3288702993)) (node (lf 114912724082829) (lf 98967589650476) (lf 114912724082829) (lf 114912724082829)) (node (lf 129757943038128) (lf 698136016694919176) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 10182981059645083369476) (lf 864780749256523806) (lf 7305739392490930634764) (lf 10182981059645083369476)) (node (lf 100617327796375) (lf 918844280247222288) (lf 100617327796375) (lf 100617327796375)) (node (lf 135804653068487) (lf 8265006131814288850990) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528306077753) (lf 1130511268139532302) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1843359) (lf 864790095440904244) (lf 91269397528596) (lf 1843359)) (node (lf 8389107765) (lf 9297969746852769595420) (lf 8389107765) (lf 8389107765)) (node (lf 1585320401457348688) (lf 9298276004821570879540) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457297) (lf 1044926383417786406) (lf 3457297) (lf 3457297)))) (node (node (node (lf 872488965) (lf 3440987) (lf 16846340214) (lf 872488965)) (node (lf 90673421184014633310388236) (lf 14228676692) (lf 8707691956389057855526) (lf 90673421184014633310388236)) (node (lf 1035945575395639430) (lf 819742002056183838) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 9224444023324234301610) (lf 136353133035596) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 81000834017446539126980612) (lf 112161125400592) (lf 8707745983091911983112) (lf 81000834017446539126980612)) (node (lf 16308953267) (lf 86869874556944) (lf 127556637229126) (lf 16308953267)) (node (lf 1712209) (lf 8265006130714777223212) (lf 1712209) (lf 1712209)) (node (lf 112434528969722038816768052) (lf 10402988040) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14429642899) (lf 107212987940894) (lf 127552744914956) (lf 14429642899)) (node (lf 4362543159) (lf 1032208) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 136351119769646) (lf 1827037) (lf 1827037)) (node (lf 2056435) (lf 16845537300) (lf 2056435) (lf 2056435))) (node (node (lf 29140078338053) (lf 107214464335924) (lf 91269531746326) (lf 29140078338053)) (node (lf 4362592303) (lf 7527172387765978988572) (lf 4362592303) (lf 4362592303)) (node (lf 1925351) (lf 9150503894947532996662) (lf 1925351) (lf 1925351)) (node (lf 3473695) (lf 11812429872) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221666949) (lf 3195245) (lf 6493884492663606050824) (lf 13221666949)) (node (lf 1433647) (lf 1117009266760155220) (lf 8707908129171172032550) (lf 1433647)) (node (lf 114912455614601) (lf 9150503881753393463326) (lf 114912455614601) (lf 114912455614601)) (node (lf 15906676941) (lf 117661971955796) (lf 15906676941) (lf 15906676941))) (node (node (lf 9961448981879765196806) (lf 13087260688) (lf 7674485122781442850828) (lf 9961448981879765196806)) (node (lf 134702322573477) (lf 954858784151683088) (lf 135255903092846) (lf 134702322573477)) (node (lf 14430150867) (lf 117659287601196) (lf 14430150867) (lf 14430150867)) (node (lf 9298276040563618513076) (lf 1130493675819008012) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12416360585) (lf 954857684640227372) (lf 6493992582353198022670) (lf 12416360585)) (node (lf 16711688377) (lf 7822131141761518780444) (lf 16711688377) (lf 16711688377)) (node (lf 6510321749) (lf 9297978767246163886132) (lf 6510321749) (lf 6510321749)) (node (lf 8523849793) (lf 1044920335768289302) (lf 8523849793) (lf 8523849793))) (node (node (lf 127005875364007) (lf 918839882200670272) (lf 135249997512726) (lf 127005875364007)) (node (lf 1581121) (lf 10470015004) (lf 1581121) (lf 1581121)) (node (lf 15906709733) (lf 1135007170112225334) (lf 15906709733) (lf 15906709733)) (node (lf 3359023) (lf 12349300792) (lf 3359023) (lf 3359023)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 81372987424776) (lf 11208302727)) (node (lf 131403384938639) (lf 123153758814275) (lf 114361021104176) (lf 131403384938639)) (node (lf 1053954476615417994) (lf 9298167906335885885470) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407344877742) (lf 963886876946251860) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 44531361882121) (lf 1008892084880695324) (lf 8560027917512914272268) (lf 44531361882121)) (node (lf 31339772796967) (lf 900819985864507408) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206549) (lf 1116987274044571692) (lf 134705007206549) (lf 134705007206549)) (node (lf 135805995245751) (lf 1062934733606715404) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 12684861581) (lf 918829992434565166) (lf 7674674275065304383502) (lf 12684861581)) (node (lf 1564827) (lf 774704906270769180) (lf 1564827) (lf 1564827)) (node (lf 14832803997) (lf 8265060178308352278580) (lf 14832803997) (lf 14832803997)) (node (lf 3350935) (lf 1071946881670430756) (lf 3350935) (lf 3350935))) (node (node (lf 3825606693) (lf 105561572532288) (lf 9002803831672416895012) (lf 3825606693)) (node (lf 1728707) (lf 7379472335485979164702) (lf 1728707) (lf 1728707)) (node (lf 7986798663) (lf 12885934144) (lf 7986798663) (lf 7986798663)) (node (lf 3350935) (lf 1044942876092203076) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3244369) (lf 1044949473161969744) (lf 1597573)) (node (lf 15772016811) (lf 1008918473160097859) (lf 6789194543922755797030) (lf 15772016811)) (node (lf 12027664485213765386246) (lf 98966650126366) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 15638241481) (lf 13422805064) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 94568939094032) (lf 96766150443016) (lf 13624254603)) (node (lf 11879702701) (lf 1116978477548142608) (lf 9003056044246666379320) (lf 11879702701)) (node (lf 130306155323589) (lf 9297969755648862617644) (lf 130306155323589) (lf 130306155323589)) (node (lf 16443662547) (lf 1130493675550572552) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537312389) (lf 10940039198) (lf 8707691942095406694412) (lf 10537312389)) (node (lf 135802505322663) (lf 109959619084304) (lf 135802505322663) (lf 135802505322663)) (node (lf 999917328870719638) (lf 7527172397661583638574) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905775456441) (lf 16845488142) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 123158188507292) (lf 12080930868) (lf 107762072190996) (lf 123158188507292)) (node (lf 12953559221) (lf 8264961085922410414108) (lf 12953559221) (lf 12953559221)) (node (lf 843877) (lf 105565330604086) (lf 843877) (lf 843877)) (node (lf 3211543) (lf 1071947981182058534) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 1099005862830047336) (lf 4630618117)) (node (lf 130303739125901) (lf 15033172035) (lf 8560172046994641551398) (lf 130303739125901)) (node (lf 40136939708425) (lf 7822284265248361283614) (lf 40136939708425) (lf 40136939708425)) (node (lf 59930162339885) (lf 8265096220299510841420) (lf 59930162339885) (lf 59930162339885))) (node (node (lf 774704907278172292) (lf 548880) (lf 8707800026287440527368) (lf 774704907278172292)) (node (lf 31339638579221) (lf 900814488306286608) (lf 135253218738246) (lf 31339638579221)) (node (lf 53331750363153) (lf 7527172396562072010796) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 1130531058946473992) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642887) (lf 819749701120606252) (lf 135249326424076) (lf 14429642887)) (node (lf 66524816023605) (lf 116556688949264) (lf 66524816023605) (lf 66524816023605)) (node (lf 1810587) (lf 9150539919346505515054) (lf 1810587) (lf 1810587)) (node (lf 8389500989) (lf 738675561106538518) (lf 8389500989) (lf 8389500989))) (node (node (lf 810742502000967812) (lf 12215148598) (lf 96767089967126) (lf 810742502000967812)) (node (lf 4228309023) (lf 900805695837372444) (lf 4228309023) (lf 4228309023)) (node (lf 1990891) (lf 123157516910646) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 1062946279485440048) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1006706695) (lf 3342701) (lf 8559919828922833928200) (lf 1006706695)) (node (lf 61026049777679) (lf 1135023667417153620) (lf 7305739412282139934768) (lf 61026049777679)) (node (lf 128106595131529) (lf 117658348077086) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906480301) (lf 14228111444) (lf 15906480301) (lf 15906480301))) (node (node (lf 86871016292486) (lf 783715955829489692) (lf 6493920523659648335884) (lf 86871016292486)) (node (lf 134702591025317) (lf 95665967710224) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 11543756844) (lf 14430134419) (lf 14430134419)) (node (lf 9298276040562678857908) (lf 1130500272888872972) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 253979) (lf 1116999921515298860) (lf 6789149494732342476814) (lf 253979)) (node (lf 1007677) (lf 9297870667660967264284) (lf 1007677) (lf 1007677)) (node (lf 6241820749) (lf 7822284277342989189172) (lf 6241820749) (lf 6241820749)) (node (lf 8389599329) (lf 1130500274499485732) (lf 8389599329) (lf 8389599329))) (node (node (lf 1035927981061849222) (lf 13087801408) (lf 7305658340891777351716) (lf 1035927981061849222)) (node (lf 12953575601) (lf 9150548916650155622428) (lf 12953575601) (lf 12953575601)) (node (lf 16443613413) (lf 8265042170506912530496) (lf 16443613413) (lf 16443613413)) (node (lf 3391797) (lf 1130533261190987832) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13355835527) (lf 3391869) (lf 6789140484234552836104) (lf 13355835527)) (node (lf 8781442908838841073806) (lf 136350381621368) (lf 134152230699056) (lf 8781442908838841073806)) (node (lf 59928551710733) (lf 1134993975972691998) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040927441) (lf 9298276022413756923988) (lf 16040927441) (lf 16040927441))) (node (node (lf 10035389073414974177288) (lf 1116978477548462108) (lf 6789149493632830849036) (lf 10035389073414974177288)) (node (lf 30239992635415) (lf 1008906378532012048) (lf 30239992635415) (lf 30239992635415)) (node (lf 1098999269653364884) (lf 8264952088618760306734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1117028513516011702) (lf 1130537656284774412) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 1302559) (lf 954858789453594670) (lf 7674737325460087685134) (lf 1302559)) (node (lf 2056371) (lf 95667980976156) (lf 2056371) (lf 2056371)) (node (lf 1826911) (lf 117659824472116) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 792724802137096230) (lf 3547567) (lf 3547567))) (node (node (lf 7046897701) (lf 13423108168) (lf 8560118002699601379364) (lf 7046897701)) (node (lf 97926090784102505085681668) (lf 8264916051025648255006) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15638257863) (lf 9150548936441364922432) (lf 15638257863) (lf 15638257863)) (node (lf 3522881) (lf 1130534361507938372) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597575) (lf 3473749) (lf 15570526312) (lf 1597575)) (node (lf 26941055131685) (lf 1117004870861127756) (lf 8560081975002093977638) (lf 26941055131685)) (node (lf 127008023060679) (lf 9297969747952281223198) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449976939) (lf 9298167929425630068808) (lf 7449976939) (lf 7449976939))) (node (node (lf 1155085) (lf 107214061027344) (lf 7231952413996934955016) (lf 1155085)) (node (lf 1466419) (lf 783713199668314128) (lf 127556503011396) (lf 1466419)) (node (lf 130306960629957) (lf 8264961094718503436332) (lf 130306960629957) (lf 130306960629957)) (node (lf 9224480056519836713138) (lf 1130500272620437512) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14295408773) (lf 1008895937332641822) (lf 107761535320076) (lf 14295408773)) (node (lf 9076653869361651925142) (lf 1117004865827602448) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9076798001593970114710) (lf 7822338317239982850094) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905708437688) (lf 1071941932995690510) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 417827) (lf 1008905283517022260) (lf 129752305074196) (lf 417827)) (node (lf 12685058221) (lf 7379562406379015110684) (lf 12685058221) (lf 12685058221)) (node (lf 843811) (lf 9298023804341949300790) (lf 843811) (lf 843811)) (node (lf 3391773) (lf 1130538757541249062) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9463472261) (lf 3539297) (lf 1130534364192292972) (lf 9463472261)) (node (lf 103915460010125) (lf 16912769148) (lf 114360350015526) (lf 103915460010125)) (node (lf 57729796874309) (lf 864777998329970718) (lf 57729796874309) (lf 57729796874309)) (node (lf 13429720636300764741676) (lf 9150548943038434689100) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 7527046286980775231620) (lf 123156241842192) (lf 134149546344456) (lf 7527046286980775231620)) (node (lf 64325255864341) (lf 1008900880973791248) (lf 134154378182736) (lf 64325255864341)) (node (lf 12396644407632368042000) (lf 900814491930394668) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 139104933028021) (lf 1130537656016338952) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7896026205551422750854) (lf 900827139401121836) (lf 6493920524759159963662) (lf 7896026205551422750854)) (node (lf 12416639157) (lf 1135043453861691408) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 963865986225324078) (lf 1826971) (lf 1826971)) (node (lf 1139548161054703804) (lf 1130500273559961622) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 8412526040113556504708) (lf 1008913531129298998) (lf 101165136543766) (lf 8412526040113556504708)) (node (lf 8523341855) (lf 8265060165114212745244) (lf 8523341855) (lf 8523341855)) (node (lf 1990819) (lf 8265096208204882935862) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 1130537658700693552) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1543626759) (lf 3309935) (lf 6124958618387998687240) (lf 1543626759)) (node (lf 91277957943850287122169870) (lf 1117010366271782998) (lf 8707691961886615994416) (lf 91277957943850287122169870)) (node (lf 8560226109437932765320) (lf 10604232734) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 139104127393965) (lf 14362329174) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 783713206178758790) (lf 864776894858919964) (lf 8559955859918876213260) (lf 783713206178758790)) (node (lf 134702322458773) (lf 918833285130780688) (lf 134702322458773) (lf 134702322458773)) (node (lf 64327135043605) (lf 9298113870836938735660) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528440148023) (lf 1130511268005314572) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1269899) (lf 94568939765804) (lf 8707610878401625505806) (lf 1269899)) (node (lf 94905178124558540946620442) (lf 7084324429206577840156) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6241755165) (lf 7527172400960118521908) (lf 6241755165) (lf 6241755165)) (node (lf 1729450434685042752) (lf 891802896575283236) (lf 1729450434685042752) (lf 1729450434685042752))) (node (node (lf 2617548809) (lf 963875879145463872) (lf 9002758795676143108132) (lf 2617548809)) (node (lf 869299194305118384) (lf 9298167905236374257692) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16443547813) (lf 9150503900445091135552) (lf 16443547813) (lf 16443547813)) (node (lf 3408183) (lf 891820488761327684) (lf 3408183) (lf 3408183)))) (node (node (node (lf 7305658333200028598407) (lf 3506557) (lf 9002749773083725561864) (lf 7305658333200028598407)) (node (lf 1450033) (lf 138551552360572) (lf 107764488110136) (lf 1450033)) (node (lf 59928551661581) (lf 95669054717996) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906709681) (lf 1008923972731666518) (lf 15906709681) (lf 15906709681))) (node (node (lf 1543675923) (lf 1135014318951071772) (lf 9076545758776975998988) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 900825483422728208) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8264961095818015064110) (lf 1761367) (lf 1761367)) (node (lf 8121147509) (lf 1130493675953225742) (lf 8121147509) (lf 8121147509))) (node (node (lf 10551960982613777399830) (lf 1116988373153112110) (lf 127552879132686) (lf 10551960982613777399830)) (node (lf 9224227824150015983770) (lf 9150368772665060474908) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 8523604055) (lf 12080627764) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 882796796832153638) (lf 3326217) (lf 3326217))) (node (node (lf 7046832137) (lf 1135017070347386952) (lf 107763145932836) (lf 7046832137)) (node (lf 125907840344261) (lf 7084333437505344225310) (lf 125907840344261) (lf 125907840344261)) (node (lf 16040911015) (lf 1008911878103760960) (lf 16040911015) (lf 16040911015)) (node (lf 3227973) (lf 13288824902) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 1130533262130511942) (lf 90119)) (node (lf 3154485291) (lf 13691543628) (lf 129753378816036) (lf 3154485291)) (node (lf 117111747289221) (lf 7895990176750040891422) (lf 117111747289221) (lf 117111747289221)) (node (lf 7047258185) (lf 7822338331533634011208) (lf 7047258185) (lf 7047258185))) (node (node (lf 13490004103) (lf 3473791) (lf 91268592222216) (lf 13490004103)) (node (lf 3288719377) (lf 819740897712504848) (lf 8560226100085774745656) (lf 3288719377)) (node (lf 100344827939107644646129676) (lf 783720901618548780) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071986469257216176) (lf 1135043453995942008) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 1220629) (lf 783715955963707422) (lf 8560081960708442816524) (lf 1220629)) (node (lf 135802505339063) (lf 1116998268757737488) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164807) (lf 7527136368864564609070) (lf 135804116164807) (lf 135804116164807)) (node (lf 66528440295481) (lf 828747553117241358) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 12953313437) (lf 95665967882286) (lf 8707908115977032499214) (lf 12953313437)) (node (lf 8389140541) (lf 7822230220953321111580) (lf 8389140541) (lf 8389140541)) (node (lf 14967038111) (lf 9150593965840568942644) (lf 14967038111) (lf 14967038111)) (node (lf 3326223) (lf 1130517866820010022) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597587) (lf 3539287) (lf 16846274670) (lf 1597587)) (node (lf 59926403915789) (lf 112163273293900) (lf 7674674288259443916838) (lf 59926403915789)) (node (lf 963880284776317062) (lf 8264961087021922041886) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16040943819) (lf 116561923440716) (lf 16040943819) (lf 16040943819))) (node (node (lf 42333143965709) (lf 105557613084688) (lf 8707691939896383438856) (lf 42333143965709)) (node (lf 12148170899) (lf 1008893184392282128) (lf 8707908145663846449220) (lf 12148170899)) (node (lf 8707854109071898132620) (lf 105564659515436) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 68727597867061) (lf 891797947497889800) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10256632915856606773254) (lf 1135014319085289502) (lf 114358605185036) (lf 10256632915856606773254)) (node (lf 35737953558581) (lf 15033171984) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007711) (lf 918829989951537198) (lf 1007711) (lf 1007711)) (node (lf 1040507) (lf 1130512368053829652) (lf 1040507) (lf 1040507))) (node (node (lf 1351717) (lf 1135014320561684532) (lf 90170020102166) (lf 1351717)) (node (lf 9298023808193998979228) (lf 9150449837458353291292) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1990885) (lf 112162400469046) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 891809493645049904) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11074117765) (lf 3211625) (lf 5460866824533992112136) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1597566) (lf 129753513033766) (lf 8707709976289488486540)) (node (lf 128106595147973) (lf 112160789856286) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639757) (lf 9298276018015710412876) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 25840603750411) (lf 138551552344080) (lf 6124958620587021942796) (lf 25840603750411)) (node (lf 93091568025196665124454420) (lf 900815587817930768) (lf 130857722298476) (lf 93091568025196665124454420)) (node (lf 123159329734856) (lf 9150503889449974857772) (lf 123159329734856) (lf 123159329734856)) (node (lf 139104664461493) (lf 1130484879725854732) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12416376969) (lf 11543273516) (lf 8559964868217642598414) (lf 12416376969)) (node (lf 12953526453) (lf 6715326497336932417564) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 1116988373556199470) (lf 1663131) (lf 1663131)) (node (lf 115457101795695841518534718) (lf 936833944711200790) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 6912663591) (lf 900825483422752832) (lf 129752439291926) (lf 6912663591)) (node (lf 12819292319) (lf 123155772080156) (lf 12819292319) (lf 12819292319)) (node (lf 7315693637) (lf 1008906380545622070) (lf 7315693637) (lf 7315693637)) (node (lf 3440941) (lf 1130512370469748792) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 8559928836122088685576) (lf 4765048839)) (node (lf 131403519221927) (lf 1135030262339436640) (lf 8781532981377116962864) (lf 131403519221927)) (node (lf 15772262603) (lf 9150548917749667250206) (lf 15772262603) (lf 15772262603)) (node (lf 1648378493627318318) (lf 16644030584) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 44531361898505) (lf 10940022812) (lf 6789140486433576091660) (lf 44531361898505)) (node (lf 9002857884217955877012) (lf 1135006070465789968) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 117112149942421) (lf 9298167914032467279916) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775440087) (lf 16845471756) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 10478164998020038606860) (lf 864786796906020910) (lf 96766553096206) (lf 10478164998020038606860)) (node (lf 2056381) (lf 8264916049926136627228) (lf 2056381) (lf 2056381)) (node (lf 15101304989) (lf 112162266251316) (lf 15101304989) (lf 15101304989)) (node (lf 3293443) (lf 1130531060825522212) (lf 3293443) (lf 3293443))) (node (node (lf 3825524745) (lf 1135012667535679552) (lf 8560081973902582349860) (lf 3825524745)) (node (lf 1614019) (lf 6420241643651337650206) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 123158187999296) (lf 7047274567) (lf 7047274567)) (node (lf 3473723) (lf 13154607172) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 13959913552) (lf 1138821)) (node (lf 11611234443) (lf 954875282128011340) (lf 8707908128071660404772) (lf 11611234443)) (node (lf 8412670170696942895236) (lf 783713205037154334) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257865) (lf 123158724870216) (lf 15638257865) (lf 15638257865))) (node (node (lf 1006739467) (lf 89620666875920) (lf 6789194527430081380360) (lf 1006739467)) (node (lf 35737416605713) (lf 10469212176) (lf 134152767569976) (lf 35737416605713)) (node (lf 130305886871749) (lf 7822230229749414133804) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986913395) (lf 1130481580922486792) (lf 7986913395) (lf 7986913395))) (node (node (lf 10537312403) (lf 864777994370547742) (lf 7674674273965792755724) (lf 10537312403)) (node (lf 135801968418983) (lf 13422362640) (lf 135801968418983) (lf 135801968418983)) (node (lf 122609976533143) (lf 9150449847353957941294) (lf 122609976533143) (lf 122609976533143)) (node (lf 8121032761) (lf 1130512367651176462) (lf 8121032761) (lf 8121032761))) (node (node (lf 1581213) (lf 864790088998453300) (lf 96766955749396) (lf 1581213)) (node (lf 4094009373) (lf 810733703289798684) (lf 4094009373) (lf 4094009373)) (node (lf 15101321425) (lf 1116991672091082804) (lf 15101321425) (lf 15101321425)) (node (lf 3195157) (lf 1130531060959739942) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483101701) (lf 3473755) (lf 1130533264412213352) (lf 2483101701)) (node (lf 90673421238059478307651596) (lf 14362632278) (lf 9002839861568947552294) (lf 90673421238059478307651596)) (node (lf 1646665) (lf 7379562407478526738462) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 138552156323916) (lf 1941613) (lf 1941613))) (node (node (lf 112710479093899) (lf 112155286855696) (lf 108860778528776) (lf 112710479093899)) (node (lf 8929043885775664726162) (lf 783720896249823248) (lf 129755660517446) (lf 8929043885775664726162)) (node (lf 53331750395977) (lf 9150449846254446313516) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104933028083) (lf 9127813128) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12282224791) (lf 783720904101576748) (lf 129751768203276) (lf 12282224791)) (node (lf 66524816023607) (lf 1008922871206674448) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810643) (lf 138550143057966) (lf 1810643) (lf 1810643)) (node (lf 2056427) (lf 1044920335634071572) (lf 2056427) (lf 2056427))) (node (node (lf 88255274414894044026257412) (lf 864791194952532022) (lf 8781397859094644441110) (lf 88255274414894044026257412)) (node (lf 4362592287) (lf 109961632350236) (lf 4362592287) (lf 4362592287)) (node (lf 1990887) (lf 9298077847537477845046) (lf 1990887) (lf 1990887)) (node (lf 3490079) (lf 16845766704) (lf 3490079) (lf 3490079)))) (node (node (node (lf 13221798021) (lf 3244397) (lf 6789032397843495747592) (lf 13221798021)) (node (lf 26941189316623) (lf 1117009263874179139) (lf 9003056034351061729318) (lf 26941189316623)) (node (lf 128106595147913) (lf 9298077834343338311710) (lf 128106595147913) (lf 128106595147913)) (node (lf 15906676909) (lf 123159530176596) (lf 15906676909) (lf 15906676909))) (node (node (lf 96217938911371) (lf 734173611149213724) (lf 78074720927756) (lf 96217938911371)) (node (lf 134702322573461) (lf 1008901980485435408) (lf 135256305746036) (lf 134702322573461)) (node (lf 16309199059) (lf 123156845821996) (lf 16309199059) (lf 16309199059)) (node (lf 9298276040563618382004) (lf 747682759690207244) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 1515657) (lf 1008900885470511148) (lf 90169483231246) (lf 1515657)) (node (lf 1116998273120780468) (lf 7895918118056491204636) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6510321741) (lf 7379562419573154644020) (lf 6510321741) (lf 6510321741)) (node (lf 8523817057) (lf 747687708499165220) (lf 8523817057) (lf 8523817057))) (node (node (lf 819750800901554310) (lf 918841539252813888) (lf 8707908120375079010326) (lf 819750800901554310)) (node (lf 4362543153) (lf 8265096193911231774748) (lf 4362543153) (lf 4362543153)) (node (lf 16443580645) (lf 7527172407557188288576) (lf 16443580645) (lf 16443580645)) (node (lf 3408175) (lf 16845832248) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13355786375) (lf 3187075) (lf 82472499068936) (lf 13355786375)) (node (lf 131404458745999) (lf 1135043456478969976) (lf 127555160834096) (lf 131404458745999)) (node (lf 1679437) (lf 1008893186406088734) (lf 1679437) (lf 1679437)) (node (lf 16040960233) (lf 9150593983432754987092) (lf 16040960233) (lf 16040960233))) (node (node (lf 44533509398541) (lf 1008895937198424092) (lf 8707601870102859120652) (lf 44533509398541)) (node (lf 31339772698647) (lf 918834384642424848) (lf 31339772698647) (lf 31339772698647)) (node (lf 134704470204565) (lf 1135001672554086444) (lf 134704470204565) (lf 134704470204565)) (node (lf 135805189939383) (lf 1130533258238197772) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14832345229) (lf 918841538044854318) (lf 101164599672846) (lf 14832345229)) (node (lf 2056383) (lf 6715398554930970476572) (lf 2056383) (lf 2056383)) (node (lf 16980353229) (lf 9150503893848021368884) (lf 16980353229) (lf 16980353229)) (node (lf 3449251) (lf 1130534359360454692) (lf 3449251) (lf 3449251))) (node (node (lf 3288637449) (lf 107215269642304) (lf 9076590807967389319204) (lf 3288637449)) (node (lf 1613893) (lf 7527046288075924013086) (lf 1613893) (lf 1613893)) (node (lf 6912794663) (lf 8265096213702441074752) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 1130531062973005892) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 1071971070926241872) (lf 1138823)) (node (lf 15771984011) (lf 1008918479804039244) (lf 7231916401692590342182) (lf 15771984011)) (node (lf 12027736542807803314182) (lf 7822230222052832739358) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16712016073) (lf 8265096218100487585864) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476787339) (lf 94562496643088) (lf 8560081958509419560968) (lf 11476787339)) (node (lf 12953460911) (lf 1134992876326060048) (lf 108864805060676) (lf 12953460911)) (node (lf 114912724033677) (lf 810742499382820908) (lf 114912724033677) (lf 114912724033677)) (node (lf 16443662515) (lf 747682759421771784) (lf 16443662515) (lf 16443662515))) (node (node (lf 12147990677) (lf 10603749406) (lf 8781478918390379118604) (lf 12147990677)) (node (lf 135801968320663) (lf 13690830864) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108007568553951382) (lf 109962840309806) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 1044920335231418382) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 303139) (lf 13087703092) (lf 108861583835156) (lf 303139)) (node (lf 12953559213) (lf 9150404801462079504412) (lf 12953559213) (lf 12953559213)) (node (lf 876645) (lf 7822284278442500816950) (lf 876645) (lf 876645)) (node (lf 3277079) (lf 1130534359494672422) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 1130537662458789992) (lf 2483200005)) (node (lf 97318390243469) (lf 15033983072) (lf 8707745999584586399782) (lf 97318390243469)) (node (lf 57729796874311) (lf 8265006123018195828766) (lf 57729796874311) (lf 57729796874311)) (node (lf 68726792233005) (lf 9150539935839179931724) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 918820095354028164) (lf 1597456) (lf 127552476479496) (lf 918820095354028164)) (node (lf 64324987412517) (lf 918828887084204048) (lf 127557308317776) (lf 64324987412517)) (node (lf 1513262256791060552) (lf 7896107278036934131756) (lf 1513262256791060552) (lf 1513262256791060552)) (node (lf 139104664576181) (lf 1130533257969762312) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 14429905047) (lf 864785697394393132) (lf 8707908114877520871436) (lf 14429905047)) (node (lf 8120639541) (lf 1117015860944044048) (lf 8120639541) (lf 8120639541)) (node (lf 1827027) (lf 9298113871936450363438) (lf 1827027) (lf 1827027)) (node (lf 114852565098911132447113276) (lf 747682760361295894) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1026919682631049378) (lf 12214362166) (lf 8781442895090918227990) (lf 1026919682631049378)) (node (lf 8523341879) (lf 112160655638556) (lf 8523341879) (lf 8523341879)) (node (lf 1925315) (lf 136351656640566) (lf 1925315) (lf 1925315)) (node (lf 3211559) (lf 1130533260654116912) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1543577607) (lf 3162479) (lf 8707493781512778776584) (lf 1543577607)) (node (lf 91276186993368266130636814) (lf 116559172321364) (lf 7674674293757002055728) (lf 91276186993368266130636814)) (node (lf 128107132035209) (lf 123155906297886) (lf 128107132035209) (lf 128107132035209)) (node (lf 139104127590605) (lf 123159664394326) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 95667109314694) (lf 810737553593761820) (lf 6789068428839538032652) (lf 95667109314694)) (node (lf 103915996881045) (lf 819754091852234768) (lf 103915996881045) (lf 103915996881045)) (node (lf 8929188018558074372242) (lf 7896161321232462676012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 828747552983023628) (lf 2023543) (lf 2023543))) (node (node (lf 1286299) (lf 1135001675037114412) (lf 7674593210272011567118) (lf 1286299)) (node (lf 516147) (lf 711654511487467548) (lf 516147) (lf 516147)) (node (lf 8389369941) (lf 8265006135112823734324) (lf 8389369941) (lf 8389369941)) (node (lf 8389599297) (lf 828752501791981604) (lf 8389599297) (lf 8389599297))) (node (node (lf 8486322024707295297670) (lf 954868685058244672) (lf 91270471270436) (lf 8486322024707295297670)) (node (lf 12953559225) (lf 9298122869240100470812) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 112163071557696) (lf 15906676933) (lf 15906676933)) (node (lf 3424565) (lf 1071957876786708536) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11208417415) (lf 3416479) (lf 90169080578056) (lf 11208417415)) (node (lf 8781505959783715651726) (lf 136352529105016) (lf 135251742343216) (lf 8781505959783715651726)) (node (lf 59928820162629) (lf 6715398563727063498796) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040927409) (lf 1117009264277127252) (lf 16040927409) (lf 16040927409))) (node (node (lf 10035389090457605750796) (lf 1116999920441557020) (lf 7674593209172499939340) (lf 10035389090457605750796)) (node (lf 65424633159703) (lf 1116992771199516688) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 7084369475098456277038) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1117028512710705334) (lf 1107970729880502284) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 52228882882575) (lf 954870335063883822) (lf 108861181181966) (lf 52228882882575)) (node (lf 1400987) (lf 7822203199355556839452) (lf 1400987) (lf 1400987)) (node (lf 6510338135) (lf 123157382692916) (lf 6510338135) (lf 6510338135)) (node (lf 3178761) (lf 1130500274633703462) (lf 3178761) (lf 3178761))) (node (node (lf 7046733833) (lf 13422362691) (lf 8707691955289546227748) (lf 7046733833)) (node (lf 97926681079912863791333380) (lf 9150359766565317345310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638257831) (lf 963875881829974080) (lf 15638257831) (lf 15638257831)) (node (lf 3547567) (lf 1130537660042870852) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 15570264168) (lf 1204363)) (node (lf 24741897609229) (lf 1135019264605519939) (lf 8707655927592038826022) (lf 24741897609229)) (node (lf 118210990497927) (lf 810734802801426462) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449960491) (lf 1008916276150272072) (lf 7449960491) (lf 7449960491))) (node (node (lf 24740152582155) (lf 98966985670672) (lf 7305739390291907379208) (lf 24740152582155)) (node (lf 3691421747) (lf 864777994168942608) (lf 129755526299716) (lf 3691421747)) (node (lf 130305886822541) (lf 9297978762848117375020) (lf 130305886822541) (lf 130305886822541)) (node (lf 2007157) (lf 828747552714588168) (lf 2007157) (lf 2007157))) (node (node (lf 14295670933) (lf 1008893184392585246) (lf 8560172032700990390284) (lf 14295670933)) (node (lf 9076626847213796245654) (lf 1135019264605519888) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 778333) (lf 7896125293534955274286) (lf 778333) (lf 778333)) (node (lf 1121531563521933496) (lf 1130534357884059662) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351843) (lf 1116991674574110772) (lf 130851816718356) (lf 1351843)) (node (lf 12685058205) (lf 7527136358968959959068) (lf 12685058205) (lf 12685058205)) (node (lf 876579) (lf 864791192469504054) (lf 876579) (lf 876579)) (node (lf 3440925) (lf 828759098861748272) (lf 3440925) (lf 3440925)))) (node (node (node (lf 10000343173) (lf 3162467) (lf 1130537662727225452) (lf 10000343173)) (node (lf 130303739076749) (lf 16912449603) (lf 8560226090190170095654) (lf 130303739076749)) (node (lf 44535120437257) (lf 7527172388865490616350) (lf 44535120437257) (lf 44535120437257)) (node (lf 13429788191944845393964) (lf 963882478899740748) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 918828892453707908) (lf 136350381572112) (lf 135249057988616) (lf 918828892453707908)) (node (lf 64324987297813) (lf 1116987273641295888) (lf 135253889826896) (lf 64324987297813)) (node (lf 123709085556937) (lf 112161729380396) (lf 123709085556937) (lf 123709085556937)) (node (lf 136905641205973) (lf 698136016963354636) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1237141) (lf 918828892922937388) (lf 6124994650483552600078) (lf 1237141)) (node (lf 136901614297269) (lf 136347898544144) (lf 136901614297269) (lf 136901614297269)) (node (lf 1728715) (lf 9150593962542034059310) (lf 1728715) (lf 1728715)) (node (lf 1139548161054572732) (lf 1130504671606538262) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1368103) (lf 1116992774085738550) (lf 107762206408726) (lf 1368103)) (node (lf 12953575607) (lf 9150503880653881835548) (lf 12953575607) (lf 12953575607)) (node (lf 8929278100447367282850) (lf 8265105215404137693238) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457321) (lf 1130538758212337712) (lf 3457321) (lf 3457321)))) (node (node (node (lf 2617368583) (lf 3342703) (lf 6493893499862860808200) (lf 2617368583)) (node (lf 91277957943850287122137102) (lf 1135024764781297750) (lf 9076626843361478115376) (lf 91277957943850287122137102)) (node (lf 1044945627757707400) (lf 8265096195010743402526) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 9298226494919463764140) (lf 136354475212896) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9346855575561) (lf 878307490923020316) (lf 7674521151578461880332) (lf 9346855575561)) (node (lf 6936804533563976614036) (lf 12080021520) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 12544308438262509879364) (lf 954857687458938924) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826975031351) (lf 891797947766325260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1286173) (lf 94566456254508) (lf 9076545759876487626766) (lf 1286173)) (node (lf 1564861) (lf 7379472334386467536924) (lf 1564861) (lf 1564861)) (node (lf 8389369885) (lf 7822320306140008218676) (lf 8389369885) (lf 8389369885)) (node (lf 3187075) (lf 1130512369127571492) (lf 3187075) (lf 3187075))) (node (node (lf 7046750245) (lf 1008911880586788928) (lf 6789194542823244169252) (lf 7046750245)) (node (lf 565315) (lf 1008892086894460956) (lf 565315) (lf 565315)) (node (lf 15369543845) (lf 9298077853035035983936) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 1130512371275055172) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1122313) (lf 3539325) (lf 6494001586253917896712) (lf 1122313)) (node (lf 3288719405) (lf 711654505045000208) (lf 8560172056890246201400) (lf 3288719405)) (node (lf 100344827939109294114947140) (lf 7895990184446622285868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906513073) (lf 1117010363788755030) (lf 15906513073) (lf 15906513073))) (node (node (lf 3422740499) (lf 89620667678748) (lf 6789194529629104635916) (lf 3422740499)) (node (lf 93696104730988573316399126) (lf 918839882200645648) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 65426780905495) (lf 9150404811357684154414) (lf 65426780905495) (lf 65426780905495)) (node (lf 66528440393833) (lf 747682759824424974) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10551960982613777399822) (lf 1135002774548742190) (lf 129751902421006) (lf 10551960982613777399822)) (node (lf 1548349) (lf 9297942725255005323292) (lf 1548349) (lf 1548349)) (node (lf 6376054815) (lf 8265096207105371308084) (lf 6376054815) (lf 6376054815)) (node (lf 3195149) (lf 1130511269750145062) (lf 3195149) (lf 3195149))) (node (node (lf 7046897673) (lf 109962102554696) (lf 108862657576996) (lf 7046897673)) (node (lf 112713432342661) (lf 7379481342685233922078) (lf 112713432342661) (lf 112713432342661)) (node (lf 16577781959) (lf 9298276011418640646208) (lf 16577781959) (lf 16577781959)) (node (lf 3293509) (lf 13288562758) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286739) (lf 3293511) (lf 1130534361642156102) (lf 286739)) (node (lf 7181033515) (lf 13690830915) (lf 130852890460196) (lf 7181033515)) (node (lf 8412670172896167502018) (lf 8264925058224903012382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 8121032777) (lf 9298077857433082495048) (lf 8121032777) (lf 8121032777))) (node (node (lf 13490004101) (lf 3506559) (lf 8560036922513145774088) (lf 13490004101)) (node (lf 35737416622097) (lf 864776894657298448) (lf 127555697705016) (lf 35737416622097)) (node (lf 100344827939109294114897932) (lf 7084360466799689891884) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 130857723101360) (lf 698134917183275016) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 46731190509587) (lf 810737553727979550) (lf 9002803818478277361676) (lf 46731190509587)) (node (lf 101717107859607) (lf 1135012667535654928) (lf 101717107859607) (lf 101717107859607)) (node (lf 118211661586583) (lf 105564793733166) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131113) (lf 1130504671069667342) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100797085) (lf 107214061682734) (lf 90169885884436) (lf 15100797085)) (node (lf 4094074925) (lf 8264952078723155656732) (lf 4094074925) (lf 4094074925)) (node (lf 123160269340830) (lf 9298167918430513791028) (lf 123160269340830) (lf 123160269340830)) (node (lf 3375377) (lf 11141341222) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3359067) (lf 16375832692) (lf 7158066364012550996100)) (node (lf 90671650296583557193433100) (lf 14228414548) (lf 101166210285606) (lf 90671650296583557193433100)) (node (lf 1035937878814244998) (lf 9150404802561591132190) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040943787) (lf 117661435084876) (lf 16040943787) (lf 16040943787))) (node (node (lf 42334217707533) (lf 107215269134352) (lf 9076626821371245559816) (lf 42334217707533)) (node (lf 16308936883) (lf 1116979577059786768) (lf 114362497499206) (lf 16308936883)) (node (lf 8707854107422429315212) (lf 7822284272944942678060) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66528305913909) (lf 1130512367248523272) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10256777044238822162438) (lf 89620801896478) (lf 8560226075896518934540) (lf 10256777044238822162438)) (node (lf 3825655861) (lf 16643981328) (lf 3825655861) (lf 3825655861)) (node (lf 680011) (lf 117659421818926) (lf 680011) (lf 680011)) (node (lf 1007731) (lf 936833944576983060) (lf 1007731) (lf 1007731))) (node (node (lf 3557138469) (lf 98966986276916) (lf 9076536757075279380502) (lf 3557138469)) (node (lf 1564735) (lf 9298023790048298139676) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 7896125297933001785398) (lf 1876163) (lf 1876163)) (node (lf 3408159) (lf 1130512369932877872) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3228009) (lf 6051162634893771505672) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1008922875703066708) (lf 130853024677926) (lf 8707709974640019669132)) (node (lf 110514274869385) (lf 7822338308443889827870) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 1117004866230616140) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 25840603750407) (lf 10939777040) (lf 6493893502061884063756) (lf 25840603750407)) (node (lf 101716973740197) (lf 918829986595848208) (lf 134156257230956) (lf 101716973740197)) (node (lf 1728595) (lf 9298077842039919706156) (lf 1728595) (lf 1728595)) (node (lf 139104664330421) (lf 738667307118845964) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 1220745) (lf 13087637548) (lf 8781325797102559870990) (lf 1220745)) (node (lf 136902151184565) (lf 7084261378811794538524) (lf 136902151184565) (lf 136902151184565)) (node (lf 9224371956932425629850) (lf 1135002772065714222) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523849849) (lf 10403102742) (lf 8523849849) (lf 8523849849))) (node (node (lf 88859811120685952352403462) (lf 900827140743299136) (lf 130851950936086) (lf 88859811120685952352403462)) (node (lf 12819226783) (lf 136349911810076) (lf 12819226783) (lf 12819226783)) (node (lf 7852564549) (lf 9298276005921082507318) (lf 7852564549) (lf 7852564549)) (node (lf 3457325) (lf 936849887965347896) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 8707502788712033533960) (lf 9597689991)) (node (lf 131403519221903) (lf 1135030259721961539) (lf 9076680886557006659632) (lf 131403519221903)) (node (lf 13758980235) (lf 963857190132301854) (lf 13758980235) (lf 13758980235)) (node (lf 16040943791) (lf 16912466044) (lf 16040943791) (lf 16040943791))) (node (node (lf 44533509398543) (lf 10469531676) (lf 7231862344203410636812) (lf 44533509398543)) (node (lf 9002857885867424645268) (lf 98964502642704) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 1008900882987483180) (lf 134705007206597) (lf 134705007206597)) (node (lf 136905775440055) (lf 1044920335097200652) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 85837127663780156267462668) (lf 864786790463569966) (lf 8560081961807954444302) (lf 85837127663780156267462668)) (node (lf 1564851) (lf 9150359765465805717532) (lf 1564851) (lf 1564851)) (node (lf 14832804045) (lf 7822338320538517733428) (lf 14832804045) (lf 14832804045)) (node (lf 3318163) (lf 1062939682415673380) (lf 3318163) (lf 3318163))) (node (node (lf 7046897703) (lf 1135014321366990912) (lf 8707655926492527198244) (lf 7046897703)) (node (lf 1630403) (lf 6715389548831227346974) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 136352327729216) (lf 7047274535) (lf 7047274535)) (node (lf 3506491) (lf 13154345028) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 13959651408) (lf 1204357)) (node (lf 15772000427) (lf 954875276826345539) (lf 9003056033251550101540) (lf 15772000427)) (node (lf 8412670172895966150788) (lf 7084360459103108497438) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136904835915977) (lf 136352864600136) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9597722763) (lf 85766403489808) (lf 7231916385199915925512) (lf 9597722763)) (node (lf 4362477585) (lf 954848888546885648) (lf 135252279214136) (lf 4362477585)) (node (lf 112713566560397) (lf 8264952087519248678956) (lf 112713566560397) (lf 112713566560397)) (node (lf 111830139851395719213236274) (lf 1130484879457419272) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12147925139) (lf 900827138461597726) (lf 101164465455116) (lf 12147925139)) (node (lf 135801968418967) (lf 1008916274136809488) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116066455) (lf 9298023799943902789678) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905775554793) (lf 936833944174329870) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1843357) (lf 878307492533633076) (lf 9002803822876323872788) (lf 1843357)) (node (lf 8389107757) (lf 7084369465202851627036) (lf 8389107757) (lf 8389107757)) (node (lf 15101305041) (lf 7379562420672666271798) (lf 15101305041) (lf 15101305041)) (node (lf 3277077) (lf 1062940781927301158) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630585349) (lf 3539291) (lf 1071984265065775208) (lf 4630585349)) (node (lf 90673421238059478307602444) (lf 14362001475) (lf 9076626837863919976486) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 7527136360068471586846) (lf 44535120453701) (lf 44535120453701)) (node (lf 68726792478765) (lf 13691240524) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112711552835723) (lf 112163272884240) (lf 114358336749576) (lf 112711552835723)) (node (lf 1482805) (lf 810742494416699408) (lf 130855172161606) (lf 1482805)) (node (lf 44535388905489) (lf 9298023798844391161900) (lf 44535388905489) (lf 44535388905489)) (node (lf 136905641320661) (lf 16845438984) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429708439) (lf 878297596391964716) (lf 130851279847436) (lf 14429708439)) (node (lf 8120639543) (lf 1117009263874179088) (lf 8120639543) (lf 8120639543)) (node (lf 1810635) (lf 11677974574) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 1130531059751780372) (lf 2072701) (lf 2072701))) (node (node (lf 99517413499013) (lf 864791188510081078) (lf 9076545764274534137878) (lf 99517413499013)) (node (lf 8523358271) (lf 8265042150715703230492) (lf 8523358271) (lf 8523358271)) (node (lf 1892547) (lf 918834387998048310) (lf 1892547) (lf 1892547)) (node (lf 3522847) (lf 1044931880975925296) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7231862348606289805445) (lf 3260781) (lf 7674476113383164837896) (lf 7231862348606289805445)) (node (lf 61026184060967) (lf 1135023665269669972) (lf 9076897053841562697766) (lf 61026184060967)) (node (lf 128107132035269) (lf 918821193858514974) (lf 128107132035269) (lf 128107132035269)) (node (lf 16980484301) (lf 136353669906516) (lf 16980484301) (lf 16980484301))) (node (node (lf 96217938911367) (lf 774708756574732316) (lf 8559928838321111941132) (lf 96217938911367)) (node (lf 103916265447589) (lf 1116988373152940048) (lf 8781713156148537688168) (lf 103916265447589)) (node (lf 14295916691) (lf 136350985551916) (lf 14295916691) (lf 14295916691)) (node (lf 9150688575524852891828) (lf 1130494775330652172) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 101165137297544) (lf 1008913530458210348) (lf 8560027918612425900046) (lf 101165137297544)) (node (lf 499763) (lf 8264852999531353325596) (lf 499763) (lf 499763)) (node (lf 8389402717) (lf 7527136372163099492404) (lf 8389402717) (lf 8389402717)) (node (lf 8523817025) (lf 1130494776941264932) (lf 8523817025) (lf 8523817025))) (node (node (lf 1035927981531652258) (lf 12886237248) (lf 6494001601647080685604) (lf 1035927981531652258)) (node (lf 11806208975238779568176) (lf 9298113862040845713436) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 15638241477) (lf 109964048269376) (lf 15638241477) (lf 15638241477)) (node (lf 3457327) (lf 1044936279022436408) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10134610055) (lf 3219847) (lf 6125057697579801018376) (lf 10134610055)) (node (lf 7010555477762724118670) (lf 1135043453861691459) (lf 129754184122416) (lf 7010555477762724118670)) (node (lf 44535388921925) (lf 9298275992726942973982) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040960209) (lf 9298167936022699835476) (lf 16040960209) (lf 16040960209))) (node (node (lf 44533509398537) (lf 1008913529384468508) (lf 9002749775282748817420) (lf 44533509398537)) (node (lf 65424767508519) (lf 12214255632) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364932) (lf 7084360467899201519662) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1117028513516142806) (lf 1071941932861472780) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 103914386137229) (lf 11678277678) (lf 9076626824669780443150) (lf 103914386137229)) (node (lf 1466539) (lf 7084333436405832597532) (lf 1466539) (lf 1466539)) (node (lf 16980353181) (lf 9298077846437966217268) (lf 16980353181) (lf 16980353181)) (node (lf 3482023) (lf 1130538757407031332) (lf 3482023) (lf 3482023))) (node (node (lf 7046832165) (lf 918844280247222307) (lf 7305739405685070168100) (lf 7046832165)) (node (lf 46734412161093) (lf 7822194193255813709854) (lf 46734412161093) (lf 46734412161093)) (node (lf 16040927463) (lf 9150539929242110165056) (lf 16040927463) (lf 16040927463)) (node (lf 3408193) (lf 1130533261996294212) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 1098992668690514000) (lf 1204359)) (node (lf 8633859947400709554314) (lf 1117004868713644108) (lf 7674638259462424887334) (lf 8633859947400709554314)) (node (lf 98531217821732469624815622) (lf 8264952079822667284510) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117020816129425608) (lf 954873080621727816) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 13624270987) (lf 107213926793232) (lf 8707655911099364409352) (lf 13624270987)) (node (lf 12953460909) (lf 85770362912784) (lf 114362363281476) (lf 12953460909)) (node (lf 121510062301325) (lf 7084369473998944649260) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577880275) (lf 1130494775062216712) (lf 16577880275) (lf 16577880275))) (node (node (lf 14295474325) (lf 13087522846) (lf 9076626823570268815372) (lf 14295474325)) (node (lf 7010591510958326464662) (lf 954875276826345488) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 9298059828740921819182) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905708437736) (lf 1130531059349127182) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 319523) (lf 954862087988478004) (lf 114359142055956) (lf 319523)) (node (lf 12953559197) (lf 9297978754052024352796) (lf 12953559197) (lf 12953559197)) (node (lf 942181) (lf 8265006136212335362102) (lf 942181) (lf 942181)) (node (lf 3293463) (lf 1098969578946330662) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630683653) (lf 3473761) (lf 1108013062084804712) (lf 4630683653)) (node (lf 130304007577765) (lf 16643981379) (lf 108862791794726) (lf 130304007577765)) (node (lf 44535120453641) (lf 9150449838557864919070) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788191944845590604) (lf 9298113888429124780108) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 918828891447050372) (lf 116559171977232) (lf 129751499767816) (lf 918828891447050372)) (node (lf 31339638464533) (lf 11543085072) (lf 129756331606096) (lf 31339638464533)) (node (lf 1513254010118275088) (lf 8265042159511796252716) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 139104933028069) (lf 1071941932593037320) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 118209782145171) (lf 864785690951942188) (lf 9003056020057410568204) (lf 118209782145171)) (node (lf 8120705081) (lf 1135030259721961488) (lf 8120705081) (lf 8120705081)) (node (lf 1827019) (lf 954858786970566702) (lf 1827019) (lf 1827019)) (node (lf 139104664527037) (lf 1130494776001740822) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1026915284114751620) (lf 954863187500105782) (lf 9076590800270807924758) (lf 1026915284114751620)) (node (lf 4228243487) (lf 7822338307344378200092) (lf 4228243487) (lf 4228243487)) (node (lf 1925283) (lf 138550679928886) (lf 1925283) (lf 1925283)) (node (lf 3227943) (lf 1071953478740197424) (lf 3227943) (lf 3227943)))) (node (node (node (lf 2617319431) (lf 3244399) (lf 9076428662987640897544) (lf 2617319431)) (node (lf 91277957943850287122169894) (lf 116556688949315) (lf 101166881374256) (lf 91277957943850287122169894)) (node (lf 1044949476249747652) (lf 136350046027806) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 139104127590573) (lf 136353804124246) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95668115988618) (lf 819744752848519196) (lf 7674512144379207122956) (lf 95668115988618)) (node (lf 134702859460773) (lf 864790088797028368) (lf 134702859460773) (lf 134702859460773)) (node (lf 1744981) (lf 8265096202707324796972) (lf 1744981) (lf 1744981)) (node (lf 69827109511255) (lf 1130504670935449612) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1302683) (lf 1135001672419401772) (lf 91268994875406) (lf 1302683)) (node (lf 516139) (lf 6420241642551826022428) (lf 516139) (lf 516139)) (node (lf 6241820701) (lf 9150449850652492824628) (lf 6241820701) (lf 6241820701)) (node (lf 8389402689) (lf 1130504672546062372) (lf 8389402689) (lf 8389402689))) (node (node (lf 3288653861) (lf 954868679756505152) (lf 8560036937906308562980) (lf 3288653861)) (node (lf 12953559217) (lf 963856090620674076) (lf 12953559217) (lf 12953559217)) (node (lf 15906676901) (lf 7822338327135587500096) (lf 15906676901) (lf 15906676901)) (node (lf 3506485) (lf 1130534360702631992) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13355901063) (lf 3441021) (lf 8560027915313891016712) (lf 13355901063)) (node (lf 8781505959783715618958) (lf 138549404876924) (lf 8707908134668730171440) (lf 8781505959783715618958)) (node (lf 44535388872717) (lf 7084333445201925619756) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040730801) (lf 1135023662786642004) (lf 16040730801) (lf 16040730801))) (node (node (lf 10035389090457605750792) (lf 1134996726765027356) (lf 91268860657676) (lf 10035389090457605750792)) (node (lf 93694038668630720082395158) (lf 1135007169977434128) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 100067235512366) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1112522164304265398) (lf 1130538755796418572) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10551816850382935736334) (lf 1008901984982138926) (lf 114358739402766) (lf 10551816850382935736334)) (node (lf 2056363) (lf 7895990175650529263644) (lf 2056363) (lf 2056363)) (node (lf 8523620447) (lf 136351522422836) (lf 8523620447) (lf 8523620447)) (node (lf 3211529) (lf 828753601303609382) (lf 3211529) (lf 3211529))) (node (node (lf 3825606665) (lf 13423370312) (lf 9002839860469435924516) (lf 3825606665)) (node (lf 97926681115941660810297348) (lf 9297933719155262193694) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16577847527) (lf 9150593972437638709312) (lf 16577847527) (lf 16577847527)) (node (lf 3178821) (lf 1130538759554515012) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1335435) (lf 3359063) (lf 16846225512) (lf 1335435)) (node (lf 26941055082509) (lf 1135019269370642508) (lf 9002803832771928522790) (lf 26941055082509)) (node (lf 127007083520135) (lf 7084369466302363254814) (lf 127007083520135) (lf 127007083520135)) (node (lf 16040960235) (lf 9298276015816687157320) (lf 16040960235) (lf 16040960235))) (node (node (lf 24740957888523) (lf 98960543219728) (lf 7674674271766769500168) (lf 24740957888523)) (node (lf 3557187603) (lf 900806791724777488) (lf 130855037943876) (lf 3557187603)) (node (lf 8707854109071898132676) (lf 819749698637578284) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727597867123) (lf 1130504670667014152) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7822230220957683957892) (lf 1116982328389730334) (lf 7674737324360576057356) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 112158642372624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 761931) (lf 8265060175009817395246) (lf 761931) (lf 761931)) (node (lf 136905708339384) (lf 1130537656418992142) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 1368227) (lf 1116991671687995444) (lf 134150351650836) (lf 1368227)) (node (lf 16980091061) (lf 105563585773596) (lf 16980091061) (lf 16980091061)) (node (lf 106994141370981130044981282) (lf 109963377180726) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473693) (lf 1130504673351368752) (lf 3473693) (lf 3473693)))) (node (node (node (lf 11074084997) (lf 3195235) (lf 1130537662861443182) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 16913031292) (lf 9002947947960004640806) (lf 6936768500368374268044)) (node (lf 57729259970569) (lf 109961766567966) (lf 57729259970569) (lf 57729259970569)) (node (lf 16980484331) (lf 9150593979034708475980) (lf 16980484331) (lf 16980484331))) (node (node (lf 1171471) (lf 136347495456784) (lf 8707908112678497615880) (lf 1171471)) (node (lf 93089501971846011145191444) (lf 1135001672419213328) (lf 129757942218856) (lf 93089501971846011145191444)) (node (lf 14027432137) (lf 7822338316140471222316) (lf 14027432137) (lf 14027432137)) (node (lf 136905641205941) (lf 1130481581190922252) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659209) (lf 918828887084392492) (lf 6493929531958414721038) (lf 10134659209)) (node (lf 12953526455) (lf 138546921832464) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 9298167915131978907694) (lf 2056403) (lf 2056403)) (node (lf 1139548160517701820) (lf 1130511268676403222) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 3691372583) (lf 1116992771199623222) (lf 108861718052886) (lf 3691372583)) (node (lf 12953575599) (lf 9298077833243826683932) (lf 12953575599) (lf 12953575599)) (node (lf 7315726437) (lf 963870384271835190) (lf 7315726437) (lf 7315726437)) (node (lf 3326251) (lf 882806692436803640) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764852231) (lf 3482023) (lf 6789041405042750504968) (lf 4764852231)) (node (lf 97318524510375) (lf 1135024766928781398) (lf 7674728336952530599984) (lf 97318524510375)) (node (lf 1044949476249747592) (lf 9150539910550412492830) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1957999) (lf 138553498501216) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 900827138327379996) (lf 82472767504396) (lf 26939175854093)) (node (lf 9002857885867424759972) (lf 954862082686615568) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544200348022960848916) (lf 9150548925446248644652) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 113038991888536552793096246) (lf 1130512367516958732) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 10478020865789331144716) (lf 107213927465004) (lf 6789194530728616263694) (lf 10478020865789331144716)) (node (lf 1548467) (lf 7527046286976412385308) (lf 1548467) (lf 1548467)) (node (lf 15101305045) (lf 7896107282434980642868) (lf 15101305045) (lf 15101305045)) (node (lf 3195139) (lf 11007123492) (lf 3195139) (lf 3195139))) (node (node (lf 3825606695) (lf 1008911876090257472) (lf 7231916400593078714404) (lf 3825606695)) (node (lf 581699) (lf 9298275991627431346204) (lf 581699) (lf 581699)) (node (lf 9003074085041038983332) (lf 918839885556187200) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 936856485035114564) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4899020805) (lf 3359103) (lf 6789149491433807593480) (lf 4899020805)) (node (lf 35737416622125) (lf 774704900767711248) (lf 108863999754296) (lf 35737416622125)) (node (lf 100344237589254090412032012) (lf 8264925065921484406828) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15638077617) (lf 9298276029010826690656) (lf 15638077617) (lf 15638077617))) (node (node (lf 14161191059) (lf 85770363232284) (lf 7231916387398939181068) (lf 14161191059)) (node (lf 101717107957911) (lf 12885426192) (lf 101717107957911) (lf 101717107957911)) (node (lf 12618104422856248672326) (lf 9297978763947629002798) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 66528440393785) (lf 1130494775464869902) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10671546511) (lf 1135002771931029550) (lf 130851414065166) (lf 10671546511)) (node (lf 4362575925) (lf 783712105525526556) (lf 4362575925) (lf 4362575925)) (node (lf 8523603999) (lf 9150539922645040398388) (lf 8523603999) (lf 8523603999)) (node (lf 3244301) (lf 891803996086911014) (lf 3244301) (lf 3244301))) (node (node (lf 10920724719606016802824) (lf 109959619084355) (lf 8781541981979301953572) (lf 10920724719606016802824)) (node (lf 125908377215173) (lf 7527055295275178770462) (lf 125908377215173) (lf 125908377215173)) (node (lf 16577781927) (lf 1116998269160849472) (lf 16577781927) (lf 16577781927)) (node (lf 3162439) (lf 16845946950) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p36240 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b8a3d0c7a106b620e43f353ff80d64ec23ddc7eb0f754cbe23384a4862b067c18a932ea7fb118499c53fb833e0c242ff81cea763067c9d853d7906a205e43a8816a74b4bb41e740ff81fe151a274c4e927490fde1ee83f6a61f0e7c1bd4307833e0c1c98753c980e64c9a9d8c5ff2791215e03c93228a17142c9eb47b787ce01dc28784288f0b159c2794419a762064a065c24d0bda065c1ef93f910ae217443387eb10061edc3c28419038e048c06553f98c361992425c86f10954fde2e384db0d554fd60208088a7e7219c42b47df91021f7c1ad53f18d221bba9f7c2bb09b6042a209c3df08254fb61cf82dc884f0f9c2f9844d084d4fae0cf930e89f31ba418e44f589ea14b427c53e98dd2145a206c3e508194f9e20a93e581921e0c40153e38a7a14dc28853e185460e4c16e53d9a73e0f0c1b7826e90db16f4109866704e91ff601d80888f23114c9e746df90da1e422ccc3e5008e4f622cbc5990b2e164c27e93b505e2201c3fe86dea78f067c9e3463b8c3618ea9efc69906f505fe0bf80d2a7bb098c9a753db8b5e16c401353d9893a102a9ebc5050a8d4f562f48414a7a71a541bd4869861a0c4c1bd483f90de20fc2cf47fd906221a20e9c19f03a51d9e3b387fc8eef1ddc04153d18be611149e7c5cf0c2d4f363fc8082a797093c33253c98612074a9e3c34303a54dde3cd87a68ff34ddc3fc53c582de047a9e1c5f526a908e6025814e846308e4118837aa7834c444004519900e146430453bf8a6e127a9dec5b30cd5146641888488a2f145c29a8518a66301e499853bb899614529dcc6910bb216f29dbd3b7024d03661f280d8a76f1e5440253b58bd613f420b431f8bfa01b4214431d863a0d9c18f48598b9a1c5430b478390ce1e0a211c3e708451e5642c879485cf01cc21342e385ce0d7c171530f80f24c3a9d9c12f0b0a14529d8c1170ad613ca9d7d3af1ab20e3c64353af870a0dfc1c08c928da7067402281b28d9b1b4c2d286cca75b12f42b084a8a75721e43e3c85f0f8d4ea635286a71be1096e102825aa74f17740dd53a589ca151a9d1c08f01654e8634886ca860b1a442ec86ca86030c14180837aa73f0f0c18b539d8b76009a9cdd2b525761c2c9415399811e034237ac08f016d1bce37985ad0de9121e1df8486a72f0f942af8561081d1fa61ad87f50fd11f7643587dca72b0904124820d01694e4e37886ef062a144a9c8c08f01694e3e0ad815501694e36266869aa717023c0695389834208340135387803216f29c2c5ed082b0f7c20a5383a59a1c2c947538187be019420b486390b2218a9bfc2a306f51bfe37f9286a6fb067c2fd85bca6f70d8c2a35379849a2b2256fd37915ca1a8c56f53798d4a1a9c598537790de1dda9bad36f101d1ffe3ff886d0ee94d3600b934ca6e7082c137481990d620629b8c5bd0e561a5c2a343f587ba0fd29b7c86d0ffd4db6299854509414da63959368a6d70f742e1843b07e94da63498546a6cf1b1c39e40bd825e16140c040b98172003405e5365896203d29b1c56707f212829b0c615097e1a2a361c6c30d6616f2243c20b052209d2240c4810a3e121a281c5030eda1ea239fc56d0e7d4d7e394873d0e7e1a442e985bca6bb0a54341535b833a00fc2ed82d303711d8602584088ebf00243b0875ea6b31894235442b80ee0f9c28785fd08554d5e2e78406a6ab067c18381d2a6a70e8c0c944e789c6139c2a353518b12064a9a7c19f0bea07429a6c01d01a54d2e2b384a48e3b1b0438e534985460c629a3d2d3177a029c5b35345a30645ec382916ca6870f940ce804d004d4d06265854685af0b2c16b837a9e3b11143d948658baa126c207478d90de1e3242ac86d10a91d9e3b388649e373c7478d8546a67f1774026840aa67b20c43fe47b190de1ec299dc4490f6717cc99c476b8ed61eca04cc15b01310986130825f06f510961f38424a6730f9c213533187ce4cc265cc74919714cde14a932ca66b15742a88ce4a66733ac3a98ceca65b0efc1ed47a5a65a1e92998c601084d4cbe2ff81d283ab067c0ea532d910220ca088c1110236009a995c20b04e94ca62b384f0a64f0f9c215532583123152991c3e70c0210aa990c19f0c02075298fc561097a128298ec62d04514c6e3fd877f90ce1dfa3c7c8590f1d2136433884ca6331a4436453178ac2128298ac563073e4c4e394873ea62321bc3fc530f8c02074a40fc881103d208e3cd88348f8721d43e1476d8eda208a984d309187606345aa530d872a4bd2984c18926114c2e3ea886b0f394c260c18ba8a60f1fe44378844a60b055c0ad80d290ef1f544358876a607082c13853018b421bc297fc77110f54bf62fb86f0a5f70c8497cc36f04f14bde0d081a306f54bd61058244a5e7119c2a352f18e520e8432d8740a5df019c044800d01a51dbe3b7878b01e94bb63f7879b90ea1e6a975c7ef0fa721d43e952e987d20fac2a352e789921382972c4c90a054b8e15192e184160e6c1bd483d82a215740b147f3853a0bea06cc5d90819035e06b801501b11dce3b987f28ebb1d7441e859e8f9f217c3e747cb91021f2a96fc4cb09e521ce43a8872a5bb1fb496dc8810f491eb641c87ac90ff220443f47718ee21e8296cc1510146059496bc0f525ab1e6c43a8788a5a74b4c66280a515794b4e05180a916354b4631583750a8d) (ReplayFast.packedGroup 6 0x47c419a833715ba4f8457f4595829a1652119c2330c4651229f2c3bd07b54d9e01984770b254c8e3e387bea4171f8c41a4593896e2044407931126de164a30cc05f27aa09449f24595a40616549b391f08b2f0a8c16e459580ba01ac991841104f6067c271842d08ae050490191f1289a46942f293d510064dbc9f988430b2a1c14385920b241217fc0e888290496186433245958bca18242ca85970cca482c12594578bfe0742a2ac0c31a4d514e3808608a8a3084c2de532380ba01ac99191fca89f1b0435f840e8a33146420a544da3c621d4903544b89da103aa24c091042d511e9838608a63717140468033044602ac98d83f4a86f03043af542d88ea4daaa03d36b0f7750dc25b405da29a4754271942d085a511ca24938510121eec40287950bda0f7c02e8197029a05040a391f1234a461c176803701f6071ca038768a893138c22991faa88f138ca169445889a47f2a1fc5630e7150f62df8608a85317e499354178fca1e629fac55f09e14f662b0849ea64b00cca0b51ff87b60d7c18b51ef8b8e0fda8f0c35d0641469e02091a38b9e102a7b0c5f10e26185a271d14d27ea00ec0a694312852050427194251ec24fd40a6803b2862468c02f91a723e2475417693850bda20243dd81c704a619d490351a7828246928d1d201234647bc8e982ed234e19d48ff82531b3e34541e1943ca34f47bc8d191d305da4784073824d15d64f645624f61a85a01ac3fe93f490d713f490544e3a40221ac8a693f5007605049008147029a509496c91f10b9e103420585672862469c25980e723c6138c17184f30a6a16446ba8f610662030c9928de49ec335d46948331052a3792271d201284a4b640a093f500760534a1891a7096647c42718f6103160644618942706560c746104f6198aa06246f2942706560c746d944e3a40250949fa803b25b2173c205840d0ace123c2718f6102820534a1891a701ce478c33a91a5018650fc0c79427288a0c74a215445807616643438089002a0a4c05954439a4e048c67b543da87a09e2a20c5350b21469e900814d23e2051c8d382e315ba461c15d9208a34f4b648d394278be2509aa1fc1730b0d50f61b78316a8770aa40814881910247cc8e881e323b94fd69fa914ca85f13c429e84a0a7eb48049fa886b285d50e60358874a86f204c3fd542d829a50b2435c86b00da21848fd843b24054fd69fa914ca86b1ebc294543386860c729fad3f5285e4802a18c06b011150bea1790e8a7274e4c8f8542f81c22c32a16d1f12406079c8ea542b89da0362a12c06d08494fd69fa914ca84301b443053f5a7ea01aca108141240243a40708147029a50948d385f10e1e1e428d3d1f1063a47548d38aeea85347c48f181df23a9509e348870f0ddd50968f882e321d2461c90480e105762b727b0cf5f1ec2151aa10d201284201b496c542388ce02627aecf5b1eba151a97dc3c325f55086900842525b1469e17682ef234d164e1fa85930829507e07380e121c550762f28414a6eb179420a93750971505e23b936aa7731c84348871ea76b17542055393a4064d9e0fc91e2a5b347f421a9202a5a314d42794881910247940ef91d69103079c0fc91ce90eb0994437c5fb03a121ae8fe842f23f51e3e3c7800890cf180421448618be610a242fc5ff2725032e02e80ca90830e3496c48318bd219922cbc0630b2d20be39692d0905b0f94a0b482b80e20222414c3e527711fd61ef93b48dff1bf437f47eb8e524d9a0b1c15102c505de0a9817682fb054c0be47358e461cd20d6c195035905960a8816482cf05440b3415f82a2057a0b0c15102c10fc61ee83f087e70f741f9417b82a605ea0bcc15302f1071e0cb81c6882f0f7c20b47458e4a1d123d7c7f50f5d1e8e3fa87a284131fac10447698fd61da23bdc7eb0ef51d964188764900f20c4403479790621e5a406c85f10191ef642f87bc8f17217c3c547d590d61f523f1c8750fc51d8e43a8762901721d4405468f91021a3a3f2c8810fc91f6644087d89027219c409477d90de1df2347c8610d1d167e420859e8a5320bc2944827905614a23f3c82d0a511f9641385288fc720a4294435b8fce0d6a3f0c7e306b51efe3f2835a8ec71f841ad42098f7e0822004c76300111d963b280088ed31da4004541b8bf2108a9eac05f27a90c7e1f3831e85cf0f9c17353a7833a4e9a9c6c72b27194e160329384817b055c05e535987d24d6239fc7290e7d1d861f2876090cb0f94432535787ca4d5a9aac07526a9040e0ac81028d371cac34d42178342085a0e8c19f03a1073e0cf81ce88d70fa4235417182aa05c20ddc19d037506e60ce81b8836b06740da41b7833a06da0e6c19f039910261f28408881f0f94207462b8e5a18aa39ec7290e791cee394873a8e731ca439c442987ce10a2156c1a3055913561f584d4836706740d9418182ae06023a0c7290e81102e1f2840a880f0f94203431580ea0c523dbc5fd0f6d4f0e03a93c2a7bb01c49ee532180f24c8299fc3e5267d4bc62b692f0a833017c0329148a82f1254205541586de0da418c5413804e16bc0e8541189961442a07c5950cc9503634886f6859b0b341bd540b80d6067c13181d084930ba49f5424384860d841245409888e4ce2a03c0c5024950160369338a8070074059540180da4b8e2fc93388b3317542cc48398786)) (q (ReplayFast.packedGroup 6 0x55c06d815902b63a640cf8947004d3c6e78d95511dd52506471889706c60dd4122854502b20dac299815b094e0f94013819f04e2250474c892f1e363e3c7754f1b843e088c7b34e999d3209441268f929d33151429d85330a823bf41278f1a9283056c0ab80da91c7225c1b18375048a15140ac836b0a66056c0ab8fb31da23edc7a88941044a129c1f28027033e09c47b8892f04a6036c780489786c60dd4122854502b214cc0ad88971f663b444718f511282129425383e5004e067c7b881dd0ce63eba4a0cf51044a05640ad956108f211ec7d48fa107ca009c0cf85a91ee2102c22881db1d31238e7688fb306c60dd4122854502b20554299815b033a4d0c01384a71f4211ec4a088e3014622ba7c7cecd1d7a3b241268221125d25b60ac815b2ac5225e7c7836306ea091444b815902b6557411082231d920674013822302b605641108ec9268614cc2a284a71d9a0dd41b5930504de3af4ab2824d0c6a25b2ab2cecd06ea0d8c1b5853304de3af412693131301558e0db819d0b4e009aaaec36306ea0914aae556182b2056c49e8941004d557eaaf847908ea3b62aafcee108f63f7aaaec15902b6251c4a18026aab7556c0eb81ed1d29556e7a681e11d215556aaa81ef03c63d32aaacf6303ae3e2a7c7c36306ea091444b815902b63e3caaa8027033a556aaaac36306ea091444b8f8f2aaa556e0eb8f66aaab169c0db48978a8a0564299815b033e009c1f285a7094e225c7759555036e3d9aaaac155043e556a44bc5330a8a0f9425395550442250444b955d03de3b9aaaec5330a8a0f9425382211282225c76c84750ce63b8244bc155044223440528221112d55562d381552aaa088caadc9412ab32344aabc0a5112d554e1b18375048a3b440ac815b2aa6067c01381ef0b4e55560db8ec8aaa73b440f18ecc925f05640ad892f125a009aaa8c2211d911fae2b4839f0fd5553e16981b4aa9b02a40b2554b8c82192c2de55498b0a1ba409c8514aa8f0e8c2b7952726261ab4a9e46258e5a18942a355458342067c13743fd897e0ff423055438aee1c940a885510fc5550626584f0aa7f0b6c237553d8c9218fc2de553b8d6a1b142de4df58aea15dc6fa55398b5a1684367553788c211642f99326aa6b193c25355338aa254b2a98c28b010203e2a97c60d0836115a117c53d0a6e1452115c22f06a208aaa96c38d01460592a95c56b0d72549aa94c62108d5549e1d1873ca9fb15bca7e5521870209fca905525a0f248340f491d8aa4716cc368446f8bb606ea13bc52708de137a139c27706d209caa90c2050459547e327849eaa3b045c278551b8ac64c4a711c74d0ea6388aa8cc5ff039d545e35482c2821b0434a8ac4d30205544e1cc9312aa2314b428a550f80e20732a86c5d7036d542e10d82beaa131aec16f55078bae06d2a82c7ad0fa121de43b82c0aa070d6416055018bb6175c3a054ff8c6a156439a54fd87464c4aa7dc7d50f8953e635d873c839307249cf54f78c9a53d632185bca9cf0e84a7354f38a6e1292a78c53d094953be1d094ed8ac61cf2a75c11d09e553a63ee87a8a9cf158ca6954e58bb2102aa71c5fb039d53860388274a9bf076c90d481d8f462072a6ec23f29b7175c0dc54d98996144aa6bc1bf05f1535603880269abb1a8c3528d5ca9a7194498947bf853a06fc3df87cf04ad53462fb86eea99f17f421154cd86de0902a65c4cb09dd53261b48240a98f206426e54b9815252e2a62c3bf04e9530e15a87dea9830a743ef54b987de52f4a5c8480a97f52e423f54bd870e154c05494bb8212059aa5cc80d0f3d52de2fe9404a96b176c0da54b388d6151aa58c04b276952be02481b2a0ab02a431a905521da07c488954ad8ba206d2a55c1b50366168400581d0a95301dc2125365814e030c140817d26ca529e3c587aaa94b1744a51c03f036d50862269420a61f1b3c36482a3261d528603992e2a3df19d412242d789b647ba04ac00d012a0b5c0dc44e380e2138aa4fc045036d4f069e09384a90b1774a42547b809251eaa4ec00b0371526e34a82aca78b010c9e254998bba01349f0549783a220e40e95495801606daa49c0490bb60b6c0dc5491904213faa47c047081152362ee804d081d522e3a58afca91316cc2d186cea90f0b4c0dc5485809a1032a41c2350d0905fe037817ea903173c227882ca857012ca15482d808e20b23f3c483101a1f9aa3fc169274551f609384fb264d51ee2e8947985a206e2a3bc0770f6551d62e483f4a8d717cca355473823a0b82a38c4650c5551be03987b2a8db1c541a6546b88920b9aa34c60103a1519e2f48059005603aca32c7ff0829518e02993d50fff1ffc04154619032209aa2fc5db0371517615183c30635516e2958514a8b30e6c97a544d8256040aa24c03f00d650daa22c5d1036d50de2fa85d127c3074c0e881b9107206da903c5dd037145361b4824490df17740db486b846a06da213c06d084d20c601f81b28b3b01b43d9459580da113404444a98082114c04444a3894614bc25444e384d621ba092c86b234901768a6805d0b2a01ac2fa81d305d2074412584e308a648040a3814127c2039ca2281250cbe5132092c42d00be47ec1ef9207230e46949ea803701f62004401880527e61e5441881250b3a50da9f0c14d028e138c02e859500d617d40e98615164e) (q (ReplayFast.packedGroup 6 0x31ea30ccb0b151202a45594593886a406a1f9d30506ea02ac01e8fab06d609bc4b882499d3219b4aaa40ab80aa00b47d5803d0a8a0dd40ac836b0a66056c0ce9343007e128401380ab260a09bc12480ed12e23a6433683f31f163bf47bd843500be4d9a1f9c24d03c63c52124cecd1d7a09344b840ab87ce3eac76e8fdb01da027e23b88ae80ab3b847d5805501be4c147874055a60a3e0c770802d1f560dd40ac836306d6056c1378f0f049a226c44c8027007e08fc900821f155900b67d5837506d6558402a8ea9273a164c80a802d04e23e0c1278ac8805b558402a8ea904923fe40168fab273a4c6c04f805902b2056c0f681f724023f1c9a193c327623f7c7a2901908661ffa02ac0ab00aa00b60ac815b005a4d0caaf40558156092402a8edd086e3eacab0939d007a4c6c04f83f30bd23bba1f9c05928c901567d5931b2ac2092404f805508ee18640558fdb086e00f433683f28c3302ac7d5815b02b24d0c0f68f5e815701547d5837502b20d8c0ad8e8701da11dc7509343047e3a4410f8ab680ab00f47d5931b2ac2092404f815902b6015474387f91d224d0c750866d0c3100162178033096e4d9c40880050efa02aa30ccea5085e00cc076815b02ae3adc2f48619096e3a2c408880f01b64c4442a824b281e0fd23fcc05506c60dd40d2823f1d0e3eac10f80ed156d164e7d5803d26365584124866d013d0156ab082491e363eacab0939d049205640ad80551dba01640f68ec92686557c2c98ed88eef3fc478484e31ef50fcea338ff080ab3eacab0939d00aa1de440984b680ab3eacab0931b0492027c1f9805900ae01547bf8f4127861dd60fb8fc287e73eac0159561273a020a04fc54502b20554299815b1dce3ac4809900100564e7421b83df00b21dd43fc821f1ec606749a184a108b63fac5d589ef13e2027c01380491e5a041e3bb93110ebe041c1f947f99dce3ac48099001273a1dd402c8437005615140ac81550a66056c0f68f63033a4d0c250845b1fd62eac65989f1004e01240d78f2d1ab6042404187f907e51dd60ac815b08ee1dd47f54249a6363eac4308eb10492056c0ac8775a6863d9a124cfab2636558443090131d624e740ad815907ce559c0cf8027005218047f5843d03da3d8c0248f2d2ad63d2c124805501f6020c3ba86df28f955ae18395629e3b1ab434d4861aace558429d85411e3a55ac18393b10a2a54dc430556b9f5655ac755556d83ee3b52ab5c1f71f9555a609a814eaacf3aac7d581e11f0d3bbe3368eeeaacb3e0c7bd8f4d08ee087c659556383ee3f3aab0d31b11a2406aaafc02b005e3b62aaec2d71e515566337803c805b00b40158ec8aa7f0124a9f4ffb9fca10cc7fd5557aaae10fc2208fdeaaaf3aa421d8ea0aaa702a45565551887e3f929edc5b30cb94e7607780e91dc14c6e7d581fb1d55186604680df0c31403616d811e9f7f187c9be4fb387ca0f9c22e4fa98baa3c827d0c515264d3e5e0fa8f508fff1ffc3fa4f9380b2015c02a8fa51ee20c1c79c4f8f82b2056c2dc939c9e43124c2054ef58d721cf25aec15902b64f6a497c7431c11238e2d5865c91a319e401ecfab007a408244bc0ed08ee2ad2436cab316ba0294659403d912e0d8c1ba824511c621b449785410a66010401e84f10a8a129c01f8ee30446234423d8cbf1e5205545af836306e20424644814d05b923460208223128223440f786731fd53bc604680df015524be4368eaa91a3557c7ef80ed156921b646888e3260a07ec77385ef1dce225c008801306c60dd4122836b03c207b40fb8ecd1d923bd40e885d10b6621b2468c8e3112e0d8c1ba82451de23c84468892f03f64c1478a492f83f624bc7f5804d1ecf07b47b1492f81d210cc7b348d191a207ec80048d181d2151429985f9267210b422184a711a24c14111892f1e1123460748f6711a13c867788f2108f207ec8094ef183da3bc2790c0e904460d8c1ba82450a8a14cc2528ab49e373fec21b900c9de33bc403e955b0446225c1b18375048a15140ac85330a82056c9a180490ba2129c0fb8f1b2a9e13dc0f08f7b1e423e5c23d84db197d3c6e0f08f769de307dc47185ef01d2088c44b836306ea09140e88f1b0cce3bc27b3c47b26353c6e339836306ea09142a28533094a480423c8ab49de3138c2f7801302b20d8c1b8815b268601242e894ad26fa3bc47828fbf05c211ec358931b085a185a778c3710a824ec47784ef586e215047648ee71daa17442fa93b10b7a3bc6aa7869a9dd7034c13a4941928201340208e9092833a8401f8f58925f11ec55a48e386ea0dac471930504e9238e471892f12823a44aad81fb03a217d47b14941925e238caad81ed03de07442fa8eb0925f238c4978ec903de075c773934f1d9924be2998545112e0104253836306ea09144718f1b008225044978f58928301040f781d7128211ec7f5934f1ef5250663c82851569238e299854502b605649a184a7112e00fc1b18375048a238c74381e11d9a07442fa81fb1dcd238e11188e3125f11ec65e48e39d4207847bd81d10bea23460fd8fea912f0d8c1ba824512da225c1b18375048a05641b5853302b6238c4a08f1b2ac224bc138819f004e23447758eef2aa63b9c989895f12b21d0c3a387311dea254c3878ef09dd70554aac48d19e36055446895571dd524be78d892f02b6) (ReplayFast.packedGroup 6 0x124014804500aa036c75580531e211aae43186aa80a7014c80d8fe51dc6409caa880dd279a5572407c80f12db0154755480fa03607d47af410780aa041c2c9c80f0b263c02407ce9d101e3ac2083c055034a3bac11b8049008a013433e89410052036c0834941932a3ac474a81e71d39041e4a081071f8e07f48094107820e3c540fe8f04820f226c2a2853309420554029896d1dce3fac796808d08ee0f7421e8a03020e2ed24b6c89b0a8a14cc250815503fa25b476a4941913600a475489411d0e11dc7589557280d3a467848e911d2a076474e47678ece4fda4cac9951df13c2678481f103ca3d32784cf7703b63d52780cfcf03ea3d522c9c1fd0b253be67e781e91eed26560fe81e51f15203e0f981fd1d21164e75881f11ec512662eb823d036d01560a0814700aa12640a6853b0a823f2c4078455089a144c77c815b02b201ac0cf8027029a26547d5802d03d6164c7af49959e520d8c1b88eef1e020b7415b89949e033bbc9ee805c9df33e1c0ef81d91f563bbc7af480f829a12647e594310112019c0368f871e0214ec2a08513029a0dc41b5831703b2203c1ba836b02ae3bbc33a8ef904f230047b54f019e6a077c0ec8f391dde3cca407cfab03be3e1a24cc00b007619ec0164055829a015480d8fcb007e07cc7af4055a036053402a8499101e3dc40f38f9c901f07e40f18f76893305640ad819f00d6203c013802d07ce126477ec457011101567778f5f03e6015224cc499271d300612994431801164e11e85929ddf00fc7754d2789fa349a775c2372a193b862ed948695b713b48064aaf955e02a456d4edd86ea0d8c0aa815b016a02e402282409db310cc20a4ecd807602d2133c26701ad3ade2a281550a66056c05c80b3008e127a06dc26301b53a96a4381b91d430b442794e998afe05f206dc15b02ae01c406d47f98ffe19f43fc4e8b8c124c1c9924e69962a2c0c59a874f16712c5658a8b090eb22cf258ac7510e9a2c123ffc157162a0dd41b587ff005a01c46adc27101ad2d767d784391f492c563fc867d005a002c3ff82490cf205540ab8193098613040a693b51d56557c80d837506d609d458a81fb1e012c5658a89ef0f752c567fd8b1503f63eda58ad46303f63e924f7c07928d10fce03c8601060e0fca4bad3b10a2925b65468ab701522c52468d2d31525226e44d88d101ba038475448d19d0e0394770489b9d163af40758f0e912f1d2c555486182aa21560ab8192902310d49ba47ff8cde1fe60aa853b0a66055c2c881928f771eec7b881fb1f151eee0f081e91f5d1e3e1a283da8eef07dc7bb410b8f1e042a124cfab04921ddc06f80e31d0d1dde1248fab005a1ddc7438ebd00e20784766477784923eac0748e8b1f5603a4124802d00e203b475482491d2a3eac016800b06ea0d8caad81e31d62511433c824484933eac016806b00ce053412480df1e0a077c77e42499daa077c766409f8b52009a01ec5d500821144790402d807a00b47d581f900ab05347e5403d805a0154407803c80ab027c7d5819d033e555201ec03d2ab2015201ec09f005a3eac01e8249260a027c8178fab06ea0dac13a8f1504a2027c773802d1f560dd41b181d116ba00fc11f8f63043e31ea124d02f1fd60dd40ac836b0a6615040ad8f8b04e2093caaa81df0bae00fc0dc8fcf004e4d6c168903309ee3cb426d8974813f234402ac03d0492027c02a866d202501560168055033e203c04f8fdf049217ec7d5803d02b214ec299854102b6074c3bb85d7007e06e401383e71ff207e47e393b126aa4d6c168833d20323d1428d90171e4e13dc27e86fd09b639a23bbc09f1f5607bc900409f805a01540cf880f1022215404f843508763f6a04fc8551022015412485fb03a2092c7d587ff01da197c016819f101e06f404f8fdb0eee179402f808d27cd027e0ad815900aa067c3dd80271f561ffc07685450a6600b440784a1013d1eee7d58811007a0154016819f101e092433687ff01da1fe423b87bb2649215602a802d033e09242fd815902b60f9c013808726711fe601f87f8902300f402a85450a6600b40cf880f094209243368fab0ffe03b47f5847716291ffe124803d0ffe19b477347ff9f56015412484e31d7a039c016819f02b2056c3ff803f116a009a3ffc1ef1d91092612486888ff33fac0f78f588b2700fc4b643f3a7623e82124c05506ea0dac0ad81570bea3bac0e840ab868604d4374831a800b11dc0024055a60a02ac7d5803d04923eac2c9836b06ea09bc1f98363015608fc016815500aa16c449688d3043e02a47ad896b28124db202ac0551f56164c076836b06ea09bc1f98363015608fc016880f0ffe10b43fc8aad043e3d6421d8f628ff3151429d85330a821ecc3fc480f82b2056c1f28041004d1ffe7d5859306ea0fcc1b180ab047e00b42a2853b0a66150425095550ffe11343fcc7f91efd1ffeaaa85450a7614cc2a087b32aca1fe60eb8f5c8b2702ac7d58ecd03ae3b221f9c0551f560dd41b5930504de0fcc7668ebd01ce4de21f9c36b06ea4c14137854507e60d8c055823f00aa00b47d5803d0a66164c3ff84a10ff2203c10f8896901f03b47a694191df217b4046824d27cd1ffe1b5837504de03b40ac815b0082009c12488988b2705640ad842f0ff2010401385930cda3a644b747f99eb23c247bd821f049a)))) (q (q (ReplayFast.packedGroup 6 0x3240e85577851e0f3aabac3cf1e020e0c5b25573870640dc5018ef9198555c6327873eaadf0e0c501556d837e34faab5c3c70325559e5ec8a031c7d55969988516aac721e47a05561895e0fbc240555f8a5a14f4253537b83464deaaaec52b29e5556e4308838aab30c744f793e8aaaf1cb4107837aaaab0e6c0d886bf05bd05de0a992db0f9605dc3ef5551a04e3a628d3c57f234d553e6738fa517b955363a58e60aa6b019c0445527969e030c5bc55218d620b82a8ec6bf0c221c823b7c76f0f55546e5f98fa5169d540e63f8fa516f151d6a3a8c9aa9ff0edc0be54f582b20a9497040cf84aa0d6417e40cd819e0332a75d15f2a1e484aa70c0c3076e3f3aa6ac07101a95266a9094878f8e1e7aa3ec4bf291951d67d28b92a8d30cdc1958dc0a8cf2e4c5018da8a8cb2de45018d1ea8c706bc9c85451828211723b3c68d0dfa1d9aa25c07503a1510e03881d0a8331b24170538385263d9c9c1540f86560f3aa04c5671fe1501e1fc84a2a7f30eac1d68c06a7ef0cac67d53e781363a1a9eec1bf0656484a9e6c3fb20194d9e1b7836106ea4d9a066c0cd004d4e9e153869a8ecf1d9c16b539d85be0b849c3c049036d4e0e105839b260609d4a2c8241033e023c0388edd035e4f8497085af26f70a9401349bb865626ea9bcc39b25c24bdc15385bc82ef09541798176a6eb40340058041264e117a9b6c271260e09d275bc5330a8a3adc2525367a5ee51441bd5365850e0a3463f531b808a5112100c1bd04014c1e03881d2a03340646f253058c2a1a22972c2a706f54b761f283e708ad469e061817ca12f048c0bb5037979a280c71950339a7a030c6344f939f260b9280cc349203140be1bd92f7041e16f27f5c39b1fd5409e69480c318a940663aa8e5ca02f210c9b793d4a02b4b741e75013808e103a34bc6970b794036230845700da4c9a800d097243a3fe603581cc9fe30fe424f4feb84820b1e163837a9fbf13342774fdb8c6a3dea7eac20f28e13f3e2be817c9f8f0eb40be4fc3841e18aa7dbc7551d0121ae022886a9f5f048c7d5c57d02f53ea608e84f49f4b1574a964fa187f213d27cec5bd1efe3e5e0e583189f270dbc12346a18d4220fa7c5c62306f53e0e0d2822a9eff1b8c37385bc9ef7029c1164f77895601f407c4f71837e489a7b5c6150e3d3d9e1cd829303623d8e10582409ebf199c33485bc812b056c04a4f5d876e4d92408c42f26cd124e2b684928a3f039c40842778a3e09da7adc57525c93d662f1943c9eab132ca8e4f518ada54d2393c43728cd1a3e393868e841306641044f4d871a3c52754c39f1d513a1e1c88e8692db01b44b64f4b807251d27a2c5db2a9d0b5e01b82d69e830e3ca7f4f398ba206e23fac0630fe93cd62f4825127f13cce9c186fd0e0a4a32431c5d910c521be026886e9e5b0e64a8d4f298ade549a793c453234d219e03c88669e4301349d344938e52124c244937b26253c6ea8182269e2b156caa64f118ab64e94aa64f0fa67e166411f4f098dc61b9caa54f058ac213042c84f0187020a341e74ef98aae54b2501c55b14053b9636084f29dc73b9477185468a07140c0bd4ee782fa529c07b410b811a00c40854ed98a5614d4768c6c129d53ac609683c5062d3aa635d873a9d3b09c413a808f29a93a561cd94cd05bd3a1e2ae81649ab7194c1224d278ad654725aec65b0e7d280e0528164932b197c343449b85d60952246c48d0936151a4b6c44b0ff9218e025944a901f17fc0e947ff80d617fca4c47bb8f761ffc0fd81e922a11ffe8b381e122b11eee82d905d03c641923c1d05b03ae41623c0d14b22a2076c82e477d82ae035c44d477b80164ce23bcc1410a291dde0738ac88eeb194c05a410780e24e2a064c01b270d020e2278fa880b3110c7d4402b8886124c99f4029a04200a43ba896d0f76016424c802d00f21dd44b68059093200b43bb87bb00e201d41ba853b06d6150404181fb20023d2c78a802b020e09d4817851b206e094469340838ef625b202cc0591f2e3eba02cc1fb1ecd00ae30f877506e215043dd85fb0eee4d543bd81fb03da400478a8f4b1ec60f7c02c80e30bae12640168ee70036002c015808d26fa06e40db82d105a60864796869b01f64fec12580c90f021e0c3be875f10061de4778859b1db2020c2368feb085a4cfa3bdc7750eee2d747d28faf1f2607d42f28f51082a126440482491da21dec01580828eef1ddc0fe81fb1f391ddeab18fae8eeb19b402a8eab0ffe1dd47db81f71fa91dd602a880f09323aac3ff802d0eee01e43ba899510c51dd63ba8fa4932b19e478d48638bd2015440784991d561ffc431802b005a0144124946490c755b476847ff90c626542e5880f093200b400581b90a7615043898f610ffe0ce4379841d0a25218e431899580aa203c24c8eab005a01d40a1877690c7203c24c802d00aa0dd41b5815710c617cc2fa85ef1ab601ea431c80f093200b400594450b9606e400d819d06e2150443182d30d3653d23bbc9950eee3dc24cac1e103ca3e72431c3710a82203c24c802d001651142e5801b00aa067432185bd0d36524c0a74499808a1262407c0551d563d7c0f68faa820f0dd41b593fb29c24ec2014d0210cf600a206dc121029d014e0268eea8053408402a80291d56406c0f48f868053408440785d7046e041caa78eeb009a) (ReplayFast.packedGroup 6 0x136626c81e903ea473a426c1db21e9211e4268846a74f019c035826e826304c40e4516f86de0b2c12041c5838a0bf28b4c0dd2119459e14782851a154006a6483da89b341c40ee907c838b0d141cd81c504130efc14883da838b062414b81c509b20e6c328957107b653f41b483bd0482091461281af016a082400a81cc89b340040a981c5073619443f5957107b653f439d8369074e0ef4120824519f637140d782db291a030c8d38285272244ec3d7916909b24582800c2e9200207140e794e30bea42063288682a0030714104c18d05d20e6c328958b0e7e4c4c1ed873b0a5e0da435a86c5048209140ce81af016a4e4401082091a7a0cbc80092fd22dd400634386830c5616f430684c4841306fc10441c5a00207147b383bf1bc9203e28b806b101d356e1c88a0290bb07dc0fd81e1245120f60ef90808ccb0e4441e41c59ece07146f242078c161c7a0e2d00107a240041de81c5037a569c103839b039e543c7fc85f5077a0f041d38369031a1994813828522cd0716ad3900107820ef41d38369040e0e6c0e28cfb184a37148d387a70f3606345c983911d0e356ca3341c5a0020f04ad381c52b560e9c1b482070736063410486659a82301ca32861d8f324b6caa842f389a21b8435893a684130a14acc41c5ab4e40041e083a706d2081c1cd81bf038a3504603818d0afe054c391821916f251941c887990ee24b6c43f8e9902f6030417a82f30e8a0d6c30e866504122172a32cb7907223a1ca328d5b8136356aad5d0010782035aad4c1410a2d569e1e990009b7b370436b8dbcab4b150429d8512a0cf0a8c18b5019a0ce37da800d5a52002406410355a5868a4002accd02722a156360df94438186510aac3c285037e41f2ac2c87d0e691dd63ba823ea0033d9c6f2900107360f6aac1d05d218e03ac8b1557baaf23a7c0fc8eb2aaf33a6c7cf81fd1f6145be6a086d9204e45baabac6db24b955ce82e904b01c242428b3d05d29d607f48b3556da0fa454406e90f0aacf559c7cf4095812a0342ab3cf7503ca3a6aaadd15120ba07948af544381ae4542834d15f227e0bb48a850678e8e3982800c29705f93e0e2ff944291173a1c96a80f085930b241bd475ba0d21cc4833463d82820c6a1a8c7471bed0bf67b38de4840f3d9c6fc83451ece37e41cd8207077a0a5c1ed4207aab631ac7b38df9073608646e183b32ace0f6c1df8e831a7e3e0c8d380c3050a1e9c3d587a929d61e6c3e787dd065e1d6c103825d04aa222c3a1835106b2063442582fd17b6048450195891c8218f4acc86532001559e7b382971bf1556e7b381891bf154ee0359456a8d309d413785fb270701ac0e95321a206424c06e91649ecf0f2c42a42578c9a3d9a103c2070cc2095a970d5192642073403a8516a5a7469c6355115820a560a7c1d56d1b85215642a958f1cc21d3c79486bb1cb92d963e387aa91df2fcc8d38c7e89b31c946dd8da9184a154c26c84710afe14a242ac28f10aa4e0c73083af11de0c8c1a495750fde1e6c5b2874f2acd3dee501952d19852d969fb958e937708147bd48ef90aa563c730874f11de397415192e091df563c730885525a64fdc05c89bb17762d945c980a70e9e2f6475486490c5a2d9447688ef075e4b84195829b054e3c0487e8f5f0fda1fbc33d91150fb21f0c88887430456077417c49bbab1e398442a93f7075e3e0c3f7957528d21aec75492e11376068c153953d0c161c829fbc39f2ae14b4eac7839f2ae239843a78855075e0a649fb82a325c24b4c5ec52e1873e1aec754864927394b4e42a8e61075e563c7c187ef2aea1facab9879f0f8e0a8c05c829904921d3c9c1839f0e5234f467192d325c2081411383c503e2561c0a3904aa7ef02e49fb8b9317762d9419580a721f94fde7c187ef2aea51a49fb958d0656326a7c1c79b2706335c7c1538387060e045b24855851e563cac588551cc24e0c1d783230e9e56929c1d58f073e2d7242ad58f10aa3984ac793832af20a8c3288105073e1ca4abd955b25c2055c0968eb1078a0c6c0cf837b0bfe083ca4b801b00e254ec0c0852b0e81556e1cf83af2ab555ee730958f270655e4151839f0e5255ec97855838136057aabcc105073e0ebca34955b8e9e56145ec8383274a057a9c1d58f0e52569caad958f073e569c15182e10d8a1ad43949578a5c30ebc19b8bd91a7a38fc63483832b06469a42ac85504160e7c394865105263d9c1209459033a06bc0c983c725c20a9c16592f1270602d40108f5eab4f563c1cf8e61075e51a43a78b5d2b4b2f6471f83832b0156163a78b5d17b2029471f553199ca0d2417181a510de08ac31687210c2a511470d80452b0a54c472084ab0945568e1a48720ab431b04acfc11d05c556762fb86f6ab371b5432f8744ab3301f40a755978e9e39faacac31b025a064aac9c61508bd564635d8f28ab1f553472f558d81460e7c3f58ea92ae255cc3169498ab1719447545589820a04740b185571cdd561e16e837b034a080c1135585895e54c2292c65129f905de96d80c302ee14940be5583a6ee280aabfd2e926bd3e0e3cd957f0706280c3e1839f2ae6330c36380a31f05335e082811d02c6057c2ab80a319ad56069d28a02aaff15b42b495729f071d04171862d1f0555f604080f0aaf71ad436295798326055c0968eb1078a0dec18d85ff041e)) (q (ReplayFast.packedGroup 6 0x4405a4e7b808a010c16e4dbd9cf636f46e24e7ba2d23a0436d8e7aa2d31b6436e8e78a2bf443484f80dd22d50bf687e916922bd025604a82fcaa8b45dc89280dd215d41560b49054aa63005400580b6aa4f008400980b29d3315fc1dd817a8d8f0e7c36385690e8121561dd8e98812b02541df8855073e0a543c7551b8ace129c29e84f69e9710b47a555038f323e92a53c41b08bd4b4e1d483cea03317442e682e290ab0bf442a829501292156a5392d310aa0d2480c8df8a94f0d14969549f899652561fc9328a8cf06840cf8270a757496c8ee822521f94e76a7482f6820f09d40838270a6cb034caa2534f85ba40dc0db534180ce4e2a969d2d305f94cd636e8744a65b0a8c35f86b11f394b96265856707f213ba03ad15300ea09ba969c09522bb0e4c996515b8e564b928a9c27504de452e2fd81d2a0d30e7ca7c4fb78ace4d021a8c3511f6d4176ab9958301ba03948804fb79d06565c6fc435186a23eda04ac095068a0bf250aca11142a009a82ad037293e0b7281bc2dd0bb60b8204ac09510aa02546f24fb79f6e37ea293c80b102e11fc29384dc86a31d2c1a850339fb6469a0bbd36502ee342a813c70322d93f6e3d6835a9f070b7c2eb939c9ef7029c31a822a9ecf529c0784095831a02545e24177850e0a04655409582ee0e7c04a87eb0e7655c43168d291f060e340518281040a40dc66bd487045905de5e28f6702ed253e102822691df011c9d1461d8b0a06020bbc1771bc9071630a872082ef0e4c30e88ef031202540e2915b129e0e34140820519ae0a6c1518177040a0e340a887250fbe1d8c3cc87a71f4a4b4a66bc0a3071a071416f82e1034a370c66b494f838a3394671874719cd23be30e8393012a07140c494671fb6456ca8181a305360d9c1b782a705460f6c477838d040a253c0bbce832a9e31b40bb8798929f028c1c68151038a1c943ef87990f823e94ac4953091df456c672894f266a339c47783910f4e1e6c3908f7b0c22546a30ec1c5031218727edc2df05c20464a2287209f171d3c6714095812a0bf23e5c4751e951b161c78f4127563f6a09cc58502720602175c5fd0de102560c4809485970ec41dc8dc4812b0b2c7c18d290d8a1b1c35d8393038a456c10282810e5255c405c82eb0f962f745a795271776469c05387ab0f161f3c078825503ca076c86490e5292a02523e5d57122b60814140838d014640dc3cc879f0f961e2c3e38227204e09540ed80f085d702e414083bd05d62f645c98bbb014e0cbc7c542eb877a02e48ad8205050205441c680a31f1640cc81b87990f9609540bb8c6d184a1c9417587de82ef4b6c0bb91a71b8940de1c68ef9206d40ce0619033065e30927c5c3d321f93e0e0e28ccc9c3717fc3784dc3a90e089a24dc7a70f561d8c3e7849a911707cc90d47d18f465612165c18905951df6051888a85970b2c1c98dc305460ef416e877d027a0a8c8338f8306351df60e290691b860ef482a915b2a06409c165839305460b7408e9467028e04f4833831b037a067c4f785ff0d22074400d905d22961df48ae942b1c361f448a986c91efe1c3c3968f8b0d01457622f85cd0c2a1b228a5c4ab0cfe457422e84bf10c5417682e915f03e2452a8adc3b7077231b282ac1c50c39370e06b8dc28fa3197c338825d094641543e8915b0f5a469a82acbf3169e4154624515d81ea03dc0408cb701462eba8adcbdd1c86415467351538ba617343404e1b9c3655f467280a317b541be83f906f03e6421a6e1d06905960714a339027269e370c8a981cf039a17d4a8c80751ff216840a785ad023a1c7c3645153837e55448a891532292431482d832f03e605048ac913d0cf60bc48ad915d044a1c3c6715069831241a2a2bc1510f4141a60e282cb072641a4aad82a305ba04640598015027a419ca2b831aaab70b2c81381c50136519c9a78dc30762540c078956d001a002c068955aaadb026c0e29467269e370c1d8950301e24e8c05980152ab70734aa8c1bf22a607c48a4551b8cf6182c33a94710b79540e3c392db2a064b4c74155038f121e6c3c392db2a36469caa7534f99f635041da934ea8eb08143d05069838a0b2ca33839306ce0e9c1de82dd02324e8c0598015039a409c9a781c5077a370c1e9813d20d14d3e69f8d41180e540c9bb8e988597062416549418a5613c2165d4750bb607140db800d0016034416d803f008a5544165886f034a519c1c9861d2b324d3c4a081d10b5a16ac364821729920dec2a0853309e1532629f853109e125060e29067063204d434886ef284e16ac10b894129923c1c1bd54c99282532477f837aa69f556c0e8934f0dce1c7aaadc3190e1e45b48ab94c983ce0794832461d9a82301c1dd861ca8eb176c0e281b7001a002c068803f008a06940e694c928ce556cacc8dc3037e454cab6867f2b4d417e075905e9b87370ca3a8dc5184a56ae3cc83b925b6469aad3c1bf22b207f482d5599aa4e030c635951b17e60e443cf80a3040a1f1c113556da18a4554075905aaab733ec6a083b50c3955461de83c1039a03441e994c9a8ce55b4a648b7918fe028c87e81e520955326a33956d037e5322a6fc0a3218d532661280c32ab5187669f8d41180e1874a815467850a0a2c63f54658db6140e264857d0a054b5696a80f8a7334e64005939089b313648f294df2129) (q (ReplayFast.packedGroup 6 0x154442048af915e12b44545095aaf607dc0fd8fd090bb217484a5699808e1032b4bc38302c95986b30929b08664aaab4ac1a104815a4e21890acacc310e421f9294ac8f591c1479660ad23495c84981f123c55a3e2eb865cad1b2c7c2568b12854b134c152568bad162d6c1438b56ad170a341408b6ead1315342a58b16ad0f1dc47a65067826a419ab42d33f080e1d842ec82e2ad0742440f29216ad0317342e882deacff07840fd9242acfb173c206567b8a9e152c6f84df38db21b746f956799752377c0528b08acef46ec94782f5244d59d65608ad304fe2c22b39c5510a9a152c5db4e95809a3a52b38d04d211a03b484f516f873645ba83fc38d05123c4242ec85d2ce2078c0fc907eace3217484381df21454f6e2d293daacdf1924327840eacdb59b484281d720e959b60f681e123a959ae0528b40acd3102c00885bcaccf599c44c827f1125599e14682871259528e2d485b70cb951362eb94a2854b0a94a2648e38b42238ab32ce7b0169598e2a785510a9a2efab30ca990512591ab2fc54f0a9a2c72b2ec00d001603426e6c4b11b9940be1cd902eacb7153c2a8854b179d027e04f840eacb31e6c7a65657a54e4ad421c90aeacab175420350138baa404ab22c36706ba0b9260fd645183d594e76e802c870b0e0c1c0838516d1594603691f3807e02228ebc7a502f541de05380a316910b3e01f9534858f0b3c163506fa0ee47cc8eb81dd03ea41ba8f9d07703fa079c83751d7a0e607a48e85077a0ee475c0ec81f120dd475e91481db214541de8f991d703ca41da90dd21b2ca207740fa9084aca341d40f491d4a437480c85a81db24853e4e2ec86c89d2b0e6c023804b1f2506c61cd81b10b9a090474a836f02920b9284ad0952426486c0fe907ca12b594484a81e7211959460f481e524b1593e152810f0205590e0528b5aac7f590cb1f4e078966381ab26c0e301ce42bab1fd63f18ee0a2c561524784a209349235643851e590a938c25324e1592e2d685a10d912fee0378067029d2a6e54d828f17f52a6e54d828315392fee1428bfaac93440c11291e2ac8f2fa41458a9cac8b0cdc1958c26983f30dc1978c1e9a2712cc2588d12a9af0ec4a6b541985c21a4481bd0372831590e1418289155959062ba84feac7f0a1413e8ab0ac7b565cb1dd3771f5d58e600b800b023d556e357955aac6f16e42d386cea80715a4a015635875e0eb4636550b82a20424a8595968203055c0808180ab9714ccae58028ac6715a4361873cac630424a749596ac5f1a9cab6562d853a57da130c30d04c158262ed86caaa2f5824a8b8d86ac131a94b044f558ad63d528c0d16d0e124602b12d5eb2c4a16f28a2c5d703750406080837a861f4564176914482030c3c080562ba8be06e42eb873aa72300ec9c85323801a4c8ab14c14d09b14ba6006800b01a51a5e97486970a8d589e19883351bed5896064802101a1588e1db8ee6855b0ab41bd46578cae1adc39d518f85720adc8c75621a96a541c39c561fa1e2412c0f49104ac3b0cfc1ed41018202586e34c82acac330a7417dc3b305f5585e2b49312a9770e242ab94baac2b05440a98b4eac2715a427754fba9f608aab08c5d30da156f6360947285670544ade82b302cd583e34e8738ac1b0efc14895e6ac17053438f50b183ba42c22bdc3b50af5546e0618ee6a34f0ee48d34f21a96a541c3698f21295e546ab04c6a31af9581ea5a95070e7558161cc95d9877a5762b01c29d2ad958061cc8ef4abff0dfc1c08c8eabf31b84afc55fd8dc2134428855fb8dc21b94a7b55f98dca552a9b8c5fd26e157de10283870ec557d61c58734abe716b49de55f1828e05c22c3c5870a8d57be3e18763056a08a29b2c01f00324d92af6c3a106f555b61c4956d2b2d57ae00f801901a157a618284f2aa2f1a9c73754c18762530212cc65f04b14c2e1c495972616545aaf3c34b07b5196e1d0865b2aa24bc2af2c6512aa21ceaaf1c29d0581503638f940d0e414cd6156801d001e02d22bdc57b26695786316869d0e694bae14e832525d5577e36a851696bb0e845ae55dda5da565aaedc6e90e3d57661a083da9deb15a477a556d821255b2aebc64f0e7157561d483af1b89574e6c2874f1b113d461f283e92a4e3d42ae8c01f002202ca32ac56d0ca9573eae78744820f0d8408355cf8cbe09e2ae6c6910de1572e3169512ab9315a439e55c787321cf232ac6550d6e1ce2161c1090d4e0b0aae2c5f30b792f665ee874f17b1570e35c8720a8071ae439c53238016035209cc3c502710ace15b82b32646089a9e2c04328064f12adec3872b79570634895390de13c5614e87a11e2956fe32f8682aa171e643ce87df0faa542a10dc21b0fbd56f63cc879f0fbe1f1c158c3590562089aaddc20b25ea56e612095b7808a3ce2adac2ab2b671abc9c6541584be5052ad8c03f037109769bb885484b309741ab8258aab31ba409a9558a80f12fca0355af8cf61c7aad6d4950a7a4d8aa8bc1092a2d569e2fa9306ab331af439055978712155c08481629f5f0ecc7d755898b421b2aac2c04d240d53a63ce87d5057d0bee091857d05f653a40bd52eb879e4bac16055838b9a1b2aabed57d1a920cc46cb557d864e0cac6aa5573814a1f42ab6d30b0585556e35e85bc8fa315741c887d11d0d554612282412a9f0114a2f5169803e) (ReplayFast.packedGroup 6 0x3ceca4086869e771ddc015971c894f150c2988f3b10de128433c84a69dcb1ddc0158ee52b0a5c72772c5310a7e3b9279dc3770a860d942988653094a19fc1224c0198021ddc0159721200530063bb802b1d5e10e47ff4777805600fc3bb8f392b0a3004b8d9002980300ac3bb9585007e3ce46008431203d3006b8d8fec8eef00ac2168c010eee5cc4750c605267d1dde7d691f300d63e240338f1323e630041b6837700ce01ac137824d0eee2b2414781df1a0e0d147e44c0186da47cc033806900d6006c015872d06ee1cac1b9819d18023c347c08f431d42400c2e8867f0b7a09bc7d385f1049a0c8480582f519ed3a868f9802b00d63e040f38ea0980347cc0358c011d423c0e0f38f889d4300ac21685310a7e5c6c7e6948526b63a82600cc010cfe407a600d1f306da019c29c8069030201ac015837706e614fc13797392e7617c42f783210a36053479b8fb91e063dd46008f3a9e6f0db41b983210a720604b9e8f3703be3cf2b9ed73d1dfe077c783573dae7a3de47cd8f9509fa0bc41288cf8ae7b30040ef8fd6ae773ec40a68f8d03be3f42b9cd1f300361cb4395819d0b7a174480f51f3885a47cab98cfe91ffe10bc808402b885a00acb985733ad7e06742ee86a1109f3e34355c1e11f6118162a1853100a65c0c252402b80565afcb998fed033a17743508f8d085a521499f95850c0a1aac81a460585a61812355c53f0d3a1e14168860583ca3f42015d733085a1104302973903fa07a401593311ef900ae1f384110e5a150c1bc85390a620674026886f0bba5614b8a933f290a08643509371055e17e423684d700563de47cd8f951dc218ec7cc884f0d1a1aaab9ccfe90e0214e41f3819d0a621cb42a183790bba5cde9b8902aae6b1be438286fd1f825c9c7fa4e9f83ce3a7ab99d72d087e10b4b98d6511d5d5cbe74b81e31d355cb680f96bf833a1744ae254a18cee52829fec4ab0c0201e49fe46a18e5a1cac1f396be8c6f212c350863685d71cac175572b88620b5ab93c72b0e525c9ab94d0090dfa402ab93c2d32c115286396837706da17e4a50826f0cd55716396872b07ce571237ac045046a1bd2b92c72d0a860de429c85311fee3f741f3937095b7013456d572383ce3e427c2c47b07e900ae7c28f7d1f0200ac7c85721a03e10e4757571f85de1ca43818d991b8e1d2c6e4571d9d5e3ffc2198fe89fb31c343808fd8ae373ffc2188fe8ae331c147e657158e5a1cac0ce83e50bba16f2b89c5e50bce3e022e0c5c30b823fd289bd485097a523288ec4c10ce6447405c912aa23b447426080b920a25c4c26080b92e2a44dab8bd1210862446ab8ac4c10172078c87b57138986130405c91372e1e07bc8745711844243a2b87c06b23e544de33b9102a23b130405c86730cee447489b910503d243c2b86c00b081144de0fd84c10ce602e488e81e121f1448e2ec96e4a23b130405c86730cde19dc261933109c65c3489a90cf220a448c07181ed03ee43ac888933f1e8a447489b84330e6250fc588570d83f6440ab85c70f27415c2616886d2ae0f194c34354f9873e158ca7c554f85a6553a1b8c37106d60c5ab82c2ed13115c0e11a886ea70317b49c04039807206b2b80c35d06be1edc4338316abbb57741e756ff83b2420ab7ec43323f55bee29e852f09dd5be62c094d8adef157ca2084eeadeb5b043fe5079adea41e485281d921115bd6b7a81f103ca4762b7ad1f503b648aab79c56709dd5bc603581d0addf219c37493eaa0030e5480056eda16e1cc485d56eb9046162ab74c561277e1642b73c3990e755b962af92deadc70d2c0e256e18cca4ddc0bd56df85460ceca3956dd8ea22a5ab6dc64f28055b661cc9570ad4b069c900569d8be6108a549c5512d4a152c547969d0c9e500c54985492a261d64543465b84160a4c32d46458c8a51c2b6bc38902c552760e781cd0b425272b6ac1b3036a002c2d081d2a1030a5c840451f80be147aa09c3832825195e1d08656a12f0ecc84b4f1b86ea00a4316836304891efe1d887be9d3b519c74e4f11870e3c6a67ac38d1e210ed61da8cf4ada70ebc1d583a91a015b46b3096572d9f42a421d90b4a4e3491c8ab917f049e4592923d24724e24862b50c38d02c94fa609a93e8ab430d7418d409f9f66027c2305413871a5a82911c5fd0ded485e1a495a0a137067ca0942a5821e0a92848d09103b6485a41ec83d2446078484d483d83ee20f2b66c5770af215d463356cb8bb2103ab64c5770af22aaaa7fc0c329fd5b1e6768d5b16d55b1682e80e301be039c82756c381de03b482156c1802a002c05956bf8c0216f2b5dd6bb24d54c8699096b7ad6e418c07490cca027127480956bd862a1442b26c1f503b648f210ac2150c554a06b2696bb01de418a84ed09b0862427293ed27d08664a0280bd0171eb13a5674a8408ad7759348bb56b9acc25a4e8549693216959feb3f90b503c64212214c5a108515ade06f80e320a15ad61408cb0ad670a1c1468c84ad630a241478ac0ad5f007400780b6ad5b075c0f69082ad2b0674b4a546387360904a318244ad5715bc3a056a9912609f444c56a789b20b1c7d88e9b2af307a47ba5095a12a55e2b52c54f0aa22a52b51c54f0aa22ec2b50c391195d5a7e25884b31755533605a81af299a39eab48d66d2d215a762a8854d15155a6e21f9296aaf7))))) (q (q (q (ReplayFast.packedGroup 6 0x1fdc988936f108a12ea2e0c2650bf619aa25dc6f900561cac2f5938109f612eca688fd8897717ac0f486f900a2170c2f2802f082200acb9384bb27f61fd475d44bb8e0e3c7a20ac05100be00cc002802f180200ac2eb8237082a12e47d880ed09763c5c2718f8c897701440178c01005614c4394853f03c2077c7598fd126b63cf42e3903509ee3cbc1fa84db0ff638e471b88130e9212ea25cc5e50b863a2a20ac02f180208dc2eb8005082a17ac25c81e90d5512e62f584b903c6170475945eb8df23e34383870d1f325c9c7bc45c18df200ac0f181df1fa24d6c79e9035094e3cbc9e1903889733ec47ba8e9b03ce1c1c7cf935b1f75017e02f80e11021105639587291f7e28943a38a1e882727c45128a1f0c2a1d1c50d4005805e30040288411082600ac396872b0a621ca429f819d082a12642eb865d046e086400284b929ee27dc504845b08ee3b4c0fc8ed71e7a4d6c27b8ec51de6136c51544b980a212640178c01046e1cb439485d70cba0864002802b097211dc76981f903f6078c76b8e891d9e3cf49ad803f0bfe3b1477981b91dee0abc3b344b9805e3004208802b08ae380a002cee91f6203b40024415805e1a04209c02b0e5a1cac394819d0ba217ac01587290c1a182c7088e130e8e383a028c02b0e5a1cac394819d0b823fb42e880511fde19b47f984b90b7a17c4306941d1fed014679a8ff30bd200bc20985c11fda17447f08c0100561cb4395819d096e3cc423c885b1db6201c0479385082a3df402880630bea4c1c79f812d01a53cd6209862d0b823fb42e8872d06ee1cac1b2819d0bde16f400981b723de17047f685d109c63df44358fa303c2077c80b4f318b823fb42e8802f1fc23004015872d0e56067425b84791db621ac7d18f310bc217bc2fa8ff31efa186c9e54f318e5a1cac785c7290bd716f425cca3f13ee291430a8747147112de7018a091e61104e2e08fed0ba200bc7f0802b033a3c2c2098803102612e425b8fa310d63b6a209c05f0e5a1cac9c2841508264f547be85e10bd613ec7f9937d1fee27dc30a86ee8973039c396872b0e52204c9f984b91e6a3fcc2f785bd1f8328fc415c749148917060178fe1180200ac2f2882b1e163e144018807102621242e08fa3046e3fbca1e86f92e6a3fdc25b8edb10d6176c7fa870b1f8251448f98ea303d23df225bc47901c212da11bc72d0e52175c11b865ca8a300ac777935b1fde3fd4383943c8b8300ac0fc81fb03c63f047518f7d26b601ac9d885c11fee5cd4304482b8c0600bc20894511f8207f40f38ea31efa00fc22b882aa8a3180c017841100564fec751845b03d23df403893b109c63fdc7f9941d8e86384a9fdc03f25bb019c77e50179f8205347514f8580be50727a1d02309323b8a798c60d0b79171e2e185c720693c4e30a84569dcb00cc7c24ec588ea11dc79884991d89210e30a92dc8eef176c3bb451b8bb6524c16994c90da10b3e75a81fb1f6900be015802f10860b3c7728fcd20561c2c0fe81e703f23abc7c48fad0bfe19f4a1c940b2046409480b8f12859f0b3c80f8f4310864fec422931100563fa47e690290bb6524c795803707ea146c0fc8fac8a37150c29c85310a7e19f428d53fb8bca00ac81485db0eee1be430453c39fda47cc7c693c105ad47ce39585ff06121bc281fc5c10bca201c42487f4908700bc167901f205617949e190291fd2407c0158843207e3cac8f98eaea7871c44b9351f385a252bc0f481fb1f123eb414993faa07f3fa4015935b2052210c81dc14b1e55210e2e182d7262221143fac7070c1100be2f582cf0056407c7f485c3005e3d243fa88071092514a017cfe9059e407c421903b1d5e00bc2e1802b03d207ec81f8f891f5a0fd49aa867d0cee4c442d09023204a211479d8f58a07f150c29c85310a7e07a40fd8f891f5a4d5433e85a10a37408c435851a908717ac167841100563fa480f8fcd2e32170c0f386091f12210c9b787f51e9251440fe970f1d5d40ee7f485c30bd600ac9ad90290dfa1824422884326224dbcb9587f51e5604fc7a445199e323fbc02f85c30a313f2675a867d1d353d0e2e18fe89e7b0124a3c4f3b8df21bf43bb90289e6f3f4c0fe8eb49dcb0b3c80f44a78e021bec81a42cf894e0b3c2e8802b0cfe3b9430a87771f5a3fa48148f371e5651ec0fb8fcc9e6f0b5c3fb936f0fea3d240f081f71f124f0c7e64ee5894e185429f867f059e104439585392056217c7d681e11f111dde395872929265324364451b88f63b8a253c2cf0a3619fc33c807d094e17d42f8860b0eee3ed4ab38fbd1dca5c9c7dd47778be217d40f081f71f223e6c7bc8ee52e4e3e62253c5d100561cb4395836506da1ca40ce85bd0c2e129c4fd8a012b6e0d241ed874b138d146e2e88673059e00ac396872b0e52067433f8fb90cf240ec0f081f71f2a3f5c2fa88590b7a40fc39889fa894f174439683770e560d940ce85bd0cf2004c12281b6859f3abc2e884110e5a0ddc39583650a720db41b9853f007e115433982cf011201a4b878279019219fc2f8860b0a360c840a683db1e6e3dd47de971f1f3d00ae216802b0eee129c99f971c9dcb1d0c39486fb0e62182c74244a78eee00ac21684a7290a5c72600c5430a62128424c849e894f129c6008049023a3ce2253cc010ba210b477286170bde129c24c931b046a) (ReplayFast.packedGroup 6 0x3bc7de40519f4e07847c040338006177402685310a7e3a92017cf3d09e5001603e837706f20db484a81fb2d4d000e35580052d7e000c03e93fd00a1001600186ab2d7e00142e3884e800b001435596bf000601442558c01005e3fb47c68475006607947e8851b206a1ca43988b1c80671aacb5f800300a212ac60080e501d63c5c37a8ee8805f000c0f48f88800b000c03e86ab2d7e014425584610d565afc0018051095630040028237205a07a49988f90800b001435596bf000606747d88fb503d2175c3508f74800b1aacb5f83e7000601442558c010e5606740fd81e1205a3e34017860129ed000e02884ab18020014015872d0e56067400185d12d7e3f74019900508ea12da019c0052d7e3f742e8805109563004015872d0e561ca40ce84990cda3b7c8038477082616f42f8860d125e402a001c051095600140018ea7200600fc0a58edf1dfa0014019900500d63e04b8982d08297052c01f80510956300411a95311df90b4602880051fba00ac992931103ce21147e2943d0a361c1c804414b800a0144801803300bf12ac3454033800a3f742e18051095630040158499046e00bc76f8fa7043200cc23b93250ff64c443bf88451de23c3402f84e3200e178c30481f91f8a146c9ff972880bf078c7c040038006017c0a5902307ce01442558c010e5a1cac0ce85d7046e1a842de85f91f72078c7ca414b80a212ac600819d02963fbc2eb82370d423e8c0f18f7c8297178c028802b0b86052c304884526224c942a185390a6214fc7a1414b8df21ddc1f3872d0a860de429c8531033a408c81485d70dfa5cda02fc00307ce01442558c010e5a0ddc395836d033a40b47f684990bae08dc77486a10b7a3ec423b8f8d0bf203b48188271049e2b1a001c0031d5e407c7f4806d00be052c43a90248297017c0368601264e052c167cfad03f23f320a5c5390a7e0c1c4ba405f80be3e540a681e71fad017e02884750b7e3e242f381e7033a1cac39683e70bf216f42ed80510056017c9b59311108a1824383902880bf00dc81d8fcc80073abc7f4805f0bb6407c29f853109de014423a83dd0bc616fc30d84ab180200ac394902900060fc45058e370fee4c443ae88450d3e50f2001c47507ba178c2df861b0056136c795814b1f9a1c2c7ac8845262218dc001942c80bf407c01f80510cbe18b425581b7290600fc0db82190b7e0144002802b033a017cb928edb2e6a11e47ac88470c75017e01f81b7043214e41f3819d0a621cb42a1837926e2178c2df8051005611d431d885110964cf44229325287a3cec77b4051800a404402f8051059e12ec80142cfad7e3a9c22a86730b82401a028c05f20220b3c002802b0e5a1cac29887290a7e06741688fdd20060f742e285d107e651ec28d8f2509ee402416b84db0fee105402885bc882b17842f785f10bea401c8058f810c361a340cb875c87e700147e2867f03ee3e9a168d72d00bf0b44808851f0c0600141f9805f200e3f140fc85ea80bf017c75c867721290fce355805f1d7219dc74d83f308291aae0028ffe8a3f001428f8ffe8bd719dc7d3451f85a2404428f90250cee0fcc2e3c1fb2af1147e16890110a3e19dc0fe8fd68a3f01f4253c60321290b46808851f05a2171c75781fd1f990b4616885c70bc60b3c2df802b094e211498885eb0a360fcc3698ea31d763b9416b8e890d563a3a369c51b26220b3c2df802b03d23df47cc8ee505ae3b3c79186ab846a5c2228dc72b0e52146a2f5ce9b07e655e2253c2cf0b7e00ac30486f92e4e129c3838ebb208207a48f98f98894f1be4b938603094d0b462e385e3059e16fc002802b1fba3e9c75385eb05a24c4442281e90c123e0437c91f32e4e5ca2168c02b1dca3b7c11a954f0da6402416882d71e4917ae0fe8fc48b8f001402f8ffe8b8300fc32f802b06ee0db4b8795351f023c3413c82531a290fce29c853f07e5147e80882cf0c0618b413d95be859f001401582cf1fba40142eb867d1f4e19e4801851f1d4e00fc0dc82af03f2078c7e28f8127fe4d6c168900b20121d9c792451f8cf2400c33e851983f63e9a167c19d2d7e0b3c81685d70cfa1a847d88f8d03c212ee02f8eb2896b4cc4a5042cf859e19f481142cf833a12d435085d72662112c16744b5882a3dd40f4805f1f9110560f181fb1d2e017e2259650805f1cb4394968e800b0014017901080a31cc4529400580561cb4395819d000a01442e885ef1e150146028805f08ea11dc20a902d09323ba220ac415000a014402f84770e5a1cac39485c1096a12642eb8ed309763afc9be8fc10a3d12d6002841500a2017c23b85c10bca11d40158fb5059e07e40f18fd31f2214649ff935b25921bf481e441580a2017c23a8477005e30040158237205a3bb443586f50bb63c6481e903f1f09017e0028051005e3004015805f082a126411b8ee9096a3afc2e0c02f0822138c25d80450b823dd40fd92dd1d2d1706022802f082207a40f192dd1d3512ee76981e31d9d105602f800500a200bc600841100561cb434585c1082a12d425d86f51d9e07a49fd8e8889773bfc0f481e71d1a053478344b58b8617947c28e2f1006201c4098849096a1d3430444158e5240b4774886b0bb640d43988e2c80bf00bc20a868b00be407a25cc6f9094e1c0cb938fd080bf1cb400285c100a2017c01593250972)) (q (ReplayFast.packedGroup 6 0xe43fa88a88f4b1e942c5490f947e1d4c51c48f5868e0f6a46fca09096222d243ac3b72a35216e0be80c312e1214e454893b13e2243c7ae896890a3000c9f0484f8c9e53f2425c5570d4e4b9a423c3a10ca21cea422c3a129a520ae1d583ce9027069c14491dc90232d747a843e98ada0fa2401c013004215bc1d194fd0ca202dcaf847fbab2e207427047f58c2a3eca385c70b24fa428a3e5c7ef1e010fae012801307ca0fac08f86b92c251dfe9bb95968eef15a43b5c6512a251d9e3288f628ebb0e8c0b8433986724f92393c56d20d11c761cf82e08e17427421c843f24f11bf614e83290db60bea37ac6d9065e06fc91746d3a3d6476c0f0907a8d5713f48e446a18ad213c234fc2a306721a361de83168cb71854345463d91be27c4054893a8c7705340e24639905618de2278a348c0b030c14296228b8f1b047d445b98aee15e4495444f831e113c0c889d2889f171c26185b90c2a18142b194e7089e0fa431b89010e9e23d231bc6370e9e28e231bca7512be24ac512833705120eb467a46058c0a29d43aa8a7a8c0b1d2c3a78a7087d30fa41f2951e889f158c39483e907d6113a2f5c01b00264e3c01645e785224c322dcc5b90b8f00e44fb45c18b021442227c157089d16e61f383e50986115a28fc08920dd146e368872086f30de493445198b02144a27bc74913cd12ee1df93728973158c25bc5810b21113e2c18546807300e4216801b0026022220ac1df2475104e2189260843f087c896403987ce0f9420a80392cc219fc20984b703da113a25bc41507ca0f9c01c96610b4e16bc33f84131ff65c7400d801327c212dc21981e1246d12de1f281e12461113e01c83e707ca5bf48fe441380720f9c1f280c9a4c210cc9344039807210b42d785a7096d00e6064872f082a169c012801307ca0fcc854844f0cf219fc33994fd1d5242dc84990b90372047c2e2861b20ea41ac110863910a61dac01c81eb057a428438a90ba87e71ae420940c987e6032451a44b78c2e113a064c82b0191129e0e9906e819303244f38415089e19fc849828f1189032620a842d0b6a16bc2d385b9089e19fc84984a7019223141458958894f10542278679216e0f948548a1f08f641440098021031a02d2227c3e707ca5a4a209c3e507d6584a1f9c3e507ce5c74209841507d20fac1f9441587ce0f9420a90a9215a10bc857441587ce0f9420a8437087a4a5220ac3e707ca4a5c21992a688270f9c1f28ffb1d550fce2c7858d0a8d0fc619d906685a70a4ca2c42cf814a52fa064c617002603243298eab1d5e424c1f89075059e3ce4842958b05a6077c85042d387ca42a4169947b217613d483596ed09b6294a1f8c3e7215a3abc7558653034a07acb3690a103a2525c0e9830926aa216432d90bd20da145cb7684fd14bd0de693a84fd23650b5e992843b288d0b3e0cf85bd0192004c9f0423789962504a6c405189e253942794033885e4f043e5402f8ac6571a002c5fd1051000e0028003202100ae37285108007000c2608032800700bc001958500a21b041698fcd2e2a00ac11b8033805e000cac282d31f9a00cc99f42378e520fe411b87030e1a40ac2f8901e846f386402fce210e92387a028c0032b0a00bc1698fcd290a00ce228844f1d5e07f480f402f80061774298853f005e3cf42798032805f000c0178033a8fa5212017c0032b0a0d941b99472800b000c028800500be408c02982ce800b00cc00280030bba14c429f935b005d052e22394248067000ca46805f006621ba028c00500060144229901e80a3017c001886f267e00ce3299022800b017c001814b05ae001401996bf2e66014c816403380065c54802900300a617d4028400585ae000c0a5805f000a40140298518800b08dc25580030066067400185dd0d42180c00282d78006052c02f85dd033a3ad4753805306f108de0a580030bba067411b82d71d4e0de6b5f86a12e5e3aca16bc2370296000c16b97331f4e07dc7e242d7894e08de0a5805f000617740ce8053200a3f4cb5f86a12e4640b20a5c05f00065c540a580531d6a08dc7e98f3703ca40b42fa8f90846f000c25580338c0a00cca46414b89561cb400183e50e5617740a5937d2e2a17d4344414b80be000cb8a802b029608dc16b8fb51f6212642f78ed30e4e3ee216bc02b00065c540a582370822017c255886f05ae17bc816865308be4cfa16bc05f03c23e447ca84990e4e3b3a11bc37706da3a6c74b8eb30bde09c475c824f0c1a3452002c0052b09052e30180032b0a0014b97405f8c5a052c02f80030c5a052c25597150bde1a1a0a5c14b0956000c2ee802b0e5a1cac0ce8ea12e06181411b84531d1211e425b4237800621bc14982d709561814a468ea12e2a0db41b9803308be08dc2ff863d1ff108de25580030c5a5c5411b85f70d010c1e28986f2846f000c2558605291a00ccb8195850e3a0c1c7158479046d0c1e7ec84b920710b5e00184ab0c0a5234750814b0bba067435084471d2e00cc74f8eb2829718b425580032e2a56142ee886f07ca1cb42a183790a7214c40ce807d02963a84b818605052e1834a46845f00661a849b8871d046e11e40758b1b05a32c7c3a78afc846f3ba476781e71dad052e25580032e2a052cb5f85f90d09052e0019715005614e429f805f0be2183430585111c1e2c347058e130dae) (q (ReplayFast.packedGroup 6 0x191251ac5cd263128b606b90c6945757bcafa4a258af253fa50fc0a319ae54ca505c4c90b164f5c27040598ac616042c894030d725b94a6594d900960162504c39f0e791fee2ab81090ff528062f886990b7927ee17882ed244127de8db82ef235127c64d98a27145a244c472963d132527b60438085004d279e2d5833d054616b42d088ca93c717dc989861f10b52766039842493a7187c2fc85bc939b185438b410b8cca042c74349c786e61ca41b2800305ba1b424d5c581282100ae2c084cb0055263e2bc91d70b15261e0239013081e17643a049818c42024c2354013802659a24afc013205d2566009937a92a7004cb1949478026556a49dc0132bf124ae00995fa924b004c99640cd8026033248bc01326f1243e00993669203004c74e48fb80263c2246fc0131f7d237600994f69197004c7ce48c580263d7a45ac0131efd044600981109153004caa348a7802654f2445c0132a95220600993888d87004c361485b80264d7a2dec0130b79009e009802690a74ce42d5846a90870cf49a44811808651fa401c04108110c1e0018f0310063d5a175c5390a7e0bac183480383e607747bc47f5aa6a017231ecc8d170a02a46b346398bea4e0a31bc00303de078c7a745b983de075c7c645b580063a4c1108eb48b4f075c0f68e9689ef000c7ba8f5303b63a6a227c5f10ddd0fce2d086ee87cf1ca4ae5837a87cb0dbc1b082dc85af01344379459240d0b1e0d3822a836f06dc6ef87591c8d06de3a687511bb500e601c81b7224a11d488d41b788f211ec94b4039a56e44b423b929c80430ceca2e4013889e28d400987511489004e0098021125618dc00989e31412200c3fa4021802627b40db8021007106de31b80131022282201cc01311ba27642ab844f146a278c50483e70aee162c41a879b2b2e274cac5898e8043113c51a801309ee0fcc4f1401b8b860b5a009c01b052e0e5401081b7031a1944b6c801312a60d14a668038802706dcb6c801b0ca2063414b83950b4e004cac581b9272906de0c88fc1146900e68a683da8037006c0c88a3514721d34522401b832228d40c682c707320d2c0c483e50956204499b80390b72214c30a85a7003609ec00981b7116a216c48b402583b207cc8ac401b8036009400980212136169c0db83e991020fa40f581ef03ae48a21f4c3e903b2222a163c191146a06241f282c7052a00e42dc8639118a27ec25f88a6858f0f940c681890036549c0098021058e12fc04480d3264222a2163c2c70b6a169c32e8683007218e430a89fa87d7054c39283bb206505160a2851687cb0fac4218191146a0f94b6c890e87d700e40c88a3507ca5b6450543e5832228d41f283eb07ca004c01080b7031a18f21f2c191031a210c4658a350026008405d8a390e9a0f9489248cb8322237c51a48af86ee271a2f5d2012d5a4242163c2c70c6d16be0f681d703de421a22dd1d123ba078483943e9a426077492c43e5944a240405288ca84ef09dc3f242c7858e0f9447d87511276278a163c8af07d216bc14a85eb08b60f9447d85a700260084394818d073202d499b82c706960d143a681bb128e4802457c3e50e9228fa453c981143e25647ae89248c7b00e431e9124858f0a541df85a700260e541059337047e0b1c0dc445b87ca23ec1f4874d07d6210c51c43eb915e12c425989f087cf229c25889cc87cb0fa451288fb0026008446583eb0ce2116c1f3815d014a02d41f243e7831a24021f2c3e911f60fac3368a25119612c41f383e5223e4464893843108ae280222dca25119612c40098021141227b4328895f016e0a34053910087d70fa451288cb096223ec009802108b628244f194fd1d52500c48080b513560fac52c80a50212435a22dc3e9144a232c25888fb002600840c68901016a029422d895f052e4c344c3910088b70f9447d83e9144a12c488c91290c6a29eca89856914b20fbc500845b12730a2c880445b87ce006c00983e50cea3bf422d433987260ce247dc6770cde19cc1f488fb141253f44f18ea9280628244f183eb0b12169c0098021098a02d445389e70372090c4fb88dd139a27644c78939014a042414590d293ef1d44512890114b226ac0528109066243524f3c14d1f6516be2da85af0cd5278e4f389ed0e9a278a4f3c7510eb229d2453c8a70ea2232a47dc5b50b5e19ac47d866f2a2615a41cc96e7266e0d2c1a2963691f719bc1f485b50b5e19ac47d8749144a169c009802113ce0e541cb8393017606dc4af8901135618d405481a721d9279e4fb89a513cd23ee2d785b50cd627dc4f3867707d2231447d89a586964cda47dca1f0b4e004c0108395072e0e4c05d81b712b223ec4d280a914370a2c0d390e2930f232c142898687d30fa425f866f1456286c5044a2ba9fa204250dd6d914350fa61f489f713ce210c1f48a1b8072282e4fd87491401282627b8a7b0eae27b227bc75109ed27de3a6875314f5279e53a874914e1274e46e89391e9a27324e3c003048112ee14884ba91eb0e4c47a4217842e0ab24d0d6eb2b2d25d6091850290070e8cab8880292e3162c4b4c80d106d254e1d088470ca2585cb1b49479342069c4a94941a5b63eba49dc3e707ca00e478989c6925f19fc837485b92e2251c06183b7040a3d7442d8ee714121eac04087cf13ee095425f81db240124ae01c89c69153) (ReplayFast.packedGroup 6 0x8c4ce8a7312f20a74afb87a707aa3ae41cb813b14b6048c36e9097235e09348db43978ace0db41b584cb29961604246401387820ef41df83a700260e5c2d383d51d7116d64de86a51311169e2db85b1098219ac343445b923e1a94483439794ee29b42d384c10e9a3ae2009c45b0b721b4c34e85b70b6216a42dd8013299628ec2dd85b10de20e5c31a92c90b6a29cc4de86dd14b5116e369855f08b516e6369869d0b720fe4b7d82208b7316e4261845b9d720f5422d45b98b7616c437885a7072e18d496485b514e626f436e8a5b0e9212dc75c45b58d4a269c36c8988872f0e5c4c845a794ee29b44d18921138225f4392838702a615fc14e86d9040a1fa444489950e89088625f8ff0805b0644110802d07aa298427bc74714d100b6016822103221ca453b8a6d0e9a299222dca770e9a29b21eac7530e9229ca138c747134d08861ea802d0e52020c760802d08b6067c0ce82210c5a053427b85a70b6a07847a74221805a0f5422d82210e2609c4394819d0c6e29dc4d187430b7118de01683d50106116c110871304e2067431b89a7034e3d4c14588c68c6f06743a48743133616e60d38f690cda3db222dc02d06ca0f6a1eac02d06ca1e3a138c19f033a3ef47b781d71f3508860cf819d04423ec47a981dd1ee908860cf819d0c6e16e47b2402d8022068400c81a3003e08841cc8e2106f600a4016862d0e7e02ea110c221034200640d183d50e11088622d822114962554764827112a1292e0cf819d07d109c63a981911299088622d8a4b04e2067c0ce822107d10e5e3528a1684430e5c1c995d104423b2630a801100320222384c37b02aa574401642218b5216ec0ce86cb1d923b6c76f82210e12439276fc62d033a1c249d54edb833a089411191dd0e131cc43848a6c9d933b24112822323d53b268778221220d116e1388a4b07260f54764845b0b5216ec365819f033a359c3464ec987aa0e4c041845b1d832554757c94d0e92256a22dc3970022007c75780b308b53abe0cf819d044a088c764445b833e0674527822108b6077c8704a4f833e0674878904b03b6438a525c1a103463aec1bd46d38da629b44d186a7149d265e0cf819d2d211b4e52589970d462672138c02925ee3b04138468d8da63abc90f81db213109c61c983d5113a09c40ce88930282069c34688a1064e47c2138c39307aa22740ce819f07d2068483c866d04e2224c44c81a704fa3b26838845b03ca473a762c45b211a076c9094a4b8d4a1aa45254ec180524bdc760818918013afe0cf819d240243d488690dd1d7e435a760c01100323b04a518ec50cf212fc044819f033a1362762cec1072e004400f80b3033e067476283d51d923b4e87190f103b243f2764c19f033a17ac075908d20e2076483e4ec587aa528c008801901120e5c00f80b3072616a42dd8147031256b436896e30022007c0598019033a034c9b28ec51c3e3b24900918f24a93b26a0f80e1231e43f2762c011003e02cc863918117093b060cf819d23ce48741ea81d924b53afe15b97049d77004400c801f02aa02cc0164eb994c2266c3528a649d670f041cc92f69d5f07b40eb908a9d4f102c2784775872a00440d0819d003e0a5c3ba96949d4b16042af84cb25be1c4428a40838322020c751ca3b1482273a17dc6dd05f529063a58a409d43130c982468d833e068c3464e9f84a631ea74ec3ad075e249a74dc29d26153a5e2af85908107063c0414a058022007ca7389f1aae202da4f4d4e712ca238646780a711c126b625e85909287130c2c840838316244c4ea818b0106242c4a189ad11192756008801f01662d748b449ad935a539c44949ad875a259483f88aa9287264c0c580831216004400f94e70166259447283ad13aa26b4780894293ab1fbc3cd956f140926b61d6837f03420674a7783a1047e1ae413d83cf0fde1e6cacb8a2692cb158c78284c10c9e53ca485c191139d049609291fc8107264c04181910662242a159d4030cf2570a041c2b31326539c041415f9d820adc764408393e206440cf81a11d2e27a42bf83bb02be236449a89ad0712028c041879925b621fc74c8855234e0bc405f95cf12c9057e19289b281070c8c00889d502be041404149e993d20c944e14e978022007c05989f10646158c0cf801903460c5c18c81411d2e1c3c39c86790cf6034c52f4e9786463a324f8c1910662228a159c9931d2e06444e78019003e034c2b1835d26263bd41d3832313260dfca738e9b13e20f0c4728a27148222c44a1896f0aae1c94051820505653a6e2d8819f0b7609ecb3383c304e61bdc336871e93ab275419288d72b2e26da4eac8d92b2e275274bc19f064613e40c88e9393660c944e744f9826a13e2747c6b925bd020e2b194030d7213d439084f301065102746c19f033a41ba745c74913353a260d1819d137a54244c4476785261d9a710c1550e520e8c97b4e1f920e030c4b04d6792a224c435289549a2b1d3c4ad4c8d86ba0c5a600c28b051e0a1449a892d077e4d925c2c8f101462542586c3252c3129ee297862a94eb0c94b014a718be64f2252fd05d2d8a5b0c83080e92195296605380a516d5294e05a9152948b02545874a3f812a2cd2066c27528ce033205ac015001602d23f9c12306521b6c1d987f28b8f171c99f921683930a8c0e44a3985460cec17046458426)))) (q (q (ReplayFast.packedGroup 6 0x254467a8965142d00b6a7389d511fa256c0c58e9d12ca00b204fd4e713aa020c2b18729262655c446992f7074e027c0c58c01119a0f0c46b874f11fa28844ad833720fd235eaf58979123e2e1406190c6919b539c04f818b18022334191832b066e0cc474448cd93aa539c04f9571119a053446ac8e50ec6293a466d4e713aa43f43b189e8813f062c04f41d789aa52ca04fc563262619f433d80830796539c39e957113aa16c42d480190b76067400f809f0d9e12dc2c888cd0a6a1d8c069932703ae3a3402e88d512a2069c4ce48d5866e443a0ebc5a9002205340a4845f1d4d027e2b193130cfa19ecab880830b62004400c8023003e1facb3788d5029a027c99c96d103ae27e246ac19f0346067416e814720dd234e29d8ebb0cfa1642467d62907d1233646c88f10e9e23f2460c66f0cfa09ca041d4f9010522660ab87291d65224651280c30edd22261a195588fe7067c0d183431d611fa6a8885908fb70ccc19689888f1f091c33e823e8ec7028c052893c8e1313243fd46f58cd61a02369ca41147508760a887ed0fde1f7c3cd821d2d4118de09194648b731d4447e45a78ea2231a22dc56d2bad0e5e1468d148437160478241d78e9e27f205dc56f0eb900b667a8a208027004c01683bf07823004b544013805a004c0eb835d034606741a382df05ba04f405d819f04e21c3c1f441d78176004c01683bf077a0d742d885bb0346067437881d712b6260c22d821b068a04f416e421b833e0d1413841d780260d142dd802d077a16c437880bb00260efc1ae81a3033a0b740eb821a84e309c41cb89f723610e5e17a89fb242509c692e89fb236d086e0cf819d043625e40df91cf2442484c17881f1235204fc83e421b8db20cbc92e41d7805a16ec1de85b10de202ec1df819f03ae09f437a895083af067c0ce89790db20cbc91781d723f1034653683d514c102ee009802d077a24cc1de89c3055e0d7405d86f9068e3a244e08749032226e205dc3bd077e258c13e80d1077a16ec2d886f1138606748f689bd033a1d1c05d87010e86270479691e50cda47a2068c3bd077e258c13e819f24320ef41df896304fa0d740d1819d03b607641e882dd028e4232009c02d077e0ef42d485bb033a004c068872f04361b2c13889331312258c13e81a723d509c601683bf072e269c138895a872f16a42dd80d10e5e086c365802d077a16c43788013077e06741cb892d12c225e40d386d924210e5e2d485bb0e5e1b2c0cf81bf243e493c13e86d912a1086e06880831d5e169c01683bf043609c44d3421b81a2020c01683bf072e169c04180d104363a2a2d3c08301a200b41de89c30e9226e222dc281118d0e5e3a4897681a300b41e080d1077e24144818907040a0e1c1de8909074e0a744938725112206440c6891b119a05443d0953281a300b41df83bd01a2269c4ad89c304e3260c10dc19f033a09f40df81a7239d034601683bf0032007c1e080d102a60ef41d3821b04e206440c685a701760e5c8d388bd0e9a22ea1cbc29d0e4a1e9cafb839684e3054c10d802d077e006400f83c101a20ef4008818d0166169c13889331142116c46b45a78022007c0598931113a235422dc2810186537a138c72502a600b41d3829d04e21e9c8d388c11126580422d88b684e300b41de83a70b4e57dcb008270843700b41df801f0e4a0ef41d3801100460674496897d12c2258c44c8387053a16e4b00818d12e6047c46980b31df2028c084821a8b730efc4bc874d0b6b06444bb45a793822554b1689a2817726f43a689b8802700b41df83bd07820e9c05d801312aa29dc4d18921138225f41028725070e054c14e87630f4e469c4604013802600b41df83bd074e1c8c2d381530b6a269c4ad89c313060e2c102829d0ec61e9c51288c68b6b1d2400945a7802600b41e08749124d004e05d8013010600b41df83bd07820e9c4a68a69123626e44bb899b14ca081414e838b02a61c943ef87990b4e063447645a79f4a22ea05dc01301061a7401683bf077a0f041d3835d2c021cf4794856d0176253453489b912ee266c4769615148e2844392829d040a0e1c3d094bc81771a740098f290022007c016835d0e7a15b405d80232c02047c1df83bd07820e9c13885a7134e270c4938983144223f452a8387053a054c10294bd015204243cc8ec30fbd169e0118011023e15dc2d3890712c226447ae889c8b4f1c941c385a7122224644848905119a52f414e820528ad169e1c3872502a6169c4748973136e28341028f148b4f054c1c38725033a169c4b189b111ae0814a5e80a902121e64a6190d08b4f054c1c38725033a0a7422d88d312d6565c08480a904371e64868821b21a5116e14e8153070e1c9410295f70fbe1e9c3cc91a72b2e2232138c02d077e0f044ad8931120624b44a488cf2b2e1e6496d91a71125004e34e8013005e09c44ad839792a21d344a64271802600b41de83bf07820e9c138899d14e6247c4de89790e4a054c14e95f70f4e469c45e42718d3a00bc1ae82710e7a15a43a689a70d4e2952138c69d13361a9cae48a4680271a7401683bf077a0f041d38d670da6004ca51827114ee29b44d18921138225f4392829d02a657dc3ed874d0fe63ae41cb8a5c84e3004c1de83bf0782116c352827088b7116c0a985b50e461b4c2dd85b10de21a741d3819f0032) (ReplayFast.packedGroup 6 0x16d6008893a8b63004449545a9802223522d3c01111b1150e00888fa8a3f004446e44f78022232a1f3c01111890f5e00888b48223004408843d5802222a21cbc011114d0c1e008888a8347004441441a180221b0a0cfc01110b5067600885bc804f004401340d5a7a61cf205bc35f0e6e1a6a041c04d1dc1008e110853d2929004e0d38f10802302dc06a80110fe6004c01180830a3d035600880b70fe6004c01185a7114502de05b8ea281a31e0c0f081ed229102de0088013031a1dd204fc581264d0156a9280552496076c85f405583ea07748444033873e1b3a016c1a71b85007e198907e803302a4a4c8f4c8023004401686d28023004414a89ce802300b43698011052e273a008c5b70b6216a40cf85bb11620a641ec83d307ae00440aa818525ee58941cb8eff11da076478340118022007c059829907ae0f4c1ec88b1005a16dc2d885a9033e00642dd81a3033a02dc97b81570a8a3a4402a9625034202240a385b501a207149a786d10066088404f40b78532004400f80b307a60f5c1ea802d07b20f9c45885b70b62067c00c854301aa19ac05b867b0cfe129404f8ecf11ca076476b40b7860e02dc7c682531e2d0f56298853325ed034606883d509ed16d60c8829887cf25f44c187490b6906864be895511ee248405180c31d7905c62af8942816f23c47eb81d91f2900b6394819f033a05c444e802d0ac602dc97b8e9100aa4c4a05bc023113a02dc451802d010622f419b856302e2067c0ce83a729ce2814ab89313112622ac33d907f20de57c444640b78e521d72016c89d0342068c1f3889d0e52218497b802d016d22760b880230022067400f83d707420e7c1d188a3112602cc44e888d0662069c87280a9115625942d3c5a7117500b61e3802d053105c60b8818f02e20f640c180b682e305c401183d90a3f228c45e874f118d05c601183d9114609ec0b84247878e21320b8c023111a0e0c19183430692228444e89d50752091c1e788930fde41fc3cd88ab2b2e5b6c45b40b7816e064c0a4856f074605c41d18011003e14944f840b7833e004400c819d032625cca7e80b70cf6147a05bc3a3033e00440ce801f0a4a1854ab8906f016e051c05d49738046228c45d8759117925be437804909e925ae5019533198d258e3a88b3e92c34facb5e495b8ada1d0230fc6890c3e1a2a4acc1af12b12146035803f0bb62142185c31106160dea154c2a92a2925462ee8f3c929b019c25449498dc60aac18d493d8a6e14d49b19115292924d62c8814925a124ce2b486b92806192431f873d0e2e0d7c305938d0b7924c630895988917024c2459358925b0a4c97a492787465aaa492c5cd0b961ce248fc0fb05e2049a48dc6c1038a171a46bc37f11ad05be0b793c491ab0cf446a42218ace088248cc72b138d18de1d986369097042442547ff80061ffa489c003286d12de2af84b69223068c50044f9868613e2487c5691d1d08261ca82089217157ca6549098b9a5c2a44dc3691135241e0019448892312444c049058ba256c2457c365115d240e3238fd491fb112ca0048f180063db2476c0031df523960018eca91c30e34a85449b8762126a46cc7292afd033e1d880ce91970f0c46548d787524baa1cec39d20a923561e18924869f595474a41b18b9606c2158c34f0561234e1a495bc919b0d0caed489b86ee243a44cc2ab0d3504a61548129273d1fce1d087f2909b1ca4af647f38ca25a523b3c3a10ecd16e61928cf4872f25bc0618912848f06840ce83a10ca2091a0b5c0a51121008e011802d874206840ce8651048e53f44ea40238022007c01180b3016e05acab84023805a008c518415f829213c2011c5b9072e008c2b685a90b76057c25584b313e655c4327839f07461ce4251899311ca1a741fc86cf144e1fcc53a89b282bf16e4469815f0046213c472415f8b720a341cb815f2a66028c3cf878b109a0a6407c807d149d213614680a32a661e7c3c580f900fa55ec05f819f03420f1c13c826f0cee21322dcc15f139d0e5e016815f03260e8cab8802282bf5b640114033abd6067476a8ebd02be387a011c729072e00cc011839911320f4c97b85332a2619f414a95eb1135008e0118033072e00b446b819311aa027c2dc88cd139116e614c83c704f6067c0d0854d0962213433b8279017e21042dc88d8909b067c0ce904f109a480246bc3970066067c0ce88ec804700cc1cb827b005a067c00880190046067400f8095129a28544cd80a711ae2384476c0bb029241bc474c67b29f923864ee88ed1e9a1e7c3e38387034e0cc4113835719e9235e0d081a307320f9e1e983e691ab24d4469c75112b523363a88a208fb715e47ae47638712280a019c397028e02ec04f814d028e1d8c0a0872900660e643aec3d32b964bda019c19f002200640d1819d05324e7c3ae90f321ca0774888867b0cfe165425491131d7e442c01991088ebb3a4c4c5832b13110e5e00983970eba051c0a687db0176027a3edc19f033a3b4a3b1c1a3033a4fb23aec013072e1d742b788d48ebb004c1cb87630eba23523b1c149132d0e5e147828b126900b60c7802d1215027e3b188e0805b020c0cf81a3013e0d741cf802d06460e5c18c8317010616c42dd81350ddd0e5e3ed89bd064a2672016c08329ce00b4146839712a100b6a7389d5010600b43a783af11e2)) (q (ReplayFast.packedGroup 6 0x1e744068819090a133c31681091d5226a2413c8ff0ea21d5c167855107ba0f8453c856928065b6c422862d144625740548f4d111e1e7a40dc6e50dc206723f3c62126251ebe14e83292c5d15ae107820d29651006200802688ff185438f85b526c111f62e986ce815b12fc05642cf88fa0b3c3a4847e899f0f741f1854b09bd11fe23e82cf0aee239c267856b0e9a06344ed89e513c22294427850113960524258847e8ad70b3c3a8847c859f11f416788e68a030f543728206859f0b3c0c689df0ad61404167818d13be0e8c3d74501859e06344ef8183123a15fc0a9872507ba0f8c1f08a490e96299c794869d109e140441347af859e1d3c77a8a628ad71d2c533447d859e29ac3d78a3711ce1ebc486875908fa15ac53c89eb29fa3ca40c296d90ed618b44948a2312ba054c2bc88c90a9a0f741f183e10962029c23f87e710c63f9a23ec75911ce1ebc48683dd07c60f8453c89eb14ae53f4794854b2db218b434e8a2309ba206c40688fb08f9243648687570ea606344f0490d859e298c0c6875513bd1ebe26788e70f5e29e41678a6b031a1d5c4f548b38af250d451247af8f5e53f43278a228f5f11b416783dd07c60f84a7e952b1e520f5431689210a021a7452b84dd1036203423e8a6b095612b4517952f13fd133e47388ff099e281c26788b30aea1ebc258854d08fe045c49083dd07c60f842c58fe71fc6482a23fc54d07ba0f8423f80ba8f5f28f40c688ff124e15d43d787230eae272c25883e307c2060c2c5890d1066054c3f249338daa24ae1a58f6a8f5f0b3c2a785591425140616785011492154c50945018a96153450744cf909e23fc2ba84cf031a140451e892702a60f841f1854f0e461f8c41a818d0eae162c25584b3015a2712280c501031a1ebc47f44cf91fe133c280818d0f5f060c3ab890c8a03060c49144cf91fe28f40a985750e46153c28083df0242048c36a84cf0eae06344eb892b1319133e0a983e107c61c8c2a785290f5e06343ab88a5135e2894267492b8e460f741f183e10aaa1aa441348d587ba0f8c1f0854b11a9230e46187491191249e3ab88a492430e8c2b789870176012c431840f0baa249a48ac45325551c7619e871c88ff026c4b8847e91ff0b3c51948fb89622322267c02112cd0f7e1f183df099d0b3e0c882cf13a123e60c489288a030f8c1ef850091ef5b0421242cf94861d3c16748f38b024eea46ec6ad07cd110e02380d8859f28dc22182cf0ac21304782853711ba193cb6d865511e62592167c2cf140d23ceb4c849e91e3108c21285a10016102a167c18f059d23b6205890a859f110c4fa88b3059e239a472c55f0b2214d435c94032dee52c427948dd94861d2c51e48db8bfa0b9a267c4cf29210b3e25782ce91b3168c23544298812101c005842891ab518426f48cb8802550245fc5630b21227e3cd93e68887110c0c58914904318b43404501899e2084280488f901a1212167c3dd07c255bc2ad82ce8887290c4658443097a281a221c8cb140e227c44784430afe1c940a983e307c22d7445f89450aae505c77c489f8886227c5ae85630b22160429b8535031e28a41fc949526c6051cb609536913f110c4658563141e06444e5874f14321ae449a81c4911f110c2b185910a6e232c2bf872502a60f8c1f088ad2ae2193c1d1839f2812223c44f88b92b2e155ca0b48cb8886232c2bf872502a60f8c1f088d50ab61f943cc94e71e9a225246ac18f111d232e2bf87250886054c1f183e129ce251445f855b282e54b2463c57f0e8923162b089ac888728f422188bf831e239a221c443145e22cc2c0855d0e46054c1f183e11e0a281c6ad87990fca15fc52148bd85da48da412c4670221110e412857d02a6063c0c888bf0f36110c463855d118a1d2c45e48c7918623e44f2956f0aae0e0c50e8a51097a24f478244438f360f741f183df07c21f8c39183531ffa3f9c46188f902ca110c223900f01d63ab245fc57d07c60f7c3d388211f5e140427f81210daa26d445f818f147a157446348bf947a0d0c0c7815307c60f8439185290f461c7c45f814f020a1994463c8c50e9623fa45fc08707ba0f7c2298595252920962be815307c60f7c1f088c714de1c8c41289bf11aa1e9c410850109fe048436a88cb0a521e8c0c788bf11e653fc6ad86651d0e25ec50c81050136008425e95ad133e565c52648cb919629ba46aca6f0e46054c26788cb8aba063c47948258afa0f8c1ef81230a0220943d78fae918f232c3a3874f118d232e53c81910eaa27aa463c19113c923160c7819111b522f60c788fe904f531c41348b187264dfa1a8c35111621d5c3ac87511d0922c61a888b11bfa1d3470048bb8eaa28fa45bc095160522d604a8b3691631d243a98dfe9157381c720471d85461c72454c20b05265542453c3b1037e0a1412a44cf87c20f8c3f140ad87f2159c08b8d27004650bc26784cd060e02b43ba88a38c1a1182450c615097e118244ecc850ea231da449d5171b0a39b43548e7e84d709ac04794d4911b194c2f348418ab62102445ca451ac12186108809890b7216c85081db23e1216e0ec81e520e920a68ea81f1244d1fce0248f388f070d9c97c4011802224ca3bac01113d91d7600889d28da700444f146c38022279a002c01100091a5e00895c48b7b004434b45bb8022254a2dbc011128d) (q (ReplayFast.packedGroup 6 0x30c68349c99b1a39d4acb8be0938f463426d9260938b4ce44e1d639029d27066e88b9b2b2e35324dfc12f0b0a4ecc46d8512848f082c12346d18da21c5a4decddb014a2e924cecadf133a2cba4dcc6930a2126de1928e9a936b358c5d981091c2d26264c480af004d26ce22f84590b9e103a4d8c20f048926be0a1871e935b0cc41958ad49353427c91281e124a9269e99f85cf20dd25a64b48c5e9347268c6ab8dfd0d5237ba4d1d3a91ab21a8c6a944f9a7d24cc427c499f8a5a516a4cecb3b0d522b8a32cc62b0339191e32c8647033926264c4802693370a3c1428d108593000c1644999813208bc234881a932f0ebc1dac3b9076926562598e12932712cc2588e08932312c4717498d89a214524c5d58528be13ba4c4c8812845261e25984b11c0526162598dcc8d37134434d49638266258a496c651125925ee2a5897a930711ac2d985ab0de126061058293047d25fe2588dd492fb152c2a68c4692f7153471c4979896238aa4bbcb550e9a2d424b9c4cb0ace3b424b8cc3b0e9230e24b4c6a90d4630624b1c12b004d255e4ab8b3d0ea62cfa4abc7490e9a2cea4a3c94718e21d4c63949478e921d346374945928a1d5c4b1494596121d2458349298e9237a200ec8e7059e0e643288847121a007449693372a9e1d9a486c29704e30ef4b0e401d92ae239c167876b0ad221045ae8953164624a400e890d12d1007659188e716ba25144208957125225c437982cf108e0a5c3288399068a45bc1ed8369048a02d4b3281cd003a04ec4a3827112e6369a4a3c74d128d25ce1388cf902d6308a4b8ce3d18ce34ec4b7c28502d525a66d38d691c761ebc718490d896224342c585771cfa39ac6df87af1b05255e4738847059e0a5c32883992b16579c1b49550928b0624167492997a61d345eb490d906a1e6c3b189571b0521060c682ce8b0f12442c34825a24a49ac06f9176859f239c41282cf1082378c4b88e5a9083158c32787390982539c32a96db0d5a2594b748047081a4d8430a868107ce0a62167c8e7104a539c591894512de2c8c473882529ce25a405c8de3059e396c71394e719962f0c67a8971064621044868615038a570c38f86b711f2103c9ba80870bfa117a486c56329f22394486862d0e721adc2038038921b382c6b989731c952106a7c956f0f3e1e2ca73890d0ac612ac261911d108203e405f892912ee1ce498994030d6e0d741b0840704f209d4433867f2cc20cc46af49778cfa440a4b9c4af297125c63a78e5692df062c4124969831e20924b3c3a11de920964128e5491530e8432888a9108d25765b291a69227244c13948259bc61d4472d44818a9a0fbc2c5896909010886a03822100465b0441240cda5e21d9c1d0864f125a0114066945e92af1d346c0495581f6002609387950011254e2a8854d177125161478944929717fc37b4947850a34e24a2c28b195124ee1c4816482d712c40b548e79cb224ec0c888e6928702d49c548e791ce378a49fc6532ab924ee72a87491cb51d96148834522b9167e3b2859e913f091444f91a6926f1a74b714929a8aa314a493d4ff12474ddca99491dab56356a486c90d014e02945b1490d9982028c5dc42018c06080247fc103004d0b3e1d783ad18cd042e167810a80130b3c0044769859e1da22cfc2cf0b3d20fe167883e8ecb0b3c3b2475f859e1d7a36cc6d91b61227e44f87a691670a5c4594555864608221f1c39507c5118e2aa86a92be90f1e23184a484af130c32d40cd878e055c329839b04160a4c12b82d322b622bc05883e729ea033247dd2d71d0d1dbe3b7885491f3115c2fe900c91cf1d2c72d48d5853a535a464c6cd24e5208632f8820918703e412880f291730a5c47a48b38ca64d82456cbf105023012452c56f0ed522560d388d68e3b0a5caf345299e9a042414e81a7064e53a2267c36126d912160d994b512dd0f8e14b95d887c3176420343df8e361c7c34386ad0c160e5a167c3df059e28da1efc8ff0e9a290a1eec6130d150b3e1ef83dd099e29e439182cf11fe15440a883e307c20d2c464852912ba3e9424287988a530b3c47f855102a20f8c1f08189041224a44598984899f0f7447f83df059e0f8c1f087492a8614a43d387a30696230ca998957031208244918a2512fd121626787e487bb0f7cb0083dd0f461214294c2cf11fe15440a883e307c21c942bb852887bb0f7cb0082cf07ba5b645078f4d1296562c4cc876311710f76167959707ba26a475490690ada288c7a6865112b9133e2bc88f887bb0f7cb6c82cf11fe15441f083e30aee054439287e5102a550c41a83dd0b16137434e8847099e24fca9688ac899f23fc1678f4d096222521efc4cf059e23fc2a8815107c60f844f587250aee1d243f289e50f3222944ed88d513ae1c741ef86dd135d235616785692db621144e58f4d126d1c7616788ff0aa20f841f181510fca20543cc83dd11aa565c26e8105131a1a7438e48a5859e23fc2a883e107c605443f28799114a0b3c47f85510fd6243c4c681052dad22964eb9597104e263238cc5b70e321844ada819c911f0aac78e482785e63aa435d8349072e1b9438d44cf91fe1d5c51e882711fe1d44242c2cf07c6295c447895d090a288c2b6864f20d2133c39c488f859e0f8c423958b099f1a743fd89a8890b0b3c47f855107ba0f840548f4d0f3e) (ReplayFast.packedGroup 6 0x125e97489430eca179a11bcb7f0e9a2dea0eac8df03a9017e711805e83ab28a40ea80f3076a0e5411b84970ca612fc3458687089a114c25180b1015e24344b1896c892f075411b8a29076a0e5432984bf14be1a2c05880af0c1a24340e78963092e262426982a51e7240041208149110108de51481d501e60ed42f58653072a09c411b81410d161a1c2ce896c8bd728a40ea80f3076a0624329839504e225bc0c68b5d0bd612ac4a389870e9a1d4c4e889da948f159c20184f08bd71a2c34385ef0c2e173c2e685d1036240040a484f50d1a17ac2598e111aba383a522d16501ca424a4b6ca450a2d08de329896d072a09c45ae814d0282051c1ed90010a2e0d9c1b48a45048a1a0c24a8905046e50624b7c1cf29c617d434144498282051ca8a898883ab28a41da81d501e60e540c48271031a291c4b7876b0ca2211c840852d0a561a1c3068449149525be4a38a3d0e9a1d4c6a38be312de3922523c97901ae162426286890d0e193432886172cc6251c2fa8a4713b645548b1898703be05348b54a4bab9a14424edc74d0ea61e946a3498780be02044ed89869493029449d49f593ea3512523ca4301861d3469549f58e92350a4edc7491a86561c6e349879a8a561c6e447e78fce145a47ec9f51a55237e1da818901ad0f463a98e4683ab03cc1da8395145209c41e885ef0cda2914af9866b0ce6168c1078245048201144c3818d03aa237c2ca95a891bf25e40fb43d1876a0e54514827101e60f440a08a4511fa145a1e8c3b5072a28a413894e310ba0ed4514839504e203cc5198a4507a257cc1a2839504e206340a185170bf219ac28f820f2aae4cd412241d58bf6237c4ed81d4915f22bc1ca8feb07b523f647e85f9142d291697e85f7277928f673287491cc5013e09e8141009e258a519c029049228be3168edc94331a9c63046a189961a8220dc41b0be2145a506c52b277d22061b78103110125e64c8874d12f11056935841525052816268848c93c716949804987868a56da4b6c96d2ca2090a442c6ed06391f9e26886f08ae317f4ae6406980d201b4a6c436b89a20daa24bc41d00f5122e99894b706390aa6296852b133e52dc2894137826e0aa21b5c6eb113103ce1da83952c1a0ed41ca8a2901e628bc1ed83692b165792079ca29076a162451780f306d6184430a839507b60da433c8673098a400412289e305e656da1b5c3b514520e5451795d901e64b8430a83db06d20d9c1b585b10e1e400412295b705c2051c0fb84b3147a26521b5c0f30c2a28bc38d8a19076a28a41ca8a2f0312035caec80f325c2182c30a83db06d20d9c52f848b05e60a9473d851f2002524c0a7813313120daa245d5510ca60dae4c381f681e70ed41ca8a29145e0f6c1d3836d06d60da41b38a0503121c7c2d886e520021a2c34182450136122c24b88b301e6234c50640f38e3e16c4341865f0d1612ac36a85890ae25234285845d00fa1f9c2bb87490e8a22143c580f301f228cc520c0c31a5928ce1428a148fcf290c07987870f124b6c3cd87e71d0e399a24bc3b50b1228a41ca8a05145e062438f87210b6240042ed80d70d161a0c1ed8369048a122c04d865f008a1b541d3836d06d65764262882d015e125c4b1850b1466132c27894d9020a051c2b98a412d725a8a520ca3f1482290c3a4874511061e6c0b08bc89487316c0618d2e948359848314a3f9c2628f63a48e1094671c7c2d886830cbe1a2c25586d52cb64b845198285142a15e42c5883310fe1d146974a0d941a1a0c12282410cd601142d181b8947756e41224a0d8c8616c42db87169353424c92b81e5243107de4d4968303ee283251bca270e4128ce92b926d03ce4862518d0af224a03a49354a2f86960ed24e3c9c724e5191e3958647115d28a614b83b4944f115c513845e940f206c2db871a90b7480442d909f03b6489242dc1f12dfd20a6503885b1051289e02096ca9447480451181f303b248f2511d28503ba4892510c18907692876a3b85108bcf0a44105839529ba179a50cc1410b3a145a0a2c41b0e3e051422e4a178d12187c3354a15981a1d246054a1398861d2462047a58af21e94512451ba772146a508cd190e92345a507cd350e9234da506c1df2105281e42d9084940b06341da4a018a9e153469149fd93fa2bfa1dac3b515fe0ed44fec75116550ed64fe83b513ff379c3a68dea93fb0ed44fdc7590ea239924fac0c318ad27ce1c58389174d27b668787531a190ed62c489f30a4a064c4f98b5d13da27d42bb88450a5e14b4ac588a90cae194429293b32a921b5440d83b5041e18ac32f874511061e6c6ea8d510ec62e7a4fcc551134127de466861509f121de43b95f493eb27b46f549f393da24a64948dea93e337743a48dde93db16244f48525032627a442388450a5a1a74ac589670a4a1d44aa48d7b1796394c53a8db893d70cc44f3c3ad13cd27a63ab87511ccd279e1439015144927964118d5a939736546c883ef1b1d244e4e58c3085a7115c020845e835f0a4c105839b05a60904a318683016a06bc48949e38ca6240c341860b0339278634486870c16147a4efc28315a527762fe85f108bd0d3e20385d9069d276e05a824493af132c2888077277527561d783a918551f9e5aa8a2516fd169e3f385a693a730cc6079597168d27462a88be2939f15442a58ba09397)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1b061028a1e8cc72f8c6769533167d198637195b485370d2436088d32dbe1c6c39082a70c161bda062c57f0e4a0edc10283871e9a1e6496d887f0fbe3a6442a829b05420a7c090831b0daa1d14331866104a20312735c3ad0385396e0f491489cb30a740df8faf02464e72515c38b0e4621cc5154e558686053a713ce2720f6483c0f491da9c971f1cab14e3d86be478271dc00f001604ea713ce2703ba07d48454e27a49a076c8604e239c46389c0f981d92495389e90681e723b1388e94891f503ba48aa710ce211c46079c0fe90889c47492c0f290be9c434a4485281e92455387eb6790ae9c37012c2054e17a16e4afc0f492449c17069c5f94e09a6ea5b2a703cbf3034e305a701d2d9240138060a495e902bd32362e995230cb92f662f78616962317dc0ce484b97b22e8a363c569108918ce2b486c68b3f048c36e85028357363499c40c786be3232062c205070e2c446d388550c6606ac06380c50b3d20761c68b10878f155c40e884b0992026c40a83c70fc9370ea82825a8fc30f2cb1383371b0901261d1856f2a0201223dfc29d0e4a1efc3f087430fba535a0e1c3831b8507060e081c30b3d0b0e1c482c2903b52ec40e884a8337145c4cf875d2625046636a81210a05043e0878119004d06660cc819b0fbd37ce305851f147537be9bb94fe9bc70a3ca074dd18abe13ca443c8871f5d3736308864d0d15372e35487fa8d6b1ad41cb47cb858e0cc43e187ca9b1f363c21142fb853a0bea6e4c3972625370eacb8331274936fe36e8b0c915f082c1df8297072a1dac32888470a6622bcaa84d5f9abe1e9a6d8c69d1e21369e0548dc31e991d062ad96968d8f0e843a086c72aa136568b795509b1f27646c6c5f91b074cc4139410b81f6042a5decb1b1c6a331477c8bbc9b03562c6024c9995da028c64c4d73998e54b458e4d698e9231326b3cbc10e922efa6b1cc4b0e9a313a517ca2f173d253e25887a484fb09f44a74c05873e1aec754833d05463e0a53bcc050e9229da291c5231751221e3d688870af5357e3cd887315bd35767d78c969ab32a3c7a68ab89aaf084454c4d5386de0d841704d4386b20afa69dcab11e9a2a1a63ecc7d1e9a2dda69ccdf30dae3662693cf390485348ea0180110c9218fc1eb43198e3e0c6c18c860b2895293e356871692ff293c4bf4d219a4232c43ab8cec9a431d443a48cae897715dc6f5448787764b6c43f8e9910aa048405f84870976197c9f595df0e89345e14582c69a2b2aac3a88a9c99f32aac3a48aa8954f2aac3a68aa699d72fd43a68bf88bcf33ac2f38cb099d71d443a68cac99d34ccc3a4874d19d1335e3a88a8699972ac43a88ac099832be43a48af695330f0c9bf4a7d94fa02a454c4c5f950a029c5ac4a5b8cd2296a629c3af18e125c64b887510eae31ca623cba70e922ea2619ce650eb237aa611c74d18bd303e0d38bf4980b2f8c3a68bde98032a5c5ebc74915292f4e7a684ad2dd52f0e692874d1a4127d64fa87530e9a351a5c2cbc10e9a2ef25b2ccc90e9a33125abcb6b0fb62a5a597ce871e9a33b2588cf4d0152335a56fc3912dc23a1c082809b05c257841224a799b961d4c6e44a7797c21d4c5f147a182a21e84a964a73895a12c45594a6f89622ca2536c4ad1c2129ae25689f894d30ee4392962c94cf299cb314a658dd22992533d6012ce529961a08f6a94c7029cb354a618aee316a52ec7531ccd23d61cc86bb1d52562c47a834706ce3e0a52dc60d0d11296652c80a5014e2d5a52cd5531501295e52c8a9701522b02465c5691195282e5218b2a9327264cb464781806e4fba16ac57514150346068878085930b541644915888e2452458c3bd116127561d689d4925b0e8449648a9ab1622a200ec0f30039223e371888e946b1c3c51a46c387861b0a10ec38d0439282e2a58a0a943f0e3450f4a558aa2162a528c3ab075e2b4a527c751149b26445954a2f9e9a32924bfc97f15fd27ce2a8854d16e1202e68787491a211d9668686478e9a34422fdc29d28e9148e3a68ba4890715343c4878b101620dc24185230b15179e3ac8cea892f31dc0538d0488d35ad468843b58532297a10ac2f30d7e06720ddc469042901260dd8049008a02ea1c2c38513e64eba148d41302c903ce1da839501e60a441df83db03121d940c682710696125c32385fa892f0efc148820b092e454c00580b50bcd276e0148a2f1e3503ce1da80f30eee276a514cb130e922c424c4c9d1165503ce1da829701e60e541388989068a276c328958b12de28a4525c74d164d28a65698b3d15f20cbc7b849db81e627440798b2a93130ed41ca829704e226243b58847144257044ed83db0286267a510c395052e579c4edc3692bc926261da8395052e09c4079818d131227463a48b2893132b9c4c4832715f1262659f8af916662b9c74d8a96930f3ccc960496d91124b8246fc041081d17ae8cc81e723151676b4496012cbd075699f8f0f048103ce1da80f303aa167444685fb03124e2c03985ea8b3b0ed40ea829101e628cc510859d04120efc148820b072a121c25d866926aa09c49f5851705d64f7c70d46478bd601cc974938b0bcd17ae1048143072a0a441388765077e082c28b82eb269a17aa2fdc209077e0a441058395090e12ec2fd93550c8e1d94138915327d6145c00b85ebac3656941bd459d831a) (ReplayFast.packedGroup 6 0x318a5ded3eb03a617d422f4b2fa7d62cbc0e94131854604c45de810e94c315e45304bbfad02185a5dec15b1aad0b660e98272859b0b6416644dd886613725bbcd59162d2dd669d8afc8e7719f439d4b6d814a326227bc3e705460cf436184f7060e2d8e44d947096af12cc4f44aab96aa2aaca968bf896872f547d78b96901f4fac4074b2f8bfe145a4f4ce9d14a91d5e1f38756925327a449445a98d861afc35885a911360c1c1f39470893f159cb7996fb093e13341834b15886e4aaa569d2c3255613f48e14a79a17a41b427e90ac948b4a0452296ba94cb14b4a784953a38213f49534927a54613f48de47e78fce144a456c5a50b421bda406cc2b0e9230a2360c65f110d06de00e80f3036e11c424b88e7031a5b6459189532d9a1b04a7f87a725b61e6c419880d2a663384744874d196a337c35d96e2901b2d8c3ed8bb88d832fc45a688ad18ce1b043a6862d1d52319212dc74d16a903ce0db825b092e11c440680f3124e06345328a79157e1d245604a7981e615e4a7f87a70f3629e43a48cd094f3295c5978b5694cb203449383b70af21f6c6008f4d0f324b6c0be8b2b0e92202a51ec481162525ce3cc8f4d17ad249e079880d104e249c3a68ccf104e1f6c593492781e61534493894f1581249e3ed8b2a901b03cc406818d124e1d2462c492796aa31cc5558bf905023a32406c82718b61d3462b425b901a15e40db8471092e03cc12d8927031a598c1a38749163a2efca7f93771ae50d1e1a38bc0924f03cc2bc818d0fd6209c5c283470e9a2ef46f78b1a868f15e458f89271991096e06b8347031a03ccb6c8a3d12e6596c12d4a5d8e92234a51ec57914ee33a4493895693e329e43a687491b8d1d4e4f88a3c8937126c3a987491ce9126e73b874d1ce50d1eb6c898884b715e4a7f87ab0f9e030cb6c83b702a62b143d284ab13e228f41a3825b0e461d247098cd314ca0814140838f1b72126c8b6425badb23344708825b0c2a3dac32f85b50d0127c63a68a5c84b70a0412d480d836e125c4064945a8e20672406c80d188a1c9c62c874918b5203662296d9128d1d5e34386890bcf182c18341b7859e20342388497036e179c413897101e625143ed8d208bcf209c2f387570ea239222f3c82713e106de569880d08e206dc07985e70fb62c52569c49715a61d643a88c7095a7125c563cc370e9a30ea406c80d0ea21d5c9fb8e66958b12cc3d2480da7ee24a2405c0c316511f8e308871688e333c44058349092e20341c987e32b160f8c14b88b901e600740c6836706d20e9cb66829b08e22b143a48c0d1a022dfc7d781231abd2b166058d4719fe167c69a47e38fc61d246974aad8e922dfa3f1cb431a5a2db40c685791d521aecb008727104e301431696e318120eec55687e318ed2ab62bc87e3155a2b1c5698ac48fc715442bc8d13131e295441a879b2a661f8c0918c7496db06345be9591104e30145bf8b7516ee2db41dd859e9687302c5f28c0d2b223aa435d96010e4e15dc5a1862d18062ffc05484812dc62ff263bcad12c022b2a5bacb7d2c022dd2406c80d0eae341a604cc851a6e349468c8ad3815212062568480901b125c2c4880d032527b673e8ac2901b202cac88d2c901734ac3a9880a8217016c08581629017125c323880b101a34b2486c74d1a6d20360c6857907261facb6c84711786243456784b10b1620cc41a92db0f362032486c4710af21d345bf8ad30962162c41a879b1e9a3214486801d1a020ecc0918637131e346c2588aca901b2dec486801d1f5e33f2405cc090e9a30323f1cc7d1a39191e3238d451a19191e3ac864688e315442a58b7486a71e6c23d847102ca0d4c3f14765867604d4376831d0c02145a2b6ce7f1015148e4898ac2892f148c2b68497031233ba24bc1891a221d9424b87492b16343a24bc7650692344456189ed1a0a31dc24b818316de1d247a68d0f0f3e1aec75487eb101a18b468481c52ac2340a4f6c18913da3a5468849eda7ee27b25bdcb7b2a66320274ec8232a653a5639387491a1d3a4e2d695889d2332543a68c9099132e243a68b8c8a47148c2b681891aa1311e05280a3191121761f4883110b9287e30993cc87bb12fc1ee48b18c4e22c2291c56d0a4606244ff4523831215b42918a1f2b1624a250fcaff1252329475482050502287a291c189188e060c2914c478692060c5438c470d761c9c3f58ea9038a2e745d0958b17365a14b4f8b5b01725a2c1f780a721fe19f488c4e8f8db636e2746c6350d813a2e14086c09d1312cc2c54a1f8c5a287a73fc7510eae351a6a2c7511a8939ee106942293f715dc595456d8ada27ea469ccd12a662f222b6c9e90ada234cac5875115cd234e2b689e9003a562c73d875111a539ee2a8857516ba1d446b884b12dd655ba2b6c56d1cf639f63a88ad29cf715b44f48add03065b741e587271d5218b43a88ccb00322c7a2b6c9e90ada33c40c18e7b0ea22dfa73dc3cb104e0b3c2ba86bb06920f2c39381c50fd63aa4689862d0ea222746928d191a6e028c24048d383062e322b6c9e90ada1d446bd47df8962162a2b6c3cb0692060c35d875120d21fac754856d0c5a234c41382cf0aea2f445e087df038a12c405384811765234e0c190690ada3aa431687eb0ea21aec1a482870796209c16785750d821f7e6648cdd038a12c452b84811975)) (q (ReplayFast.packedGroup 6 0x64b6c80c51a26538496d88330f4e1e6c1db815314ba2f8c5b5854f050208141168a2b176618b411040c580365b6400c8551018a08ce1ca82970e3a22cc3298369048a026c49d87990f364b6c41a8a25142608b62ba8e88818b5b6400c80c50e9208b4b6c8cd0845b15d40cc8e8b0c5a08845ab8c40818b0064669857503323a2c316822116ae310a00dd6d9003229dc4fa801b0312251a00dca250f4e1e6cacb849b0aa20abc51287a70f361234562805e8033006c0c180c51312006c0c489ed0b1239a45498cd702a20e241168e752b2e04243cc879d0f36206441a80190e4a1d442bb8afd04660b3c00e8889199625cc13bc205298108ce26482770b1500664c4801b018a062466b89ed0b1239a458f8b0914a20064167801d1112332cb3a85b912e5006658f8cd7045a39d4acb879b106a1e7440c8109152615d426487090b16137c34e8475108e0064665422d99ae0e240a885891cd2259ca018d23199618b44b9820500321c943a894c10f322dd200ccb1f00322c22062c9890b12213cb6c95710c9e116c5ae8cd71cd227b41be94030d3a332c73a8709040a0b3c062888912e50316acb879902a229d463a94c08037262439482af0b1239ec0628e691a2a1be44f6847902aa0f54a9583a329fa149449085e10b5a16842d5860b2d1218b466582050b3a0f244b9801b059e140463b96af04660ab200dc387048e3ebc0918a2f0f4e263c392901d1fce1f0cb3a801b045916761a1852987ae1c7a256ca3d163d11e69a880c5831a2a8c5648e7b14962624b0080c5164600744448479151a1c941db8153071212b4acb879915de53041028ab6895b2bc455c85fb16ed11e658f8a9716662b042948af8818b0edc4c48a4b2c0239ecb648937018a11e42568a8f0b3e2a12256d6011c6229acb1e8a6d15d511e65458aed2c7a2c5a062d6c91cf6292c4c49601126e13ec1a581530b3a0e6415783e32c0a02e413d9607156a03145478a7f1502069c2c584ab095a2a244958615146e1b9c37190e913de0e5c23c8e22818b0f8c1de834b0b3a031455c89a10d9629b66ab96e2818b054c10280c5032a29b255acab515162c5c1c38205034e1c24acb869d0f3e5b9c3e3931c926f2c7c54b8b3314d61c2449b8b129497292c5954e7b93125b644fe4cd799ae2a5a73acb010ea22cca4b9caf90ea22ba2455c9930e9222aa38cca9318021e644b9893a840f19042a182070e3139ce30a83f911f23daa4b9cc290e922c744b98abe9cd72cc43a48b329017202c5684dc3a2f2450427e91728fe7289406183b71b8514d629585352b0a1fcc2784e59840a1e82718cacb1a0a2bc2712c1a7157126862ba89a0945f054c5174dcbace61e926dccfaf1b69369e1c48a0303323656acb8cbe9abf08140d38a6c8e3b0e5438e4d5d8146286a5bdc79b16f535666188ca50fb637526abc69d0e112db65b68c5e9a8f0a4c9814d45a5b61fb46a1c37f066255da615c717296a233a50fc5a1097e287a46ac32711a929be5378e2c90570dfc198882a984f0dfc9694a47a48648c421f90848f0b30ac3a68c268eaf291c3c286af0ead327e5fc874917ed327664e8749193d04364b1810d004d007e144801f034e0d5c5364d3ba9d25b5a69cc29d19dd14a61c3852899ab565c49d8cd5015238c205bc535016d2e565a88d0517292d4e5a98d05172d34d61af95a09a0b0c9c6824c0f981e1d340d38bf89a3b1c8cafb4d19840a29b2689cb550e922d4a688cb990e922e5a682c3b71cb1340e0d38b4099e7256c3a48cf297a715445e94935926a37fc36d8d9c92370d2448d4cfd8992372a679cb69034e2e2a5adcb5b034e2e024adc95b16d5265e32793608c6739ac71243b1932e34441d88d9c89db13b472a460f8ca218ca0a2c60f028904c619d813099e3152c7444cef871258c2670c3ad003d337e1b78d9494db0e346d3493589f634e2234d6b308d1169e29b85a691cb5b6c472464b8abe24d21eec64b07b9091e1d68a6c81e713ec079415782ae091a65ac47119e506de15781b6996702bc73d4c93874257922d3c52f0b4d035639580d494e72da43b18c928d9729cc55a84b3196512361fc96d71276041404d86cb1f42174c24646cb9f42525426686ca995352b43904a81870e2c8c54b8a81151613240d3872508e5317e62f8b90843f087cb2482232e21087e902821f24dd2ef691881e725351f960388bbc88e7081441988350fca1f0c114847304f9326605f865f2989325619a81a705163c4263ec8350fa62e320a2c6e5028931de0a480ba98eb1c945844b8d870e069c5c64c679a86089a632c117121d2e3619395e2820f0d740834a6d87760edc6884a2f853a3f6c7d7495b834e2e32409c331102523463a88e3881ff047c0ac80fe9157162453688ab163918769a388d08b0b28bc6ea448daabe4ca2097c4cb0b0a04bc28993bb0bfa055c3948fb708ca068497296f3137e123430e835d12b5311656084b1199130de54b84b1178130a652b8b1e95cf565c5738ef91929208e411893a9847069c13e4c0d86562e62604c89b0c5530161979574980756440c948f59d521aec390867b11e9248e601965a8333248ca70410b90e221ec96d877102f64b6c391815302fa066408547b78f6e1c7a601c18d2cf52ff652b8cc897e335746544be587260d1499b4bd794c641dc5f64bd59846) (q (ReplayFast.packedGroup 6 0x15b40a9845b2db61a7469b8a750e1209dc68042d58036341c016c153005a006c16a8d21109e54ac00c83470ea225ec62281830f4a2fe216ac019005a054c1a3875105aa213c79494fd07aa1adc31f860b06b6060c62d435b870e1f6c4f383250b3a36ba16ac02d00360b541a38019070e27aa1a3c019005a006c0be884f0306356216ac18312e10ad616a82ce805b00b43a8801b194a006c15a802d0ea22e7a15ac20500320a041c3802d07721d4439285512a5a028c74587a10f3e18b414e87c7044e0ad40a9801b02fa500c6f08d930e1209da016c02d19a509de44482ce805b2f2c10283870032006c23485512a5a028c016425b9732256c46b42378b1620ec3b9882a82fb006c494415380360316619875113fd006e15780c502a6006c3bb88a5108e007434e8a21046e1c244868d328037063413b80c5031258040a9801b01720e6400c82af2c0e05f452c8b7318f6286c3b1879f0f1612c413d80f9034e096a0bec9f318f234945b88d1b17fe028c2bb83bb1276069c50d81090f32434496d814702fa411c072825a84ef054c13b801b1786296400c84b1017203141cc82af2c0e0a2c0d38a1b2402096c33f83d901f243ac87287890e1a2dea13bcc850e9a320212dc3d92402439433f81fd21d5054e0628399003600641578153052e1ddc3b588a5108e324c2a4869d06d20f6c00e8575052e0d2c0c4827104ee12c4b758763172a1e9412d4277970a1c2471a874d1c71054e0c6801b017209dc53380c507320abcb03801903120d2c239815317ae0d1c6818b45064e43921a3c285071224ec3cc879f0f161f1c23c84b10fb203e46af8be7010223544998bea82a711cc13b834b018a580400d8019144a030c3d3879b068e0d6c0a987db16b20a140df832729d50d6e3b1849a868f006451287a70af211cc13b834b018a58041cc82af2c0e006c13d835b12da137c0a984b110ea01f4497885a82a7054c1a38b5f14d22e4226fca250f4e1e6c0b5849baa663652239c277018a062400d80b914ce58041cc82af2c0e0f2c00c9605111209ecb66835b17ae126c9848b491682340c5a68b4b0e4a12c41c38ec7099211cc2c5449b871224ec3cf879b0f8e20d43ef847998462fb21adca6706b611e42588dca88f3289496d88330f521db41a38b5f176e2ee43f98cf10992372c3a18bab2c8212ac30a96e30822289a1adca250f4e1e6c6d38cd484ef063400d80b9018a0e64157960700320d6c0c4827717ae303c14290e284ef0a1413b435b8032006c0628399055e581c13d8277031209ec1ec835a84ef09dc5c287db16ce1d345b54277944a1e9c3cd855102d624ec1a3874d0c3908ce11982770a9a2e121adc0b917ae303c872833516a2312c68c8bf484ef08cc4a78b84846706640b58cc50e9a0d1a062c18d0466006c4fa80190312285423c80c5003a0f8c1ad8faf064e1e9c17d879b0ec63492062c23308f227d400d834b1402006415780b9018a069ca9680a304ee1e7447387d511120d6c5c683270d3a32a4872435b99fe1d246804277846603140d38019003628044fa82af2a5a028c3cd8835045a2844b7194b521d108ce0c4801b003208cc13b8297003a0f8c1a5818d06b6203414281bf064e484c0e6950f1ff202d417e435b944a1e9c3cd835b0e922d4c3b18d051b590d6e51287a70f363414b318d11149236ba13bc18d0032006c1ad828104ee239c05c8233069622244b6849b101a2f5c0df832721e5126e0a98a250fb61e9c1a3874914d236b21adcc9f055e28943d3879b055a1d245398cc6855b28943d3879b2d8e0d1a13bd663070e081413b8d1317ae00b4a96427783321f6c6b34233928e28943d3879b046633a4a99818d14ed08ce1ca8297003a09c468289f0818b32143a48c82803706340c4801b2db200641a580c511ce00741198a1508f20ab46974233911200641198d131a22054c1db8a25053a1e9c13b874914d22da213bcbe31a3a2daa119c889003205442a8838904660d6c3928749091a1e6496d8a25101a09dc5fb448daa5a565c66d435b871215440a884050f324b6c5128bf9101a31cc102835a880b54b4acb8cdc84670e242a88889003208cc3928749077210144068bf7053a3962202c7490aa2006451287a70f3654b46684233871215440a8888904662fe4555880d18e608143cc835b8e465302119c4cb0ace0e242a88151111200642bc83b7144a1e9c3d6879b2a5a24ecb6b8663193a026c0828723053a527c278835b1976101410184b301ae508c4b1814f00fa1812062d6d9018a08cc23ccaad16f908ceb6c80c5003600642a884790466283c4d0870909661a74b718a1088f3154400d96d900320e5414b871d1166194c1b48a11048a08b404d882284675b640628a1500360d2c00c8233055b1d2464195330f324b6c52088548467154464295330f321e6c96d88351f5e08b46808a11040e0882062c01b2db20064062965b0466344ca7087a725b620cc11682ad11662ec43a48bb2855b21cc0a996d9055a1d245b48bb105021fcc534892b0c2a12fc32f8d110a861a02156cbe316d62f445d9846305021fcc30a84bf104108ceb6c965b046615d4156874908f22fdc630870916ae1a74b718c4088f30664a70877f19b50ab6156819918e633f463142ad99ba33f467640c580365b640628d13055a0f8c6828d10855b) (ReplayFast.packedGroup 6 0x3cc4a38345036e0ef4151859705be051c35f831907ae509c3968593059a189c34084ab068d00760c6801d00be04645b5874916d1017e055898907960e4c00c8345266e03cc067829b124611c451292db106606dc13b805f052e033c1f180ab00320e4c1a2933701e605f4455892b2dc61ac4ace405f8156033c14b83e3131200641c98345266e11c451292db106606dc1e580f30536248c11687ab0f9e030c459865300be09dc2558687050a06fc12c4119931200640558393068a4cdc2388a2525b620cc0db83cb01e6033c14d8923045a00743d4876d02a624ac36a8119193a048c7ad8cdd0e92336a08cc0ab019e262400c8393068a4cdc2388a2525b620cc0db83cb01e60a6c491822d003a054cb7186bf0c2a24acaec859d04f605ac0bc84bf023105e651287a70f360ab43a48d7282331cb42a186811d6e22c2067c01d131200640558393068a4cdc2388a250f521f743d587cf0f4e21cc3cd80c3076e03cc0db857919d20a5c19c83db0de627c40c6836706d2048c53b855115be0a140df8c05019e1b74742401d931200640558393068a4cdc2388a250f561f3c06183b701e606dc1408205033209540de818d14ee0a6c00e8119114e344208cc3bd0d3e046442140ab803235ec00c87491af101d600c8adc8037152c5bf87a516a9006600c801b02f222a403a80ab046e329215acccb04b61d445fe425bac86328a11bc75119a502ae00c801b00ea05e411b88a903060ad4a7e862d1e521ab434e884f2a5624841ea856f02aa1ca42c4897f14c20b5417b87511c5e394c12d84812d5e02ac70942f7803601d40bc823700320abc4548183109e25fca7e8f290d5a1a74a95892107aa01242b781550e5216246f0825b2d5e02ac26296a485ab3ca434e884f2a56026c053825b11a2375a15ac8a92d9254ac73a884f29fa18b479486ad0d3a24841ea856f02aa1ca42c4897f04b6026cb578aff0ea212b4055c1450155096e05d8c77020a140415a423780ea0b543a88b9f04b60b542bb8075046e25fc4f442d5979601d411b8deb003e38ba12dc07513f908de00c801b02f222a403a864f0e7e116cb6d865506be0d7434e86ad07ce19140ce860b0d061a0413d84ab046e0f4412d87510aee273c4f4858b18fa2e3a12dc2af05aa0bdc12d43d186860f5c7cb42f793d214843fd8e5285ab2ea425d89e8846f335c73a89fb13f105e603a80c4815713542c340758032006c45796d9031a02e41cc82af2c0e269414a80750156334c3a68cce8157286c6ae80a7170901d600d801907322694525401b803624a200ecbcf0e922f4200dc75300320a541df801b055e06344d2834b003a0d7c1be8361031208dc47380ab05aa01d49a692e9023e2fec0bc892b0c2a1b940e9885c82f34ba49d182af03662984b2d81791a260f443cd88351aba2fbc6788bea82f315e405f965b055e4d34974811f036654d40a7812102f21e9c3d4879b0fba0f446798d11053a0c9c1d991dd20e6078417b43d1891a1d242024075a2a651a403a89c285ab596c6008e6b1982042414e8327261634ec0d38abe846f1d4c00c8295031a00741a5801b055e08dc30a96e30a3652d42e9868b0956596c15782d5134233cc9c942d59ca61d2472842379312063400e801b046d09de2ba858a846f596c51f822d106a1e6c4698749080a2f2a00dc929031a006a0a9ccb91975017e6d087491b45006e00d8929003b00641048323072a0a4c00e8189134a09c44a3895714ee27c42a886fd05f63ebc74287a70f36356c49d83d1005b026c446401b9252006c0168bcb0e922f22016c01911ce00b405c85890ea6017c3a48a6f13a208dc262815319a108de1df89a506be02ac1b0834b052a24ac49886e10dca0f9c9b6415381460a5449c405f803202e414a8589149a2cac669953300be1e8c262887d2dc6399c34e8f411c5d017e0518938805b1d4c14a83bf134a0d2c23f836109f200b4308860b140e199c9b6402d8e421c7c9dc86bd0b6a0f9c9ae401b805a1d245e48019052a006c05c81532cc60e243a4896b0ea606244d2836106961e6496d82af00be185449893b907ce1a0ca6280bf25d221548a28c4d14c6286c5fb41538036006414a83bf12ae1c644d2834b25b60d840c48cf910aa3a647d780bf0242330413a894912620f9a00dc74917921d244c487530696154427d801b11a6017e3cd8835045a3842016c02d1796598c0a9805e82fb12ac98288aa82a715d44c889e90b1633b44f28cc880bf15d44ab8b1f167e30a456086350fa21a74b718bd3145100b65e58989005a0d2c27d801b132a15d44f48cd2805b26242a88019052a33a4a9680a30f3e1e743cd87a30f8e1f5441a887d045a017c25f822107f2296c316849f0d3a57d464a8e84803712fc7394019803600b400e80190c8e15b42928967108e1a740a987511a6e1c245bf415396de1c246844019805a00742ba801902a61d44143817d108e19444228b5d0d3a53f42a4856904ee30dc11b42778e12394a0a9c02d003a006c0be88470ca2211434e94fd0ad237843848b9e805b006c00c802d113a15b416a87512d66054c5bf884f29fa349431680a70962120c07a81831415054e01682d50ea20064b59801b113a1544a96879b0fde0d6c680815304ee222469282cf09620d1a1adc325184d0d1e2ba89e884ef0b543a8801b005a)))) (q (q (ReplayFast.packedGroup 6 0x210404c813d0176213c490845d01ab14340be4099a9fa18fc4278f290ba609dc02483a30ade02544208155029e044c0b4811710c654e4367846108ba067c34a867d083a08bc08681770422035404c826910b905de0bb848c873b006465581a71aa905de1ce801902ed124600c8e06802700643e987c315c2004c55d448da3ba42340fa92588907387c943843f24f512061738d8288ff04cc99c4479803257fa239c01919560a2c58144718032374c00c8e190e9e3872202c0190fc237dc19a8d5487c700646e98cb7102635821cec01916062aec13f8acc84ef063413b428180320a046e9429b851e08b2140c0811c3d09de2928237831e066611681538032563a08ccfc3033904564b48c6e812b063400c8153031e025400c8115031e08dc5814115822a054c0c782de822b054cac88019022a054c0c7827705bd04560a981150e5e1ca40c180bb02320664151833b0739066600c8153031e060c15682af03320a0208cc153031e0ab4157811902aa20e40cc829a87971b8c44c4153831e054a1c9c7072585054e12c818d003208b4aa6815286a700646d943458716156431a86c506b221da0a9c153036f006472f415380320e4c0a98353068a060c1f1884f1e5253f434e862d036e2fcc6128c492c8e382c05394fb171906de00c83af0796326c0db8da887c700645528dbf15e50e4e0c1801902a630d41c98d9707970064abe82fa868b0d144548118872700646fc8353868a3ca4a7e83d50d6e18fc305859c82a700641a283471d06060c00c81192c6a006459c88a919ce0a3442794fd02a6390a1a3c0191bf50d160ab822d0e9e0b5600c8e5c82fb15bc0aa8f2929fa54e4248817c82a7029c31687ca8233063c00c811902a60b5219cc3ef24f5054e0c681830232054c17bc019012a05aa16fc0191169054e00c8d5502a61d2c6c441538032305c5708d5529c21e9c3e182871b0e213c29294fd1ad6054c64742d5996a025456642cd855a39a215ac0192ba50ab600c80948537006459b82818fd62cb213bc8bb003222da12cc0191ae906660cc8019012a2a9459a863715e5066600c8d851a9218dc60b4119830604620bed369072d04660c7811902f3006462a4119831e00646948119033205e41c5833102f908de3a58b3882c300640b04233803236f2116c0191bc905e60c78019033205e408c8d3f27f2213ca7e85251a3e18b463f81b7814e0a343e54199803205e40c78acc82f3063c0bc417d850e0eac80a94e082f304640b5801918aa0eac6a294e082d700645924161834e326a0abc0191cc1046600c818f031a3792079c307033a184434240c5825a50ca055cae51ade55bc5c5401b9552006c60540759482202a02fc91315fd0076696801b8186316200cc01d00be02ac9fb87eb003203cc00d815702321d4406286bb1d520d24413862d038a0b3c2ba8075056a332466e8481197501d60ab81190ea2017c05593f7018a01d435d8349038a264c00e8827059e0d1c5e54157830603ca08cc05f01560064079801b27ee1fac00e80c50d763aa43168119056a328c6588ca7069215dc0e284811941046602f80ab018a3aa431686bb27ee1fac03a801d02322e745d48ba1014e15dc1a481c509022e6a08cc05f01561aec9fb8075003a0d2441381c51bea26144f4401b908e19440ab829322dd006602f80ab0fd64fdc03a81190032125c0db857502c21d443ac8c71189e318cac595910962006c4f48bf882c302ac0db85750032125c02f93f700ea046400e8ac7185e562cac884b117d227a45a3407580be00742c48e6900ea562c39395910d763aa43f58ccb0c5a39d41a48827038a0b3c2ba81610ea230a425641618aea007466b8afd17a62bea0a9c62d070226ea08cc17301e700742c4805f0156300c062c01d018902ae00e80191af61d446a8405f9252007600e80ab068a23d400e96d900be02ac3f5801917ca125c4be818d036e15d42388aa71ac612c44bb815113d2295441a8ceb014a211c32882970d3a0ce43c2896f17aa0a140df84c90a4e0d4c90e40ab8312017c00c8c1280bf007402f834511ea02aa067cfaf02461e9c281879b16ed02ae00e96d900be1fac5f2818d068a006423881b70732292c0558651052e0f6c1b48245013625e41428890815759cc1198281129e2d9202fc01d00be28840c68075003200741cc805f134a11c4b6c8c8b144a1e9c3cd87db2a662e0a02fc075003a5b6400c805f115e211423885490f4a12c46b8874d1ad9017e0c6805f00ea0074b6c801901723224a9980a30f324b6c5128471052a0a2c881405f80323a4200ec3cb003202ac1c98989003a2f940db80f3092e11c41a289470536248c02f88b907c60a5c1b38369101a063468980cf0232284c49586152dc6546435883e92b3a0a140df8683047a43c208cc575096608b44198835106e21fc40f879b102e1e2c743816118e63184082857b0dba132417088c309fe1a7426e40cf8136029412286531ad2313a02fc01901562f9424b801d031a327c4c4801901562f9424b801d1a260f2c1c980f3128e0a6c491834508e206dc14082052a663a2c051838d0f3e1e6c316878b0f8e20d4113822d034a017c509892b0c2a5b8ca8c86b12b3a1a047bb906e80bf00640558be508e208144c48281092e007468980a3071a54cc3cf87c7044e0694745862d0726) (ReplayFast.packedGroup 6 0x456089854b022a5a1c3e441158432044c239839d014e0ac42a5855b022a04243518387058e089c7bd862d06b216d42b483872c1e0b04b4387d6822b0e1c08a81668563029c236821906460b3415681130eda02e443a8387113a0e74239854b0ab61e84452816721a21e7c3ce87c70faa0ac47bd82c50b6a1a7469186a3038a1d842c983ef21cd229616680a70576042487786a30d7216d47258f7a8f4321bca5794b5106252b427a87a102121a8a44ec33110eb0ab412c4719855a044a27fc8750e3202a427f4875814e028c286437384320dcc6144619843221d430c80a317552266261861508ae1c7c9dc92229127185426185f90bee289c4e64891895e212c892488d90ee23b2445cddd0e8e377a12dc84b04b6028c5ce48779216012cb7243ab8756465243ac84b0c310eae1d5919889635c5c89544138e8e2e9a1dcd26d082649a21d5c43123250d1e1d584b107720d1a1d5c3af075611fa439d54501c24142427c60b0c2205a2425c0a5014e2d822abc5571c091ebe3d7869e8ea71d4c2ab86be90870e0c23f856f0cc60a1c1d595dc906f20dc37f4753870655bc0b187518b0e042435f472b8ea61cac14187509077167c26493dd0dcd1eb63d6872c8473010411c477f8ec21024020814e8d8b49ec941843b250d14963bf852503861b1241cc6ff0dfa070c3584837aade1b9a41ac5370b2120ce419906522b2076c8a748339066416c0ee9058906707d472d4827886a42d2411d2012c9a42c4841482188822c5240fd22d03ba0a023efd48d05ca17543ef4077a7a201dca9b48198d52389a2b5c33b2ad10dd61ba856a86b70ea46f1405980b204f4487421d864a0a74677855711c208741ad48178ac62822409c047234503260649092901b424c934843924d91b6636b86d8901714244c185468ff715340d385768fe71b3c19385768b2f0a5425941318262165a3d0d0db21aa07f482241158f3e1e743e387d518cd035606a811486e7295c0518bc085bb0dcc00182dc8027004c0c9440581ae32ca166c405059a1e82202c72b055a10123f0c5cf0baa1a2a3efc04b081d1f762d8898d0a3d1f6e15383492a411eb62a5874b0a4d1ea6229804108191e96300940a8033006442547a180321f823c2c01911251dfe00c888a8edb0064abe476b803258523acc0192ba91d4e00c916685970064165475180322b323a6c01918fd1d2600c8c068e7f0064720472d80322f6a395c01916051c9e00c8e288e47006471f471980322c62385c01919f51bfe00c8b928dfb00646a446e7803236a2371c0191b2d1b3e00c8dc08d9700646e246c58032385235fc0191c651aee00c8c5c8d6300646dd46a3803237b234fc0191a611a6e00c8e6c8d2b00647374663803239c2323c0191cf118de00c8b4e8c0b006461245fb8032305a2dcc01918d116d600c8df88b3f00646ec45938032374a2c5c0191bed162600c8c8e8b0f00646b5457b803235f22bcc0191aa915de00c8d848aeb00646c3456f803236222b6c0191935159e00c8ce48ab3006466645518032330a2a7c0191955153600c8ce28a9700645d1452780322f72292c019175d148600c88ea8a1b00645dd450380322e1a280c019179913fe00c8a9089bf00645e244dd80323932264c0191a3d12ee00c8b788967006469444b18032342a256c0191a79127e00c8c6a8937006463644978032390a246c0191d05120e00c8e8088ff00646a044438032339a1f1c0191c190e8e5d380a51bb909a613491f086f707cc0f391da8503493490781d9252509a694381dd244d08de3aa874b17c1060e366869a82fb02d43fe417787ce226c13a41698e561cb40ce4155ac76356a062c3d70189054e1ae914c828b00647418bdd1b8a36244db8e708257193c22d8a0d08865572089c18f022608b208bc14d0e41044e089818f02a5044e427810d831e02ec04a8841021a31940cc410d846e00640c78095108202ec490810d02262c3c79485010e2a0534262804882270064490810d0306063c04a8841017609dc794850129fa1c540a68c77098a18b41408049013658d41478cb70f963582086c095108202ec0a283d481ab035460a86a3183503563528a18812302444c340bb831e004a048c69d0dfe3ccc961401386a200640098323030609dc63b94fd013618b4734822d08f258d414783cf0fde1f0c06a874f1b120b1c67340499c3e012495a843d25350126220969a80270d4420280190092051c05d809b1e5253f4316869d04ee060c048827b045a11e4b1a83cf0fde1f0c00980d50e9e055a06ac01919c6345c6c24091803209dc92b810d1cd1012679494fd0ba602544208091022604f405d85991eaa54e430b8f29012a2104a7e80bb0b323d54a9c8113009219f406a404984ee012404a884107c611fc3854113a9fa213c79485d3029e045ca159539098a185c06ac48308e10246a7e863f109e0e8c04a8841012219e430685bb12421164089814f01aa02ea089c01929fa0244474867904ee05a47348099021b11ccb58828d1f150266846925501d643f2048d4fd0c7e213c1d180951082024433e94a708c216ec4904091803202544208099027a02ec794812b026a526c090827700920e8c2b787290306055408684cb1196258c048809306f6151c1d38573091a591c23996b102f64b6c3f68e690e9e3c04671410d812a)) (q (ReplayFast.packedGroup 6 0x8cc11f8241ac7e0ee211fc889283508ce30c886c843b19dcb0282090d3a19bca7e94031d5219cc1a1871f0dd20b3c12c84df0e12137210bc4850172440a104c66f0e5e50fc00c8343038a0822106c6b711b9082622d943f0989080e96d87ed06b507364d589d725c506fe35b943e834b102c891840882ab03642ec81a309ce11942054045873209c2016c16b031a06fc0e682ad041a0e5414b82710032062410b802d0696269438e847f0e920d9c1b481a5043a24c40aa900102a601140dc41558e5e194c2d884c902aa239a016c2ad041a0e5414b8271003206242dc8577095a120c104857f06460bec32384870f321d8c743802d0e4507361ca829704e21c2c4d282170d9d06fe1068395052e09c400c8189042e06fc30286cf0d96469c48e871d0f4e1b9c3cd86531d0e026c0a941bf872a0a5c13882cb0312085c1258019041a0e44156876b050a06fca4e896f039a194c05a823f04060da438e84830aee1fcc3df41bf837e0a141ca829704e2062410b824b055a510c2fd85b9064e0d2c909420d84ee137a0d2c395052e09c400c818902d6085c1568233034a15dc2fd89a50e3a083465a423383120e5414b8271042e05ac00c869b0d76269438e869f041b0da4119889e834b0e5414b827100320e440c49597041a042435487990f3a18b496d87d504820d2c4d29001034a0b1414e8605234e1c2a120d5970f324b6c36785b9053a469cab68555095908ce1ca829704e200640c4862d0ca605ac1568233041a1aec48e86be846717ec48e8586843b1c7cad98df2842f1be41638018841b565c97f846283e30d841af83bf0afe0eec96d887f02f6215409080bf0636566ca624183864e0bea068cd771c9e1aa473140bd826a1bac15593bb030500660db816b00320ab405e83a10ca209dc0f882970eee22bcb738189192625bc10183690e3a0f6c0a4814d041a034410e8389042e1bf42c385fb037e029406190f12732454210ec6ff0976563431b40d1841a034437f84bb037e4862068c20d042e034437e86e70d62181405281090186434c9cc913a81a306fc8c48751037e3dcc3b580a5140643c43cc954f2732530406880c30bf508361068285042f1c2c25687af1969083614284ba83e305ac0db8019055a02f413b81ff03e209ec395820b192507fe0ff85790706140a0ffc37f0712152a0f8c16b036e006415680bd04ee07c4373859f0a1a161c1d481c30d8e1afa0f8c16b003206dc15680bd04ee07c437e85790a0655bc976835a83e305ac0db8019017a09dc0f88293041a07fc26f420d8dc620dc385879b0fde20aa0ffca030f361fbc1ad822c83e305ac0db8019055a1db405e82770ca207c4121892d22065614a4e81ff24b6494423d883a83ff19441d08245041e090cac2892d069a195c423962b26464d6c38a86ad14be1a0c0ce84c50bf211720f8c76d0ca20e8405a81f10ece09040e6820d1d9a1364423946d1d8907c61d080452c5502f615680bd03fe044c3b6847308f2058405c848503e2286c41894ad2daa587a0ffc559055a02f40c6848501720e64b038a1b04b102f613d82ad025e02f4156816108f21db424281f1014e167c28684970eb21f2c0e1862d0d7e500c3a7872283e3153c2a88b610eb256020b0c587014e162205ec2ad025e1ca41cc82950b2e581cae5818907b20f4c05e81cd039e005400b85ad0b56085a05ec485017209ec05e90e1037e1bfc3738d190ad902f624880c3017a06fc87990c503e207cc197965d209243e43f986152a6904be0c68112817b058437e4019836e05acb6c871902d606dc00c96d90325006632796d9055a044c3b68631025e00645ae95710caa116c239847906ba0d840da87590d5a0f3c3f7879b06b21c9410e83e70c8a06743058681095612fc0898479079e1fc43de878b0fda1f6441c8525010203dc07c80bf017a09e416781bd0bfe1b740ff92c905f2089414e8588843b1db410e8299107206fc4b788cf0e2a484a00cc2ad2db204bc318811316ba1d643b6847308f20f3c3f7879b06b20ad400c874f03861a6a097d6d9055a1db4089864f2db604bc1a682330de64b245ae82211e4247e42da8471044a445cb7a8081214d18c6b6c822c88f311e42a583890af1087638584bb196a1d3410e869e8b6b153c221874f0a99164e1f9817885bf0b7c2ba450190fe1d12259c189093d09be0a9826e893737341f389e088e70a3c2394485909613fc2a843f3818612ca15ac2b50af10d662938ae70cc506a61c781a90c6208a21a2c2ad05610b1e16a874702ad0b0615687630af10afe149932a8563044c0c9428dacae208441390ac844f16941f941678b721d1c24d4115855a044c39685750b6a0d441a1848d075e0a3c1988d4303861fbc34a879b2ade1cfc08a85671e42069c8f841158526495a053c2b10226029c2bc850320fe0ebc2b740a78582044c08a801f034e0a340538f7b044e1cb2053c1130562045400f81a7070e1f143e182c70faa1fbc28080a706b20afa053c1a708da086405c80a702cd0b0608982b1022a007c0d3828d070e0d1439682270f8a1f0c3ea87ef05820d661aa8f00858f044c23682190172029c0d38219090a43a2113c1130562045400f81a7051a0e1c23682190172029c16382270c5a0d5c1ac8d430fde1f4c15f8f1102ce14042b4960e82cf136c874886f2235) (q (ReplayFast.packedGroup 6 0x30fa0cdc72f018a0064a73867f021a0406b1f9102819f1cbc0628019000a063ca7c804f29ce52b40c8858109723c1433c80b90cfe0434119896f2c7e3b4a027c72f018a00640c78191000a062ca7394f9005e570c9dc87210e3e1adc08084c10172101c067814103360b3c40d863f037606d4027419b89f6252c71d81d6819f1cbc06280190e3e1c8435b80052b86040426084070b1a063ca7380b909561b549dc8191031653e40178209059e533c4a5819b029e01f4067867d10b9033e39780190ac6539c989868306fa09ec10683ab042612c411f80cf16da0ecc4ba40cf98520eec0678c5f02122b5211fc1810c7a2bc45868b00842707ec258420d9b3e08cc0b287990f3e4b6c3c58faf01f22a7a0cdc1472a7e5ae40cd4209800a1cbc06280190ac653e4017881b0dca18fc98983610c5614f42899405138907ee5eb8a7d1541075e237906e82031cbc06280190e421adca7394f9036a001439780c500321c8435b95c30202101c38f84b9299e4ee44a5819129f2066c3628e03144607cc0ec9239085e48ca0cdcd9f04d20c9c1958d4c800b1cbc062801929ce00bc261861509720404340863f0336570c390871f146e001444c419b897253e40a6950708be215c90d418190962edc0518cbe82ff4664835843f232504b62128015002e075a086c72f018a00642b1802f0cf2182c33f931306ba133a080c02f0c9e082434040c5820218fc324859d018a158c08086790c160e5ca20888e818b03141a081010c9218fc1eb95af2c09031606281010c9e360408640c58326360408086510c9e0d0c31f8649078a04b40628949072e072ca838299033504061a1802f0202195c10688450a5e3f0c0ce860b0a5104061068101005e05fcb6c86552ae20d7c1ae836128e2084c0ce417f82fe060435b81fb0b39084e1e88298830300bc0fd8681287e0d0c0e284c482ff00bc0fd8681020205fc39d873906c229ea0bfc02f02fe14bc315821329fa158c0b5852d037616ac2d181fb0d0202e4a018d81030206d424283430312035c2c990c9218607cc867417f805e06ec2d581fb0d0253f4a018d812626544c1b0862b0a7a05fc0c0c4c50302064c0a3812d28761dd20c0c4c5030208fc0c9812d1ca908feb1c88cd264d060622e96cb03260d0c096823882ff00bc989951303f61a0408094fd28063604261817e82cb2eb44e081650e82155a0bfc5a3080e0d843158537037606d41a1829906c20d741af827b0e3e1ba4b80818104c605fc18b4181817209e418a8181053a08fc1198c292d72051c1d582c507760ebc54e42c5858a2a1c5458a83151e0cc419c42c5955e042458081c3066238948f8429d817208fc4258bd704e337546b28633176908fe895910f03e643a20fdc20d020253f401786110cfe182c0ce823f053207ec44d8563106a18aa11fc6110c1608340ce8101005e544cb73829507a60d04297870f06320dbc315420d8d5a223c296873883f70a641e182130c5614bc39c93130e2a1c3c1af9594820353f46c0802f2c0a1a1c3418615020252b40fd819b0413182c308802f08b655c43568361128907ee01786830c1618442b1943f26261ab438a870f06be0d741b0819d06360c6413a81bb02fd066e05c816b08e6066a080d4e716ba1312017c72f005e00646c081010c1619d41ea9605041207ec4548c930c4e19aa104c1010e5e00bc00c845b2ae21c54106870f06be0d7418c41fb82d611cca5680b9033712140b090e306860e7419890fc82031cbc01780190202192431f859c8203066c397802f00323604104872929fa23341a187210e3e1adc10694cf07ae0f8c313828d03f600b41d088450a56064c1e28101264654d20fdc209005e1cbc00c819b0d1653f41a18721119a1c7ca67820d07c60a340b582992dea5b64448872683371cbc01780191a4608240cd845703f60fec1a18a3683f700bc104819b05a61cbc00c8d2308ae59bc22f868b11be08fcb6c8b5d03f5066e0cd96d916ba265c22d81fb841a0a620cdc02f0e5e00640cd86b706861c820cdc5f90e5e00bc00c8d23041207ec345823f0d5a08340ce82710e3e0d0414c83a1108a14cc13b819b06060bfcaab42779c124032138c6e91c1223e211fc2090d161cbc0178019108e1c5cb7383d70cce0a620fdc72f005e006431f875d07ae293a017c2710ce218fc3278649047e082425c94e70cbe09dc472941b080e0a74017820d0322158c2c8858301ae53e40c7963f048100be14685630b22160c25c94f91e5200bc38b872101722eb411982cf07ae05246cf81fb136a221c10ec21d187907ee8c690db03f6411214ec271047e0a7439b8116853b08fc2b186d32c1509de138864f04ee18ec35c86ad11260e5a13bc2710c9208fc10484b908be1184a14875d00161ab49dc864b2cdd09c6a1f820d1e5a08fc104868b29ce0a6211fc2090ac616442c184b929ce53e430a860b0cda19d4472941b07aa50fc796812b041a1c3c9ab82cf01ae58fc1208141047d090605c80c914be2eb454f8b0b15662b646708afa847f58fc1bc421d982230b400f8bea841319bca7e872f043a006426094e709864474119856326260d8ca0182090d6e101c796820d1d5219cc33b824128364cc42fc85810cd61894282963f1855087610486b7041a19bca7e94030ce619dcb02821d0982539c261911d080e) (ReplayFast.packedGroup 6 0x15fc44187a70e8a326442a4095812a210216fc7471a1d0b2635a8220855f1cc46f442a185420a3c14582af05921a9ca738c868593539c65642af85160a3ca738ca685430a3c4d1429f8422082c05942978592047a13ec18b04f90a56649835084fb0a3c13e41458e96051213ec189045909563b68e9b0dc5093e2c08fb6849b00bc28c4229a06e16b45df4205997a1d3c24b94e705f5076e0ed820504a209348d64205a27a093c8a341dba35246d4129913e838346ec93f84fd251d06a621692b08213130c25c40a18142030e0c8816a8143064404ec597013a081414b409d852a0abc09781db052a06242cb82df071609ec14b827d0a4218dc29380c3076e0e2c08483eb10aa028404e82a1053e1e9c3d587c30f9e06a411482550c5e070216fc295034e0a5e14b855884fb028c13e94871f490a5617b825883b7076cb6c82df052e076cb6c8567070e069c2cb82af052a09f43e487710f824b6c1ec872d2d421474a7f84b287b30abc0974295814604bc39641db8312064414b843f031a076c42580b9052a035c2c990c30b26035c05c82f7295620c41ec90c52086079486441db83220a5c21f818d04f6165c1568491076e030c22081db0ab208140d382550a0659643e644418b2e0a5c15684910186063421f884b04f603c43c3878925b61e6c8d385271e9a110a21fc1910e4d10f623380b288771c8438f842f0d110e3e1c8838f16c110e63a586a2886f0a4c0a982be886b190c2ce4433829224c2218c6670cd20f9c2db87e2885f1a44588442d8d564b320acc15b02b21dd220bc713133d0fee02081a487ef14b44cf94b70a310fd614780f887df09ccb1f43e3a5624aec1c492a080a3157c02843dfac9e50ec1a640c98b020324a6c43d5924e4a521e9c42d0c110f4621683f6878f10b41fa43c5885a105a05bc43f016d020604080b680ff01fc05b43b9895e02da1d8c43d016d0eae21d80b6874710e405b43a1886e02da1cec435016d0e5621980b6872710c405b4389885e02da1bfc441016d0df630380b6857b295c15e43758526126a160d56f05810dce1bb837482630cec098436987462c1a1adc4692ce90d661af8cde86af15142d342418ad2090219ed6d307610b761b282dc8673173c3d44221902e0bda085c55d021505460a883c6815b02b4110432782d2257a18cc1690b790c0e0b4891685ff37ac3a38de685f30be417dc74f0eaa392217cce470e96391216bc2d71cca1d5473342d78e9e1d2c73142cba84a5a7402441558b9e386a064c55f0b0223cc26596e50bfa13c499c800b02a901d605b80c926ae203200dc07500350b169dd84cb143900ce98980330e71084e167951311cd027e370898c80f3180403c809e81330264109967082db05b405c42bd86e63322159ce2f036b1d2c3a78e2d000a38aa0cdc19b036908268af820920be432214ec28b051e328a146c4cb27c6151a138c8fd164d09063598fde8093012423080b6847f000c99f948509123eda119c5a9067a00bca8e83cb09ed08965028306843b087459f8b3b0e9e2c1a10ec21d167a1d2c582421d8e8e1d54584421381de03a4886420d85ae090a104c0e501c241320ebc45f051a02da0e6c94902ed06feb5c80b682ff0fbc05b41658b02132c25b84930d4104ae32984c12dd102de09580b71b9d04b62c092fd039904ae0c883e28213257413e40b7816e384a067ccf506ae2072062d3b907cd02de05b874b1c2102de002874f1c1d016602c86fb0725016696087012599013e00286d0805f14b4a2040118b021fa2002c72f018a00642b18005009e0044305871310b250fc39e8679072e02dc2c84011809e0d2c09580050e5e031400c818b29ce53e40c7814d029202e40088059019e00bc0bf96b9266204b40fd81650212317c0da81bf0d3a0af426d943f2a0e47ea0dfcb61037e212c5ce81a70516235a0dfca87051222520daca8310962e0a084c1090337311c5574165830218f458b8b0115723384547412da0a244ac0f48a46805f1cbc0628019000a04ac0088059005e539c0c780b9009e05240a694f904664364828912f225626d40f4874321ee44cc2ff87110dc204361cb943e80231cbc06280190256539c0c780b9009e050c1a58005031653e41678011175a367c119821d0246437a008c72f018a00642b1804f069604aca73818f017204340a4814d000a062c09688e50d723bd4a01801109ea0d741b0867d299e4ed4406800b25d2454cb1f412d8ac61ca406780492d72163421185ad0b5604b2086c3630ff24c4a067c4072caa06fa027c12b000a1cbc06280190316539ca7c802f0322063c0278611295a02e40678165056619e433f810d080e25bc0cd963f01ae07ec0da926324ca48548ef9161044a3a7a0dac1b510960fbc59041b5ac7e09c20b2c12b0e5e031400c818f29ce02e4027860b0c2206440028563031653e401784b90b22239416784230a6e101c0b283970cf61ab41ef873d0daa0d741b0936d01ae58fc1208147220607ec4e3823e82cb158c0b2412b800a1cbc06280192db613040958f04819f013c30586110e5e031400c818f03220014a738563005e02e4119819b0b2214dc067867b02cb50fc98986ad06c21962067c72f018a00640028191009e033c0c794e7017208cc0cd88e5059e367c2b1818b29f200bc1ef94270e7a0df40b287991282))))) (q (q (q (ReplayFast.packedGroup 6 0xf4379858100ce09f40f740678de6019c037807313ba1f9a081c29b098600f2038c29b007a130c038827b007a4a040a6829b2c7e08a40fc94e7051e0a1416f899a80e300f49408087010a05640a6810501320a6c0c7827b053e05d48a986f313c60d9c2c080df04e617dc33380710ac2040c21e831880e309ec04c803d2502021414d814d02ea1bcc06f807104e5040e04380850891037e18a8b2e80e30a6c940809904f6053401e8175025a021413e85f72296573403880df03be48fa04cc103013209f403781efa7160412081c03d0536130c04c81412501026614d827d007a07bc261809901ae10fc0fc9281029a4d143068791089a145c1678dc300e20a6c095963e81330a6c01e84c303de04140c7827b14b600bc00882cf042a0264940814d010a021c096814727064c9c14f81a90382454c1b3835d0206009c124823b03be039c920424999665254ab8934f0d99026614d803d09860044167827b14b6041413e938b2792019c04c423b83de0b3c10a829b020a063c13e8943230507be14d803d098618540f7871f029a4a0210ac28f126907be01e829b031e09f413d80ef820a250c9c5806703dd026601e92810fca29e407781e1247501c607384ab0536063c0388099020a4e448b640998536063c13e827b2502250c04c40718536063c13e80e7042a307c147823b05160a3c25594e72c7e0a740388b60847708ec6ed8ba51bfe37f412e8d5a84770cbc6ce87471b35085601e829b095609ec10a82298c2a3a840e2871f1b9a187c2174215807a09ec0ba963e841f51ac3398272841b1c8496f8155121505d60028ea10c2a071452d82570cce50349dc82150b6e584206fc28f03aa30c413d9281041651a41d3916b01be05048dc8175045a37ac6c994e7024637a4167803d031e02145cf8b2f1d0e09cc91287990cbe0bd428041ef9142127412b41638172082c529412d8d3a041401e829b070e09f413d814d010a4e2c09680e702c605040a381ef08a613d41508d5305c64c6c11d82e106ce51a40fcc28f050a34320f7c0e7029a45b401e8085070e09ec14781eb03f236648a7830f0932452c342416384fa041401e80852716053434e9180825b09f4082803d010a4e2c0a6869d05360e1c13d8147025a4e6c22984f50542354c171931b04760b841b39469087e45da096c28f1bcd0416145828f020a09f414d8387007a130c13d8965025a058cb238cb1192e32bc3a38cad04363a8436082ce82c7194c10693ac825b0a6c13e827b2c7e035c3298a5f19664eb41218a65010a05040a387752b0a25640814105870e041414782851a0d0416147827d070e30c414d8387031e2e7c14d8387007a130c6ea8071851602946c98deb194a0ecc2bf94e71bd23a1c3cc92db02f63ebc3a38121059e379c2c0809f06e900f601e80e701da0414038827d25de433201ec105007a01c413e827b25de2092082c03d00e209ec51880ef01da414201ec10504fa0a6c1c38071007a09ec260812d0ce619e407481632d6e035cad390a9216e11ec14e81531a8d058e82880e981d25adc88d946b03dd04b601e820f02c604b2107c03d041e4facb3f420f825a42a41c990ac83df0e54890416381d202dc88d412da25603a485a4105870e075414d827d25de05341c38071007a041413d812d0cde19e40f781631ff20fa20f7c67925de5944b8788c1087e10b2096c29b29ce130413e92ef029a09ec1219651007e5c3c0448183002e10fc2c6858f028e10b41218905073609141b7820f1aa60dcc114869309aa182c10a403d807a075409684c104f6090c9da92e92641058e4c0835d057d00f613d803d03aa090c096c4c1267d041608280712d6e058c096838705365c3c9c186390bfe26ac0a082cf15a607bc092416385361304082807105360e1c0c7827d04f6058c06f843f04e6060c88e416380e20e1c0b141839182082c1374163851e0a6c0c790cd1baa02945cf412d820a01c414d838704fa09ec9f5812d087e058c26594252d3a1eea0b1c29b070e01c4082812d2c7e09f421f93eb0abe09ec27884ef2926090c33c81470f7504b69f5855f04f609240d58d8f1b1a09cc2c084cb1216275c31286910b6e04b2082c0bf00e20a6c1c3818f04fa130497782af051e02041819051014a0da4b3c8c2f1b2215741c888550f4e1e6c0b18747020a376c9fa85c70996353c0c182ce8607063c5cf42afa9ce0756147828b194901c614d818f04fa07544a181d504fa4ba414d84c100e109b6388834c80e3075414d818f274609ecb83827b053607541c3818f274609f49c58073082a075c22f85610b2214ec5ae80d700e209b433685ef0cce5ba41ba86112cfa1abc181864b2b0a0a3c34682af20f1117e329812b0d0e173c5ec4415807654d20eac29b031e09ec0ea814d0076022405a806b0982117c073841488bf01ac8ab81df22d911068bb9175073a45ea216d17122ea0e4c8bd41d5885a0a6c1c3818f04fa075405a84c12501075621f80e304f606ac94084c1146602e410581d522a60d7485490ad072642d43398679035e56ea21fc28f122510b614d818f20c603bc8bb84c1016a0f661ec83eba2e202dc1ca917b0f6645d21ecd481105a168499c917b074645d20eac20b092a075405a835d22a50ede09996f8871744ac88d839322410e1e0c8829b853600b4145855885f7) (ReplayFast.packedGroup 6 0xa8c0d193bb29b21bac37693312672002c0b2814f023a031c0c283b3ac12560c83741658996160409a93bb0abe0cec700814902ca01420d1c2a309f204d41d9833b291254e442c83c10a2e068c0df43c18d9a158ca9c94890b024cc41e085151c7a134423e931287834ce400a85630e5216040cf83630a163c1423543b3854613e409a814f031e50ac1d981bf26620c7437682dba67258e416d906e87670f041d9867904990ece99887b30be60c74b1c86eb076628d21e0c58107824cc43d9831d2c724c5451a43c18b9a145c28986eb146a14b401942a38b0213e409a83f70b22053424585172df21bac15183c1124a19e401943c18b023c141518135029a122cb7c818f0b020fdc2c8818b0efe539c05c838b068e07ea151c1350b02053424585170dd65be40c8818f07ee16440a3818b09f21b34151903709820e6c1a382d718610ece1cf8184875f0cec0a38a3905c60d74b8783f08753051c0df42d18752030c16843a996360ea40028b1c87532c7c061948a87232c9c36b8b2a86df187c21d432d82d61604782835515f20cb41d4907f163d0d561aa80c315610d5655e874f15810d460b5874f057e06ae3a581aa868f0a7c15a832796560bee57f874b0e9e2ca40028b26853f0ad4161829f173e2f2c16ac74b179200143a78bc6853f0ad414f8ca519a61d3c3a58ccf000a334214fc4ab056a01f414f855b2d421e7c3c581d501f10b360da8dd48587212c65e80a317690afea7380050c390ad60c8817483572c7454a80a9157d05d60ab812f02e605ac14d84ab02ea00b42ac82b50ede164c05f83bb2db206dc05080f509be3a1c3a387990f3e1e6c16a92db0f160d2c08189a51d3203e4b608361020e07c403e81ab05f619cc1a982f107210ad60b580a304ab04bc26f4245857e23f2116c0b5264106162b18dc8825b19e421a411387363c6c122868306de182c0a240a7831204b4166816b02260d443f58569056a21140ab818504fa029c3a7822c814f137c2c5854d0ff60ebc05380a31e021c8c3f7845b0f861f4c6d8412d831204b20ffc23901fd0516aaa8326822b0274022411383120336066801905ee0d5417b8113019a006426f811504aa1a8a08ac0cd00321cbc17b81130289033611682f702d60a6c08981ff019a045415a82cd068e137c1e788430fde1e6c1d9411585ee001416181150aea0d562b7874b0af10b0e33184390d29045606682f70226137c1a3816b0536070c11640cd85ee05ac08984df053608b4066856f0cc6565c0e183310f3a0d543ea82c32616120c002848c819b08b415882f702d6044c0ff84df05360ebc08a8005059a0f3c3f7879b2ade1d4c06683c10767565c1d943c18af63be42c441158e960452158c2f705610ece3a7869a855b028414d82ad0f0a23221d3c6cd2561061e40f91f6830b061c17b818502250e46929908d074649621c0c489009613a4b3e436993be2c221b3c561265d04be0c782f7025d0c3e95b929d07124ab2181d29d257e0e4c95642fd8e622c1a16fca430e8e0072160d0a124f60e5493f42bf803a1d5448942b3a5424ac41ca90ba855f4a5c8578395254d058e0b19268853f0acc6ea42299c3613a42d08229002a4ce214ed0b707424ab214acdb91cad0a2ea67941b29524bea142d2bf255a0e8c85b426f8b024fac4b0851884bb42dc12cd29d016e4afa12bd0b704934a741ca92ac84770ec494e42298b46100c235421787060e045b040bb817608163748135133d02ee0fe852b0a5a02ec09a85130272064c2b182050f6602d410e808110e6418a102c52d0a5604d4a378512827326fc09c41fd85ee157c29681350a5614542c7856106761dfc0fe80490a26081499883f0840b0cec37487650546081210ad26124d60ec4849420586ba2efa0fec2f7026a0fda0fcc0f5260907be0508044833337bca964163a1260e549304161a4da49841c992688207062401682f702060d2c0b18161134a0d8404081992096182c308814125de4e9c0bb894922a5066688290fd03fa21740f9904b2e1e478a081c00501ea185408196e312561a2430f83dd085d05d607a84c482c7164c516416187820efc2c980d70536431a096c0050331040e07a861506965b8c345861f087624c464640f581ea130c016816b020612fc050818d042d03d6261812d098612fc39384c3097e040c07a822d09be0bdc0b580a7064607fc501879b0fde0f3c0b183af08861d64105829306860a5207ac4c302d612fc07a81610b3e02942a54161898612fc07a84ff03de130c0b580f5014a137a07ac4c305ee05ac25f80f502c2153c053859e82c3130c17b84bf02d603d40b08331097e03d405c910e81eb130c25f80f509be058e11682f702d60d1c0b187ef0f360b0439341639a86096207ac4c3097e040c17b816b0956082c149816301ea1e243cd84df11f60b0400c81150b3e183c3a94163898612fc10c82f702ea058c2cf81ef840a125c391874b000a1cfa0bac2930416324c3d64163817e0a4c26182f703fe040c0b584bf0956280c3cf878b01f201f40ba876d05fa55ac0b14175898605ac17b82930416324c08a822d0e96055a096c71902d5046630d883e820b147c08c410389860a6c0b540ef89ce3e4a04cc06f01ce01c64a992bc80df460c8a184fd22e9019e038829b031e09f401e827b01de040c03880990536)) (q (ReplayFast.packedGroup 6 0x5e40178255008627dc30a821504de019c1688225079a2c040bf883c844b4a0c93d83b12141010e0b880490cf60644021801300ce0852021c191009204bc0758171008619ec30684590a3e03bc9f580671351010e0f8804904aa19ec182804282e30c140c8821c81df04d4375801081d7064409781f1029a05240a1830507ba0f6c1fd80ef0b9619ec0b8833f0022093498c93d101d6147c10e804381720754881884b008503ae00881f1067e0dac9ed8699069a0e6c172823d043a019c0219103044a497c075908e844b11dc51840ef829a050c1ee83db03e201240eb85d5083a05a407783fd060e3e3c11240ef829a050c1ee83db009217540b481d707f60c140a4818b032204bc0f8830106764fac15380b927b6197443787f90eba188431180ef0536591420792e904f20a6430f42a783e2147c1cd84d1054e1454ae6829b0fbd0c060a6814307ba0f6c02485d502d20fec1828191025e07c41a680bd0a3e067405c83a50c461fe4180801087f705340a183dd07b607c4ac98343069218543ee950707ef4fac90d41dda0a6411c0ee904887bb05341ee817900920fce0f882552ca90f760a185cb1ec200420c0c1810c3a1a9c0cd43db8836529a1e0c04b10c90efe0f884e6877b17f4b258090876f49fc941838924f50ece934926b0712498204bc097252e4a541ce929a812f025c95383932569025e1c483ab2555006604b801881ff03fc00c4045808a006215fc2bf00310d9e1b38018875f4c5400c426f84de00621d4c3fb00310e66b7c8018849b093400c412b82560062084c10900310dee1db801886e3146400c405180a20062106c20d00310d5e9fa8018849f093c00c42338466006203cc0790031032606480188437086c00c4353a62e00621a2d3d900310d066e88018867f231400c402f805e00620d2c1a500310c6644680188023004400c43099d2e0062182c4b900310bde45f801885bf50fc00c417182e20062163c64b00310ac67528018855b26ac00c42a392ca0062015c02b00310a8688e801885375b9400c4281add2006212acf05003107fea73801883fb4e5c00c41f18b0200620f7c55f003106fe2c180188323064400c418b831600620dbc4c1003106ce25e80188363164400c41a38b1e00620c9c58d003106362b280188313158c00c41878ac200620c2d261016e424a0bcc4b7003105d62f9848082d700642af898a82cf170400c415d83aa0b441aa828902af02a454341158e8e30e2081c06d285103ce22e81be814f424c1d09268813b184430585e707ce2d8c079402da4ae076490c401982d600b400c8115036d00b6163818502ce00b4053809d000a040c0bc83530ab206dcaec8341031a055c26f81f12a05040e053818502ce0efc016809d05d205d412a815d0146579c14d836102065b049c59152830b06240534167814e059c0c4817882eb00b42ac416782e6035c053809d07e60a6c8b24115822a029a016c02d014d0596a6d8f390d1504e607a865a814f029c1a24097812e023c98f410f9ece2152086d2d51d0d03fe2698518819b499c87f92650e860af205dc18706f60a02039cc9119b252ec5b0404385f2222c6ed40138086004c26580bb019a131422d813909f201cc20c40cd802613e409a858111e65be443b94b702ca3c14998890b134e2232021c13509f2004c05d80cd0086053424585170dda051c1d781910b020dac78283fb021a03fc16b89a281ff04d40a6848b0176004c27c928d01fe49cc33f92a125620e4c96040ff879a379c38692c1120a07ac90440cd825e029c0c981ef00e705d40b3849e808701cc05d858f032204bc00984f9026a033402180ff021e4cec260867f0cf24d5c03a943f008a0aca087c10f26721bb471e805929da087406880812175043e0df9137243503fe18495648087160409a814f008603fc28c81bf0a7a14fc0ff40ffa662221499c4043826a053c2c0818b0176004c1b584f92676146428b853d0a7e1bb407f810d1e0a19fc02192e9043a5adc03a40cd80e602ec2c781910b02004c27c8135067615ac1108765021e087499c8f0502b6146428b96850a7a06fc339867f0cf206ec03a831903620752039c1910b02062c097801309f204d403981492c7208840e480d71e0a087405a80cd11fa06120c7c67f2641061686682d71379033616f918080e7002c0c8818b025e02ec009836b09f215ac0398f39098219fc33c80b5048650fc33f821d03aa020484940738b02002c0668191025e06fc998842100e63c1405a810d043a02040c2921b0366418c99096ed0526006a0c2c51f0cfa54340ea88ce819b3c1420440bb826a03340c28581031e12dc008824d0b221bb4a5b856103fa4ce405d800b2c7206940244185819a029c15840cd80260dac27c8135077a0cfc0c8802d019a132c0b580a107b647fc69a933110be1bb4295853709de13cc3f08e1b028e0c1c9a58811148903360b581ef05590116150899c802713e40c280a7008a0cec19f8012808b061427c81a302d6033404e82f7008a1b320d1c185014e13e409a81a32662145ca6c86eb0dda14ac1518dc907324d4a0d1c185026a031c18e86eb0dda068ca6c852b1b9213e4151c13529b214ac37584cb05ee0c14ac183a909e1068e09a831d0dda1bac1b880c709f2122c0a7811d09d60ecc39483570a15061627c81350b02) (q (ReplayFast.packedGroup 6 0x1dd40458137232206b60f39198826f00dc4aa41198ebe1ed40e3405b8282016c154809380521a0202fd67705da0bbc8e5405b805200040a0814d025e062c0c881f1060a09540d8852f05521a2c133805b0232024c00d8a0b0e96017a08cc029025e064476680391c5e37543a58e2c8127003443082930125016e8ab8019a2da079c8bd40018282203c009800128720064014824d089a1a2a00cc141101e03d40094001828e0504407813700261dd4045815905d206040a684fb0002467494591c7006e03ec00c844b0a2e4abc2ff80630495006627d802925724b142e28475078e1fdc36f812700b6018c8bf92af089a0a42000c141101e004c000844d119a050440780130002112c00881470282203c09b80130eea00042258029037618042268301029a1bac0ce80190e52000c16e86cd0bbd00660a0880f0dd60c340008013089600a40a381370eea27bc1e18601089a056409781f105220064003c52f036100060a0880f028e04dc009877502b20ba4035818106020534097819109f6145c1b893e90daa54ec2ff8313061a1bac263853d0a7e0064003800124fe464403185e901fb03ec047d3b707890066108886104ea08c405c81b3060e0d12003c211011e098c00c90df23660574a4b884d008a1b348e440018422022c035800100b6018c8ba808f04c60064890926902ba525c4268045074d0006174824b232a17a41e28801100a4c443d88795024e001c00080fd04c2461c2e48f4b07a211b42a981ad233e138498788150ba61a3c08c919a835b461c34e82b905c606b410c80b903364362130c90704c1092e01b80fb024e1e4c3ca878d0ebe20143c0859b032a0f148fe8851256106060a0814d028e13ec93d91bd232603ec172824b101e004c15392950302018c94f81270bd21e5440283c48303092c2718180854f0504125880f00260a9c226844b09c61e940148684849705040a6927b05ca051c8c991bd01f6064427d923100c2049c3cb87b9177a109c8de80610a2e0dc494a85f10a7a13442f681df038e0764930824b23f60a6433a85d102090b968de82e905da203c91842a7829a49ec153844b002659449f591fb03b248c2153c181028246f48b8805b029a49ec0a3812f00524a5c17282a722350b9694f929d00da3fa48c991bd1fca13ec01d80930b2a022494d85bf0bc60c94951850511020b944f793eb06260c3409b823112010c963828351123d06068b8814d24f60644192803b06520ccc2ca929b030208f21a8c797040b21241e941818e1a079c91893eb2872498410281808667050412643298076053493d83292462079c0ef929b0cfe4982194c06b01ea0222192d11b054e4a5c07a8141029a49ec0098673101e2ef2172c1e724610a9e25580e10052128c01c82d085231e943424093816602e4049834484c303d422b423d83e206c20c0c3cd1bcd010e29e804282db02a41a88a8682b744ac386910e81d705fc88d40d5a156078491a40bd817a17cc30b801313c603540a1801081ab406409e8010817b03ac05e90190286093205ec0eb01aa05e405e815b0be2185a0adc1f102b502f618282a503e218343f38169028605040998459017a056e0178510817b07c42848a3505c6523405e934281d704f412640d5826a0932067ce651bd60ccc6bd40bd830e056c979404383e252dc3bc402981d60644316812f03e20c140218141005219ec0d88255002209342a485fd017a27dc3ee87210d3a035416880cf071e1cd443d816d0ee21f445ba874b057905b654380ef8e962a5a067c27b152a2c1c57b8abf0656033a06ac043028e00a477780eb0cf602f4390823d06020c140a081f1013e58441f282a50ba61a740d88255002209342fe87dd02da152413d81910c5a04bc0778e2d109603543c4879b05222f22077c38f0e6a21e43c580d501de05963e882bd0e96096a077cb9d0e962f0206ac07d109603e407883b9017e26643ba40bd83e200a40218141002209547778147047a0c0418280eb032218b409783ab05c602f407780d501a235b46c59573171103566bc875502c902f61828191043a04bc18281910086051c0148eef01d608f4180814100220eac171824d0bfa07c40d885330a6214bc12a867b04f601f40c582e5054e02f409b851f0eea05b41d2829910c2098405f83250176035435386a50302043c73b42a785c64e0c153832581a202ea153c2a70d4a02ea153c2a7251a1a9c72842e585ca0344353939b0d4a0ee471b40298086050401482a9884e0932153c2a71b8e0ccc6cd42a786520c946fe41659a9e268cab98b8081df2b8c572875515ad00a60218147047a0c04075836b0552021c1538141060a07c412a80110c3e00a40ce865d01de1a649c18165073650620b2c16507d100a6326812f060a06440218147047a0c04075836b028200441d585d705c60e940f881b10a620aa4153862d0052278c50b81370eea084443483e88757174c98c436b8e42174c1b7430189960d5a154c043028207c415481b0854f010c0a082a700210b9695d92c107564a82153c043028217f4126423d808607c402085d501bf07f40d840438086037c0bc83f281bf010c07581f1047a19ec222825502f200bc1b88511291a04cc09a80df2d2108f602180eb03e205e40d8802f04aa0f04a46814f026a09bc837404381d606440f880490cf6) (ReplayFast.packedGroup 6 0xa74859407f80620a14018825700fe020ca4081b7267e19fc10f824301fe32f207dc2bd01ab1d3c12d4083a90244b203fd481225a020c38792c72042173c2f88169032601fc8cd871325120aec37c812f290206dc33f933f26ae090c06a408380624ab4041919b290244b496486f9034606dc99f9357240a0ab410984fd238a050c94482b7025e035433f82428107408c810808281ab18742e3819a8107064c03fc38102a900c601883ed04ba5a740f885f305ce1ecc018807f0106063c3d980d5025e02d206ac03100fe17cc17387b32d3a07c40db808381aa06c4041954481ab0fb411d90b6811b19d400c81050531020e0c68187016901fe3d9803107da01fc0c6818703460b4405a803880ff01fc9988031010619cc33f82d1041e05fc04685f305ce45f4b4e93310996491c565408d8062408c168817f0be61ecc00a969d03e251dc1f690210a2a151c235808d0e1e13bc590408d8b46185a041c23d2d3901fe10d969c80af002c00a94fd16ba02ca018c1b303b24cc40d280d52496065c02b81e100fe01547109277290a020c4a897030536468489a842329522764a0d94cf0bc247348c2803125920bd407d808d023103560d280d50366077c810969d0f66002cb3e824f091205e20d2c0d5036e06f40ec40d58366077c0ec90212662069406a92a4837b08ec94c40d584764a6433f80d524c5069647881f1037a0694006800b2672214c2d0840709ce0c620efd02d1fde173c34b41d9836642ac85f85cf0be607643bd840a83b3061c2e78eb520425a743d981f1001610341278489036106ce0d990b6838f17641f0840b001a002c4788853077d06d62fe94cf037a4ce400581a4836706d40d941bd84521d820dac603036a219c70b41b586fe4adc81081f1047e07d490241b38c0609620d6c2d705fe37a20cac8e70312084a053c0a724d506166528cd10e96334a032d2af00ca4a7a0c0c6d91d1d059e3a781b5199e3d345e3413798ae1d3c62d4129a17a4b0c1d192b2807b00f493f4127830a49b207fc355025e212a07ed357080e200c20485a10ef6075a063cdd506560cdc1988da51c56359418e80c70e1e28e2065c08f008503060c384a10a6e06c2047c255025614dc1a9808b825e5bd2034c02f028e0d5a021c2af008642a41c490ac80cb0e5485c405f83220b3a02dc5f10cfe016c95e805b0be219fc33d85f50bde492495992cb07420e2485e92a3029a3c9c4a684a9025e050412a955d23065b0418e805f04a60a4c67b4063852609c202dc0a10be219fc01781670c1617d402d82cf029a050418e81c1126a018619b832b1b69016e2f8867f005e059c2f7860b0bea0284167805b00c24abc3a180811655018627e83a1238248ec0a181e52505016e53c90b902861d0c8508e65066e37aa021c2af07420ec494a403da50e0e4c93d4031a496461412992ce804f0f0c09483f1023d00660ce83e71811002645e91be800305040008037073203fc0188009003211443ba8029004e47f40f98914804f21bca4680af06cd00660048031003200040a0803707320ce40099485101e474c0f99238801300c400c8001028200dc1cc8339001200f4a4280c1248500260188141000200dc1b885410a2e0e6419c80ff0082051c27d87ff00d6203c044802705d2022c0044035857235da004c04323864664901806301f6065401a80088087010c0f991868087179402181f32349010e03180fc806305040008037006200640a0814d0026203c913403d8282000401b803188a2093200cc001006e053400c803124fd00de020806d088e0222018c04103e200c4044806900da0ce40f392aa8063079c48a4019800205040a6841107320ce400c806123750066000814108220e6419c85ed00ca051c27d801900620f14a4281e703b2480a018c2ed037a20143ca812701f617aa00cc001028210441cc833901fe17b40328197029a051c27d9191250e03ec00c83c50eea20240458769006200d40f1910f23e25c0c92b401986724a1c1d4839d036e4a0a000c141029a062c0c0805b00320ba4047803700020e4c02182ed250e19fc33c867324ae4bbc944928b007a032c8b64043a376470c33f81df2365000601b814d0282000400c808f00be016c09b82ed1e923d1c02191be826f00dc0a6814100020064047805f00b63f347e5804324fd00de047801900b606040a0814d028e13ec225845501fe1dd40458037237e0bb493f4037832e01942f683c5100200dc1768060806f46448dd803701f61d7a047c05b000206040a0814d09f646ac913808f0896115491b92430bca018c2e1870d078a201c102408f800200640a69227028246ac17892491f123e1c174805b030204bc02192370726490c33f81b70cf248640be9245007a43dc23d82d08087068c021401980b600040c08141029a051c0c584fb0032462c8d5922701f6023c00981c724860e4c91b9651018307cc8ea408f8896115491b92430bca018c047401980b605040a680192376030422a80608183016c0a08019029a46ec000818b0026071c030c1e72385010e021850a8033065c02d80010302051c180814d0316064427d80610366004c0d68137038e2bbc9778c21018200620e3c67f0ce64bbc139927119ed06b68c881ad036e19fc4e583cd231906ce030819700b606040a0814d028e13ec225845501fe)))) (q (q (ReplayFast.packedGroup 6 0x236c99c8015016a037c2d1846b0a160db41b28377000612d413c878f0bbe58fc02a40df8dca4ce400580150a0a4cc4002821b03e205a440d81b90a161894077952913aa1a0c018827b015603363988e2681572cc454a81c315c9024e00080930e2600a433c80110cfe064433986110c16086c02682d103e204bc00281430156027c1178019020a02e4b1f80cc812700440c8821b009a0b44002809324f602ae0bf8b0116621d2c59940938022004c02680290cfe0644049871b01c2037c05540e1a7d651dc0a794932d21024e01481a30c22182c0088013009a19fc0c8819b05e60674152818b0ce619e4097870f012614f42a2862904de038499d947702ea002c0a783c9052e5a42070c0290cf200440188191009a001405582b3079a0bf2049c19d03e20064082882f2c7e14140b140298022013400981f1032200a40d880010a5e01243058611012608940cd82f3011a085406fc3cd15fd024e0a18416809b001410d8011002601340008191027a019c0499477015607bc2e384cb055a242427940ab83e257f4308821b0022015400380748127050c38f842b062a03cc99f906e809b000400880130322019c10d804d00aa024a026c04d029e07c4002821b002207bc2e393bb09960834a6c811b266205ac484906e812701340c8818b029e07c404f812f04360044009877f01261844003821500ea19cc3d993eb016a58e410780ab0792044a055d3872d21001e305867f000e0232049c71f0e4203ccb77949320dd013610d801100260d2c0338149056201540c5804c80ab004401496550cf219f4093404d80220d2c0f8809f025e086c018804d0e26182c308822f0a2e0b9c99c808d0459013600881490562004c1a5806706920c8c0f8809f043604bc002808100aa01349988b2f2e1a03ca02acde913aa2f241c183cf0fde1e6c0558a03038638da026c1170e66013408b8deb00aa026c12d802701ee1e1c3c492db0f3621544e94027817e009c4894055821a2e7a026c9d50e960f3c3f8878b01ee03e405f8a0b01360af4013c3750526060a008c1f101ea04240138093025e00a40c5800102860f6c0bc8255049a004420e804d0c2a04e4230809f0e224f1c340948d04ce389c419882300aa0384072873100360dd405c81dc809b064407a804c8127064407a802702f20c1404983430439024e0138143064600040c580f5060a00a409781910126086c1a486150272118401786810022523413d826f0cbe1b5413680ef01be064a077cb01160e206456b40df93aa037c0778a9481bf0e0c1e787ed10fe231c595409381ea05c2048c1910359009e07a8191004e1854026c3050359012e025833706562bd2025cb05065e2ba2013c00101ea07c40eb8049004e053c09a85070122012c026896120dd024607a81d70a1e141c024830503e217642ee83ff038a024417180d112c2389a025c1f101ea037a013c0f500020124025802f004d012e10d88630389009e0f88255027a07c428a800101ea01240bc804b294e103c2d189e3004e024c335826501ea00a4345409381ea024a013c029025e009c37a41738bb203d44ee869126320c143774131a2621c1c895410b8262075c42b80490852064437c812f00b20b3cb658277008e592ca9c81ff0676060409b80d5857a03540854137a1f6415c0f491388263075c02484290322523437c80912d9617644318277047224641de85f92a72062c0ff82f70d120e7c1f28e3b0a762a6414c411781b20632073c55d0ab638b206cc19101b2007c0c58c3081b3007c06c818b026d036600f80050316036200fc12f0322007c16a8b9e803f06441668117025e039c0ff80b903220ee40ff82c30956007c2c2879925b621540728131029a4142098c1ff194a00146f3815b0c1a00846a894ad034e0cd4872402185920eba00fc1090ab607fc0028729077615fcab7874f0f321e6c66792db0fde3c040cc8e9910aa0a541918d2b024202fc17b802f003e14dc6bb8861073e088401081c92c9e04c4a13934311f1039e0b98191022e0eec2bf84ab035a0b341dc80a50c2a06946f483832ade1e643cf879b25b621fc3e387ef10aa039c00d83cf06461c8438f93b90daa0dd43a28cd10cbe1a04316802911c608ac47c9375289e06120d2c615014a1d2c6ad891d1a0e1e7c3d187c710fa06941498ca50c6a3d0468b869d2b4635420d2c6150d1607e41b580290cbe0d0c16788871b25045e06182fa82171d3c57f40d98e963162036c19100820534036833901b21c82036c14d028e045c036821b059e095429b802f008205042018ed906821abca9a80892b0a1fd4035810b03820c7438f860b0bce02341bc8067033726b457f410b829a051c01783410d5e1a7412a8ed909ae04bc0df8573000a1c3c1b7844104f6066c0d28a0b06ea0f9c1c2895b0d0218b410389d51cce157439a887b10fa1dc43b98665079e0adc0858c1c834b00143a5801b06ea06160c281a71af1066e0a6812f037e001457f891306ea0f9c5ad86810c5a066c3e88de883370384511406d80da00042124197899a1a441a041178082200c8d1840b0d7a045a0c9c8971551063671783b916550466a0a829304f20e9418540b79d56406c05b8fe481ff0a0c568408385c20b8c1cd94a480ff0624492403180fe020c01883a1256d00c6018807f053a4aa2041c07f0062) (q (ReplayFast.packedGroup 6 0x5214ac2811d2952053a01dc03b009a4f4401b800110ce109421194a9001616840a7840d023a13940b58a22809b00ec00082cf009a4f3c2f885f500b601c40a081f6809b0004167803b03ae01040a08147011201c40358227081a065c37785f70d121a047758a228077000416782cb012e010c1db8141028e01c42f880138c2e173403f901909ea0f8c06883371345004698982df284e34d2001c04d0006000404a8013012e062c9a084410076166400880892d82013c02a8270809f004c001803b009a025c2cc8001012a0224b60804f00ab0a4c345404f802601340018001012a00ec0c5934101125b040ff804f088101463a58912809f282c3a3801a809b004c01d8003009a59f406580130076000404a80b501110136009804d1e4e01a2026c01300220004027804d028e00a2027c003093a032a026c0130282000c008804f032200040f78213009a0de2027c05b279e0a02026c00103de084c001801303164d0401d94310022053418e81c1059e026402540478292050c0388029832e113a00ac5f507dd004e000800300861664009804703ae59f42478011012a06440d681ff08b623bc05980150bde016c3434015835a1acc0ff804303ae173c0d08019037619d4053835b25022bfc1aa874f04fe2b3a008c003000202540c8801504aa004429b96c10116010c0eb8599008e182cb3e94450052198435781d3058e20a2014c1d70c22182c04680192c7e029a00ac0b50ffa004e021881303ad00460c5802f000609540958653015e02c403681d72cfa3b6429a80110cea004c13580d70eae0524b484013800601b412a81d72cfa3b6429a860b030e00bc00a80130222074427987152d21005600180a704aa3b640eb8535005e064404e87570cc20524033819b23e207b4850401380da029c76c81d70a6a182c0c580050322004c4b7944b09da005457f83690e9603fa00ac081051e37a4489875a802701ec0a196908023075c308860b04aa14dc0c5802f2e0e240c08282930b6e0f2c06b81cf068204f403d81108007000404a88f70002025400180b50849000e329800128365a74340400183e209540978015002200a41f093570002004c203800313c60162015c21f06a900a6000804f032200ac07d802880570644001804f06aa0b44014816d14ad00a6008804f0172132c00080150006004c0f8802b009a4eec162814302b500060018029009e1874000404f83de05e4265801500224cfc001801303e20dcc0278341063204f42d0851327760bac99c81b5016a0d8c3c7404f83e2132c0f7837302f24cfca1585d900a220b4006878f06c60d940e3828d10160322000c029017200ac00a80110002132c99f8003002607c402693bb28220b140a1933120dd0136a158051001a07bcae685ab08d63b8a015c4cb0022000c00981f106820c6409e85a50b421bc49dd4029802a00441f0965505be101c2d0840900164d5c401933f0006004c014861d069e074c0688e268053004400a84070b42102400593390022004c00a840700060f84b2a82df0b42523c0f887e702865a140689130802b000c0088013032200a400a8067164d00560268011005606dc09781ff0172064400a8003002601541688355009e2a1c58080a901d5015601480110322004c0334029802200a4026800101e64cc40158189032207fc0db801500060154093873926260ebc33b953906ba0d8417382790531013e3a7832d152d01360008011005201340938003014206b2026c0110006004c0c88067043900a6000802b0cf2005400181f1009a068c01489250e7200cc34986910a2100a60268015000607c401485cd146a26e4364402980560644008804d0cf200c415987311bd200440018015005606dc33c867f009a013c268807500260f3416081430052145a027c03105661cc40c8807506e2050c6f483cd0581013601586790006064402683af035901360158191002204bc99d9477002a000c009804c805700540018011002604bc015800100861ecca3b8191017a0136b1c834d029d00ae0008048802b07bc26584ef0006004400981f1002a0b1434880298be21bc200ac1ef099613bc18080030022004c0f88029002a000439480b70a8e04f42b8822e80530c041cc813f01e50056180811d000607bc26584ef1d26004400981f1280a4ce405b8049002a04cc4eb81b705d64e8446c850a8007004410d800303de171c2658001005600a4180815f01e6046c998816b20dd00ae002821b03e218441628909063100a6008821b000600ac99f81f100524ce437289af277500ae265800b00a210cc2054029800600040088013073200ac1bd8143094d000e026812f000a086c00880130006200c9ab933f07c2102420396550e42030c00585a10062074c191834901de062c4ea80cd16622a5457b8ae5015616bc69c40038022024c00080f30006050c3db40038022024c00080f3266207c4097809f00061c7c390814f0dca0b6a001c18b03220044049800101e600a410d804d05a204bc00280130692000c38b804f2c2216842ed803105ce4ce405a80df04f61a0c12182a101c206ac61440df81e64cc4168812701be0a4c07089d501561d2c31a8ac081c32c1c31a8ab081bf0cf457f80ab0e96282c4194003869200a40d1818b03220044049800101e64cc405b804d025e086c00986e50e22) (ReplayFast.packedGroup 6 0xc5401b4015829e1c4c1bc40138cfe19cc0c8801500260b64b1f40138cc258fc1e181768023000c00381b70012468c006818b0016034ca408f27031d00260c5802d0322000400180072d3a19fc3398679012a06dc0048163004e004c00d81ff086e03a401c40098062000c00381a30322002437c80010cf205340a08011035900c601681910002000c003969d0cfe19e404a81b700ce058c937926102fa053431c910324ae11ec0a08147018d00b600486f90002000c003867f0cf202540db8031032200b2018c18903fe0ebc05c9621005500b637c821c8057090c015402780121be40008003000e5a7433f8095036e058c13e801301ae07fcb5b8245016a0fac8314013817203a416190508013004c0008003000e5a7433f8673012a06dc0c8818b006a002406b802d02fa01940b1906304a2009c1478522805b062c0018013006a002406b80070c160004b4e867f0ce619e40db802d007600c40b190512d6e0b4423d90a88077054c1218147029a2414089839b0fb500b60c8963f02c60534b7894a5005a478a004c0070c22182c002818b0322000c000969d0cfe19cc33c8095036e006c01c8273086e00240a0814d27060f0c0e6400982c64144b5b82bd0356002201cd2ef25d200c40b19051044600e415e800903aa00ea01cc24328b23ce201ac18b0322004c0008003000e5a7433f86730cf202540db8de7006a006c01c92ef25d2058c8288eab02ba06bc6934039800606dc0008095000e19e4339867f2d3a004c0c581911bce00d400d8273086e17d430e861720a217442e6807f044e05040a3814d035213d4171804506f100d606b82711a5645941438b268027000400180072d3a19fc3398095036e01f40328163002602d40c8818b27160f640718251004f06dc05c81ff0cfe19cc33c801b15a2148c3a5836880373b7405c820b035e041c51d401380fa000c003867f00025a740b180e90cf20924009942705660b7c3988b288027000c0db807d000e19fc000969d02c603a4168867300ca19e4124801308f62cac3a192a2802744cc3a18b2a800f00040018095036e001c0099425084a02d400d81910316009c01a8081164d00d68288de7057e087417c80a5046e2f7a013d4cf284a009c85e87012169009e4ec94cf10ce0df4961917b22561b6c36b80dd15f20a2c505401b800606dc000801311e250941678b2301420e1c09340138002017c00980070002000c04a81b70316006c0c8814d007a009c6f383cd02c205f4977838b085a018c30e4027836e06b40ff80b901aa0e2a00dc013000e000400181b700824cfc20585d9044e05040a3814d00b204940d482e3006a0702009c18b0026006c040837d2169006e0098003036e001c0008095095638ac62b8bc7056a156c0528de72d2e1e7c3c5808107e9004e00380011646004c1c881288027000400181b7000e03cc99f82271c36101c0cb86ef0bfe486a003c001000606dc00380130e3e1c84a6780f3267e50ac0a7831520dd004e00380010692004c0798867084a108c00585a10372486a009c34306920d2c00380010006001447381b700261c5c00d88ad0815006e38b933f00164ec490d401391e24cfc13685d90816062c71d8ad3024a004c1d18a7880272b4c0fa90ac800f053400181b70e42001c02094e48013096c16881571561001e0018001284a062c0c893b90e3e02540db817d25de10b400480070cfa0c0c1c58013086e54ec002801b14161d2c0138afe802700140db81fb053e06dc16880e1068e064a003c00300020254a12819103160024977842d036e05f40a093b90e421c7c0b086830ba6001c000800511ce147c09685ff00ce060c54d801b14162bbc3a5812303b62b0a004c1b702fa4ee4390871f0cde19dc2fb816100120d64121815313b600fc0a2945e801306dc003c3472c8d000e0008009002601b40a68003012e0c7c38f40038012062c00992ef029a01b40009421076e023c3088147028200140c882cf000619ec18780070b66045c03891970e1e0f5c48883e301061cc415d8de90656352a003c67b0c22182c0468537000d000e0048013029a01b40009421076e1844305814700060ecc0f5805d120a52941cd87db033a147c4d84013801200140c880030002004cb4e803904aa557433d8653014e075457f82892d6200ee3a58abe80730024009800103225a74021818b005e025407e91a302aa4cfc18485c706824ba429d86af0e2a1c3c08b82391c76216c01bc6110c16213c002944b062210c444d811904e9004e004800103ae012443394cf283623c438b871f0d02194c7a2921a80130644000800300120534009969d009201344784013801205340eb804300020644167801326ae045c0234013801205340eb800103220b3c00182a304aa0874aae867b029a029c00981d70086062c52f80ed25d2011cb3e400983220022009d12522420e848284009800200dc16580370086051c1db8097001217d40094009806e010c0a0800301820edc01d8001059e00e418e83d500960e241dc80091b220cdc6d54039800600dc04b80c10086051c0a083b70be2185c2e58039018d00de01d8001006e013c99f805503ae0104401840b01121fd42ec806b2b3e02ec13482b915ba0ee46b24055a67e3c9c9e785f500b65a42027c003009b0a8c0d640378002219c9e8803720de))) (q (ReplayFast.packedGroup 6 0x240c5819117f21d2c5f4400f880a0a62005c007000618540e2871f025e000442b84470bfa10ac993814f002e2b6c8374009825e001c0028bc90016003400380050012029471640098012064400380051bd100260078011001a001c002800301ea0024005828f07060eb430a800101ce5a5c3cc879b25b61fbc7d794e11a860f3c6db8d2d1af20c8c48d86c304ee0712007c12f000e00145e4400b8012000c0038615000a062c0c88011001a03d4000818704aa14dc50f800b001e04e4252868104f6099c0098293046a00741238fcf0f561e2c078807d2b2601e441940138006001c30a8191025e03d400096c12852564c0a680c50531003e0018001000e287c00480f5005e18540028011001a064432086530b3a003c6688e67030e37a46db8faf1b7e1e9c6bc879b1da23be4728400f800e000c30a8001143e19042ce8653001200140c8800d025e003a005c0030002001c50f8255001218540028191001a04bc07a809b2aba1904329859d0016003e5d38b43172e085c101400b81463342004c18b000e001462c40078012001c0c8800b001e375400980030322003409780f5014a03646f481ff01724492009c1911bd5003e39781ac801706440978007173d0026005879d0faa1e7c3e38009000e00340c881ad03fe0a8c22d93f7194a026c34e8c951aa1002e0048007032204bc0058b9f000e003400180f503223e941c68ef9001e37c449e8254801f001c001819101ea0bdc49e8de08017062c0c8800b18762fa40ff8114801706446f58191025e002c5b081ff0825002e00887250afa002c04d8e87001e061c008800301ea06440ff864f27ee321c0568151194d003e0c88de88017000c07a819105461d1c19f893f195d002600381911bcd001e0c5800303220044006812f01ea000404881ff042e003c147802b0016001c191814d0292050c1e787f10f7a002405c96c12716193c22d957127ee008ca9c93f1069a4c9c0378e3d03ae01c407282008013000c048818b001e0024005c12f01360a8c15f4007800e000c04880130282002c0c5800f0056004400681ff051e06240978001003602e4327845b2ae24fdc50f803306be0d7400c869103820c6c14a80148037000c048800f0316002607a82a3224a315c00f8e64800f000c04880130282051c03e800b0316003c0158191002200340ff828f01ea0bdc29b812f042e00bc0c480010fd652542788341017218741ff86b3000e00241f3801b0786072c18b8783017e03c43c3878b25b61fc47e78015079d006e37980610381004e00580030322003404881ff051e003c07a82f70a6e062c097800103ae1164309860d00260fe405c861d003604f401480270012035c1da401b800604bc0ff80b901ea11640eb9103029e19ec43182de80270244001800b01ea075c30680210316003c015800d03fe0a3c17b8573025e004c1519571013605bc06d801a80570eb4629401b803205ec5a88c190386314200cc2170f4e4b6c3cd87ed00e60f3c1988d7f1df22e22009c0910006002c07a81d708b218340108613001e07fc0c5800d025e02e420792e9047208240908015075a004a00ac3311831004e008809103fe003c0978fab0f4e1e6c0b389c880170244009800301ea0bdc000807900164f440a5906e8017000c07a809105ee14dc0ff8191001a04bc00080150092228ca9b861314e201dc010801700165b0452f814f0cf60a6408f82410031005600180f501220bdc03c8191002200340ff828f001e14dc0978217005e062c000807d010a021c0a38141089a040c47c86810d120c74327829913aa02e430e8015017e21843c188fe802b03c43c3878b25b61fc47e78c1f079d004e0ff8189000603d4b10886f075e0084a2688a2801f000c04881ff00261d3c07a82f70a6e062c0978001001e4ba49d182a3057a00549e4801b066e184c00485b3221e05344d981a1058d00560ff800303164ba409793a301ea183452d815b04c605344ee81370e0244aa007c003012207fc009874f01ea0bdc29b802f032204bc00a801b0cd21a0432780b9057a21840ad814d0292050c02481d7001e0f7c20f84008037000c04881ff00261d3c07a82f70a6e00440009375201a0cdc00d93f10bb20024359966f081e1a0415180572852075c0a681410381006e00180f5000240349ba81ff025e0b7c22d966f01720af4163815a802b000c006809103fe0a3c009874f01ea0bdc29b81890002184c30680090b66005419b801b0de6509c0cf83c305be0d84336867b04e9006e00180f505ee14dc309860d00120084008800d0322000400d814d069a050c1e182ab0642215c03880e514f1009e2d981a1271a0d7c2dd401b8006004400680f5004e0704947844d0035009e001860d0042003407a81910282006c067928e80371c0c85080e5250500560c480110002459433d867505be4c4ca13835d06c209e442b806f0286409c8c140138e9e062c006819106b6290c06b829922c90046000805e801f000c07a80490002042c0b98130801b06441934009872e0062003c2990201000e0018001000e19e40ca8003000e19fc33c81b700124cfca408011001a1be4015400d8022000c00381b70012468c00693570316002c069867f0cf2594c99f94810486003c79381550b9e0004b4e8095164e246c0098191002a04ec33083432d22) (q (ReplayFast.packedGroup 3 0x21ac252944e8013001c00180f5038a176430a800b2b2601f41b7871f0d3a4ee4004818b03220034000800f0022035c02e8013004a09a2009c0511415004613d80090006001c30a800503160644006812f01ea000414983e70d0218b447186f711360f0c13c80bf02ca00445aa874b168d0046008874b179500465d4825b021d003e003800301ea07142ec861500160b4c0fe81b10ae614dcac9814100fa0dbc13d869d2772002401780050316064409783f90a36593c3ba800f04660a4c1f386810c5a404c43080bf00222e7c3a58c0d04d100460c8800d025e00241c780010aba1df439a887125b600447e38bf08023) (ReplayFast.packedGroup 2 0xc003861501ea0004002846111f2582a002c007000a0d24ac2800301ea0534ac983430c2a0fda002c003000e18540028191025e03d400081c50e3e4ee42ec836f0016564c169815903fa06c429b8539001a0024a1c953b04be252c43486810526150ca2783a4801b17640fe945f00a6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36240 : (runProg 6 (evenMask 217) (s36240,get4 s36240 0) p36240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2753 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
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
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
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
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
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
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [12] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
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
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 43] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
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
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6631 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h20 h39 h44 h64 h72 h76 h80 h103 h108 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u84 := (R u20 Z989 20)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36240 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z6578,(R u1 Z5 1)⟩,⟨(R u20 Z1014 20),(R Z4588 u127 127),(R (R Z7539 u44 44) u108 108),(R u20 Z1014 20)⟩,⟨Z1753,(R (R Z5227 u39 39) u103 103),Z1753,Z1753⟩,⟨(R u113 Z2617 113),(R Z5752 u127 127),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3881,Z6808,(R u20 Z160 20)⟩,⟨Z1204,(R Z4754 u72 72),Z7699,Z1204⟩,⟨Z1947,Z5428,Z1947,Z1947⟩,⟨(R (R u120 Z2887 120) u128 128),(R Z5867 u127 127),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4188 u127 127),Z6974,(R u65 Z446 65)⟩,⟨Z1390,(R Z4852 u72 72),Z1390,Z1390⟩,⟨(R Z2211 u44 44),(R Z5531 u127 127),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3057 64),Z6122,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z776,Z4416,(R (R Z7155 u44 44) u108 108),Z776⟩,⟨(R u29 Z1502 29),Z5116,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2409 109),Z5640,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3384,Z6416,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3718,(R (R Z6634 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z1108,(R Z4618 u127 127),Z7576,Z1108⟩,⟨Z1811,(R (R Z5250 u39 39) u103 103),Z1811,Z1811⟩,⟨(R u113 Z2713 113),(R Z5787 u127 127),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z259,(R Z4002 u72 72),(R (R Z6832 u44 44) u108 108),Z259⟩,⟨(R u29 Z1261 29),(R Z4775 u72 72),(R (R Z7751 u44 44) u108 108),(R u29 Z1261 29)⟩,⟨Z1972,Z5454,Z1972,Z1972⟩,⟨Z2952,Z5990,Z2952,Z2952⟩⟩,⟨⟨Z512,Z4246,(R (R Z7002 u44 44) u108 108),Z512⟩,⟨Z1412,(R (R (R Z4876 u39 39) u72 72) u103 103),Z1412,Z1412⟩,⟨(R u45 Z2302 45),Z5556,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z6182,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4460,Z7278,(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1535 93),Z5141,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u113 Z2506 113),Z5670,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3456,Z6454,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3773,Z6704,(R u65 Z65 65)⟩,⟨Z1143,(R (R (R Z4646 u39 39) u103 103) u127 127),Z7610,Z1143⟩,⟨Z1837,Z5275,Z1837,Z1837⟩,⟨(R u120 Z2763 120),Z5809,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z302,(R Z4042 u72 72),Z6871,Z302⟩,⟨Z1329,(R (R Z4812 u72 72) u127 127),(R (R Z7820 u44 44) u108 108),Z1329⟩,⟨(R u120 Z2070 120),Z5475,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨Z2988,Z6034,Z2988,Z2988⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4336,Z7060,(R u80 (R u76 Z596 76) 80)⟩,⟨Z1446,Z5058,Z1446,Z1446⟩,⟨(R u109 Z2324 109),(R Z5580 u127 127),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3209,Z6258,Z3209,Z3209⟩⟩,⟨⟨(R u20 Z942 20),Z4506,(R (R Z7370 u44 44) u108 108),(R u20 Z942 20)⟩,⟨(R u93 Z1582 93),(R Z5164 u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u49 Z2524 49),Z5699,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3527,Z6496,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3833,Z6740,(R u1 Z102 1)⟩,⟨Z1179,Z4698,(R (R Z7645 u44 44) u108 108),Z1179⟩,⟨(R Z1870 u108 108),Z5296,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2802,(R (R (R Z5831 u39 39) u103 103) u127 127),Z2802,Z2802⟩⟩,⟨⟨Z357,Z4154,Z6946,Z357⟩,⟨Z1356,(R Z4833 u72 72),Z1356,Z1356⟩,⟨(R Z2159 u44 44),(R Z5498 u127 127),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3028,Z6070,Z3028,Z3028⟩⟩,⟨⟨(R Z693 u16 16),Z4370,Z7108,(R Z693 u16 16)⟩,⟨(R u93 Z1486 93),(R (R Z5094 u39 39) u103 103),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2357 109),Z5612,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3320,(R (R Z6376 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u20 Z995 20),Z4543,Z7503,(R u20 Z995 20)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5191 u127 127),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2575,(R (R Z5725 u39 39) u103 103),Z2575,Z2575⟩,⟨Z3591,Z6540,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z6592,(R u1 Z18 1)⟩,⟨Z1065,(R (R Z4592 u39 39) u103 103),(R (R Z7549 u44 44) u108 108),Z1065⟩,⟨Z1760,Z5232,Z1760,Z1760⟩,⟨(R Z2649 u56 56),(R Z5760 u127 127),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3886,Z6813,(R (R Z190 u72 72) u84 84)⟩,⟨(R u20 Z1212 20),(R Z4758 u72 72),(R (R Z7713 u44 44) u108 108),(R u20 Z1212 20)⟩,⟨Z1951,Z5434,Z1951,Z1951⟩,⟨(R (R u120 Z2891 120) u128 128),Z5956,(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨Z478,Z4206,Z6982,Z478⟩,⟨Z1395,(R (R Z4858 u72 72) u127 127),Z1395,Z1395⟩,⟨Z2231,Z5535,Z2231,Z2231⟩,⟨(R u64 Z3065 64),Z6130,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4422,Z7215,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1506 29),Z5124,(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨Z2435,(R Z5646 u127 127),Z2435,Z2435⟩,⟨Z3393,(R (R Z6424 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z35,Z3735,(R (R Z6644 u44 44) u108 108),Z35⟩,⟨Z1117,(R (R Z4623 u39 39) u103 103),Z7582,Z1117⟩,⟨Z1815,Z5256,Z1815,Z1815⟩,⟨(R u113 Z2726 113),(R (R Z5791 u39 39) u103 103),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z267,(R Z4012 u72 72),(R (R Z6841 u44 44) u108 108),Z267⟩,⟨(R u93 Z1292 93),(R Z4782 u72 72),Z7771,(R u93 Z1292 93)⟩,⟨Z1976,Z5458,Z1976,Z1976⟩,⟨Z2965,Z5998,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z541 76),(R Z4251 u127 127),Z7011,(R u76 Z541 76)⟩,⟨Z1417,(R (R (R Z4881 u39 39) u72 72) u103 103),Z1417,Z1417⟩,⟨(R u45 Z2312 45),(R (R Z5561 u39 39) u103 103),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6206 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R u20 Z896 20),(R Z4467 u127 127),Z7320,(R u20 Z896 20)⟩,⟨(R u29 Z1554 29),(R Z5147 u127 127),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u113 Z2510 113),Z5675,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3463,Z6462,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,Z6718,(R u65 Z69 65)⟩,⟨Z1147,Z4655,(R (R Z7616 u44 44) u108 108),Z1147⟩,⟨Z1850,Z5280,Z1850,Z1850⟩,⟨(R u120 Z2771 120),(R Z5816 u127 127),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4047 u72 72) u127 127),Z6890,(R Z323 u39 39)⟩,⟨Z1341,(R (R (R Z4818 u39 39) u72 72) u103 103),(R (R Z7825 u44 44) u108 108),Z1341⟩,⟨(R u45 Z2084 45),(R Z5480 u127 127),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2993,Z6046,Z2993,Z2993⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4342,Z7082,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u76 Z1455 76),Z5064,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨Z2329,Z5593,Z2329,Z2329⟩,⟨(R u64 Z3267 64),(R (R Z6268 u44 44) u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨Z979,Z4518,(R (R Z7380 u44 44) u108 108),Z979⟩,⟨(R Z1604 u127 127),(R (R Z5170 u39 39) u103 103),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u49 Z2532 49),(R Z5706 u127 127),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3533,Z6504,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3856,Z6745,(R u65 Z116 65)⟩,⟨Z1191,(R Z4706 u127 127),(R (R Z7653 u44 44) u108 108),Z1191⟩,⟨(R u109 Z1917 109),Z5304,(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨(R u120 Z2820 120),Z5840,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨Z365,Z4162,(R (R Z6952 u44 44) u108 108),Z365⟩,⟨Z1360,(R Z4838 u72 72),Z1360,Z1360⟩,⟨Z2180,Z5506,Z2180,Z2180⟩,⟨Z3035,Z6080,Z3035,Z3035⟩⟩,⟨⟨(R u80 Z708 80),Z4384,Z7113,(R u80 Z708 80)⟩,⟨(R u93 Z1490 93),Z5100,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2361 109),Z5619,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3327,Z6384,Z3327,Z3327⟩⟩,⟨⟨(R u20 Z999 20),(R Z4550 u127 127),Z7508,(R u20 Z999 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5211,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2587 49),(R (R Z5730 u39 39) u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3596,(R (R Z6544 u44 44) u108 108),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3690,(R (R Z6604 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u93 Z1082 93),Z4602,Z7564,(R u93 Z1082 93)⟩,⟨Z1765,Z5237,Z1765,Z1765⟩,⟨(R u120 Z2665 120),(R (R Z5766 u39 39) u103 103),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R u65 Z226 65),(R Z3982 u72 72),Z6821,(R u65 Z226 65)⟩,⟨Z1229,(R Z4763 u72 72),Z7718,Z1229⟩,⟨Z1960,Z5440,Z1960,Z1960⟩,⟨(R u113 Z2921 113),Z5974,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z489 76),Z4218,Z6986,(R u76 Z489 76)⟩,⟨Z1403,(R Z4866 u72 72),Z1403,Z1403⟩,⟨(R Z2236 u108 108),(R Z5541 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3082,(R (R Z6142 u44 44) u108 108),Z3082,Z3082⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4434,(R (R Z7241 u44 44) u108 108),(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1510 29),Z5129,(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z5654,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3422,Z6432,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,Z6660,(R u1 Z40 1)⟩,⟨Z1124,(R (R Z4630 u39 39) u103 103),(R (R Z7590 u44 44) u108 108),Z1124⟩,⟨Z1821,(R (R Z5260 u39 39) u103 103),Z1821,Z1821⟩,⟨Z2752,Z5796,Z2752,Z2752⟩⟩,⟨⟨Z292,(R (R (R Z4018 u39 39) u72 72) u103 103),Z6857,Z292⟩,⟨Z1309,(R Z4802 u72 72),(R (R Z7779 u44 44) u108 108),Z1309⟩,⟨Z2045,(R Z5463 u127 127),Z2045,Z2045⟩,⟨Z2976,Z6006,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z546 76),Z4318,(R (R Z7019 u44 44) u108 108),(R u76 Z546 76)⟩,⟨(R u20 Z1424 20),(R Z4887 u72 72),(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u109 Z2316 109),Z5567,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3169 64),Z6216,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z927,Z4478,Z7332,Z927⟩,⟨(R u29 Z1564 29),Z5155,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u113 Z2514 113),(R (R Z5681 u39 39) u103 103),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3489,Z6472,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3816,(R (R Z6724 u44 44) u108 108),Z88⟩,⟨Z1158,Z4667,Z7633,Z1158⟩,⟨Z1857,(R (R Z5285 u39 39) u103 103),Z1857,Z1857⟩,⟨(R u120 Z2775 120),(R (R Z5821 u39 39) u103 103),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z347 u72 72),Z4132,Z6903,(R Z347 u72 72)⟩,⟨Z1347,(R Z4824 u72 72),Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R Z5486 u39 39) u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z2997,Z6054,Z2997,Z2997⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z4358,Z7095,(R u45 (R u29 Z628 29) 45)⟩,⟨(R u29 Z1470 29),Z5070,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2333 45),(R (R Z5600 u39 39) u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u64 Z3274 64),Z6354,(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩,⟨⟨(R Z985 u84 84),(R (R Z4523 u39 39) u103 103),Z7490,(R Z985 u84 84)⟩,⟨(R u80 Z1638 80),(R Z5177 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2552 113),Z5710,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3542,Z6512,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3873,Z6794,(R u65 Z126 65)⟩,⟨Z1196,Z4724,(R (R Z7669 u44 44) u108 108),Z1196⟩,⟨Z1930,(R Z5311 u127 127),Z1930,Z1930⟩,⟨(R u120 Z2870 120),(R Z5846 u127 127),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4178,Z6959,(R Z374 u16 16)⟩,⟨Z1370,(R Z4842 u72 72),Z1370,Z1370⟩,⟨(R Z2184 u108 108),(R (R Z5513 u39 39) u103 103),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z3047 u127 127),Z6090,(R Z3047 u127 127),(R Z3047 u127 127)⟩⟩,⟨⟨Z722,(R (R Z4392 u39 39) u103 103),(R (R Z7130 u44 44) u108 108),Z722⟩,⟨(R u93 Z1494 93),Z5106,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨Z2381,(R Z5624 u127 127),Z2381,Z2381⟩,⟨Z3337,Z6402,Z3337,Z3337⟩⟩,⟨⟨(R u20 Z1003 20),Z4556,(R (R Z7515 u44 44) u108 108),(R u20 Z1003 20)⟩,⟨Z1733,Z5216,Z1733,Z1733⟩,⟨(R u113 Z2603 113),Z5736,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3617,Z6554,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3710,Z6622,(R u65 Z26 65)⟩,⟨Z1095,Z4611,(R (R Z7571 u44 44) u108 108),Z1095⟩,⟨(R Z1791 u39 39),Z5244,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2681,Z5780,Z2681,Z2681⟩⟩,⟨⟨Z244,(R Z3994 u72 72),Z6826,Z244⟩,⟨(R (R Z1248 u72 72) u84 84),(R Z4769 u72 72),Z7743,(R (R Z1248 u72 72) u84 84)⟩,⟨Z1966,Z5445,Z1966,Z1966⟩,⟨(R u113 Z2934 113),Z5982,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z499 76),Z4226,Z6993,(R u76 Z499 76)⟩,⟨Z1408,(R Z4871 u72 72),Z1408,Z1408⟩,⟨(R Z2240 u108 108),(R Z5550 u127 127),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3100 u128 128),Z6152,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4443,(R (R Z7272 u44 44) u108 108),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1530 93),(R Z5137 u127 127),(R u93 Z1530 93),(R u93 Z1530 93)⟩,⟨(R u49 Z2493 49),Z5660,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3451,Z6440,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3763,Z6668,(R u1 Z45 1)⟩,⟨Z1135,(R (R Z4640 u39 39) u103 103),Z7599,Z1135⟩,⟨Z1828,Z5266,Z1828,Z1828⟩,⟨(R Z2756 u56 56),(R Z5801 u127 127),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z297 u72 72),(R Z4023 u72 72),(R (R Z6865 u44 44) u108 108),(R Z297 u72 72)⟩,⟨Z1322,(R Z4806 u72 72),(R (R Z7799 u44 44) u108 108),Z1322⟩,⟨(R (R Z2055 u39 39) u56 56),Z5471,(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨Z2984,Z6016,Z2984,Z2984⟩⟩,⟨⟨Z557,Z4328,Z7025,Z557⟩,⟨Z1440,(R (R Z4897 u72 72) u127 127),Z1440,Z1440⟩,⟨(R u109 Z2320 109),Z5574,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3205 u128 128),Z6246,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z933 u84 84),Z4494,Z7345,(R Z933 u84 84)⟩,⟨(R u29 Z1568 29),Z5159,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u113 Z2518 113),(R (R (R Z5686 u39 39) u103 103) u127 127),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3505,Z6480,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,Z6734,(R u1 Z92 1)⟩,⟨Z1171,(R Z4672 u127 127),Z7637,Z1171⟩,⟨(R Z1866 u108 108),(R (R Z5290 u39 39) u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2779,(R (R Z5826 u39 39) u103 103),Z2779,Z2779⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4146,(R (R Z6910 u44 44) u108 108),(R (R Z351 u72 72) u103 103)⟩,⟨Z1352,(R Z4828 u72 72),Z1352,Z1352⟩,⟨Z2145,Z5491,Z2145,Z2145⟩,⟨Z3006,Z6062,Z3006,Z3006⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4364,Z7101,(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1477 29),Z5090,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2337 45),Z5606,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u64 Z3283 64),Z6362,(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩,⟨⟨(R u20 Z991 20),Z4528,Z7496,(R u20 Z991 20)⟩,⟨(R u80 Z1649 80),Z5184,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u113 Z2556 113),Z5720,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3572,Z6528,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3877,Z6801,(R u65 Z130 65)⟩,⟨Z1200,(R Z4731 u127 127),Z7688,Z1200⟩,⟨Z1940,Z5422,Z1940,Z1940⟩,⟨(R u120 Z2878 120),Z5854,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R Z379 u16 16),Z4183,Z6965,(R Z379 u16 16)⟩,⟨Z1382,(R (R Z4848 u72 72) u127 127),Z1382,Z1382⟩,⟨(R Z2188 u108 108),Z5526,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3052,Z6114,Z3052,Z3052⟩⟩,⟨⟨(R Z746 u16 16),Z4410,Z7150,(R Z746 u16 16)⟩,⟨(R u93 Z1498 93),Z5110,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2386 45),(R (R Z5630 u39 39) u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3353,Z6408,Z3353,Z3353⟩⟩,⟨⟨(R u20 Z1007 20),Z4578,Z7520,(R u20 Z1007 20)⟩,⟨Z1749,(R Z5221 u127 127),Z1749,Z1749⟩,⟨(R u113 Z2613 113),Z5745,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3633,Z6570,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z6580,(R u1 Z6 1)⟩,⟨Z1042,(R (R Z4589 u39 39) u103 103),(R (R Z7546 u44 44) u108 108),Z1042⟩,⟨Z1755,Z5228,Z1755,Z1755⟩,⟨Z2628,(R (R Z5753 u39 39) u103 103),Z2628,Z2628⟩⟩,⟨⟨(R Z163 u12 12),Z3882,Z6810,(R Z163 u12 12)⟩,⟨(R u20 Z1206 20),(R Z4755 u72 72),(R (R Z7705 u44 44) u108 108),(R u20 Z1206 20)⟩,⟨Z1948,Z5429,Z1948,Z1948⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z5868 u127 127),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨Z455,Z4194,(R (R Z6975 u44 44) u108 108),Z455⟩,⟨Z1392,(R Z4854 u72 72),Z1392,Z1392⟩,⟨(R Z2212 u44 44),Z5532,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u64 Z3059 64),Z6124,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4418 u127 127),(R (R Z7156 u44 44) u108 108),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u29 Z1503 29),Z5118,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2412 109),(R Z5642 u127 127),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3385,Z6418,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3719,(R (R Z6636 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z1111,(R Z4619 u127 127),Z7578,Z1111⟩,⟨(R Z1812 u103 103),Z5252,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2714 113),(R Z5788 u127 127),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z261,(R Z4006 u72 72),Z6833,Z261⟩,⟨(R u93 Z1281 93),(R (R (R Z4776 u39 39) u72 72) u103 103),(R (R Z7752 u44 44) u108 108),(R u93 Z1281 93)⟩,⟨Z1973,Z5455,Z1973,Z1973⟩,⟨Z2958,Z5992,Z2958,Z2958⟩⟩,⟨⟨Z531,Z4247,Z7003,Z531⟩,⟨Z1413,(R (R (R Z4877 u39 39) u72 72) u103 103),Z1413,Z1413⟩,⟨(R u45 Z2303 45),Z5557,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z6184,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4462,Z7311,(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1536 93),Z5143,(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u113 Z2507 113),(R Z5671 u127 127),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3458,Z6456,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,Z6713,(R u65 Z66 65)⟩,⟨Z1144,(R (R (R Z4647 u39 39) u103 103) u127 127),(R (R Z7612 u44 44) u108 108),Z1144⟩,⟨Z1845,(R Z5276 u127 127),Z1845,Z1845⟩,⟨(R u120 Z2764 120),(R Z5810 u127 127),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z308,(R Z4043 u72 72),Z6887,Z308⟩,⟨Z1330,(R Z4815 u72 72),(R (R Z7821 u44 44) u108 108),Z1330⟩,⟨(R u120 Z2073 120),Z5476,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨Z2989,Z6035,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4338 u39 39) u103 103),(R (R Z7061 u44 44) u108 108),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u76 Z1449 76),Z5059,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2325 109),Z5584,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u64 Z3216 64),Z6260,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u20 Z943 20),(R Z4510 u127 127),(R (R Z7377 u44 44) u108 108),(R u20 Z943 20)⟩,⟨(R u93 Z1590 93),(R (R Z5166 u39 39) u103 103),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2525 49),Z5700,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3528,Z6498,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R (R Z6741 u44 44) u108 108),(R u1 Z103 1)⟩,⟨Z1180,Z4699,Z7647,Z1180⟩,⟨Z1871,(R Z5297 u127 127),Z1871,Z1871⟩,⟨Z2805,(R (R Z5835 u39 39) u103 103),Z2805,Z2805⟩⟩,⟨⟨Z359,Z4156,Z6947,Z359⟩,⟨Z1357,(R Z4835 u72 72),Z1357,Z1357⟩,⟨Z2170,Z5500,Z2170,Z2170⟩,⟨Z3029,(R (R Z6074 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R Z694 u16 16),Z4374,Z7110,(R Z694 u16 16)⟩,⟨(R u93 Z1487 93),Z5096,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2358 109),(R Z5616 u127 127),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3323,Z6378,Z3323,Z3323⟩⟩,⟨⟨(R u20 Z996 20),Z4544,(R (R Z7505 u44 44) u108 108),(R u20 Z996 20)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5192 u127 127),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2576 49),(R (R Z5726 u39 39) u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3593,(R (R Z6541 u44 44) u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,Z6596,(R u65 Z19 65)⟩,⟨(R u93 Z1070 93),Z4593,(R (R Z7550 u44 44) u108 108),(R u93 Z1070 93)⟩,⟨Z1761,Z5233,Z1761,Z1761⟩,⟨(R u120 Z2659 120),(R (R Z5762 u39 39) u103 103),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨Z194,Z3888,Z6815,Z194⟩,⟨(R u20 Z1213 20),(R Z4759 u72 72),(R (R Z7714 u44 44) u108 108),(R u20 Z1213 20)⟩,⟨Z1954,(R (R Z5435 u39 39) u103 103),Z1954,Z1954⟩,⟨(R (R u120 Z2892 120) u128 128),Z5958,(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R Z483 u12 12),Z4210,Z6983,(R Z483 u12 12)⟩,⟨Z1400,(R Z4859 u72 72),Z1400,Z1400⟩,⟨Z2232,Z5537,Z2232,Z2232⟩,⟨Z3067,Z6132,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4426,(R (R Z7220 u44 44) u108 108),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1507 29),Z5125,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z5650,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3395,Z6426,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3737,(R (R Z6648 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1118,(R (R Z4624 u39 39) u103 103),Z7583,Z1118⟩,⟨(R Z1817 u103 103),(R Z5257 u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2731,(R (R Z5793 u39 39) u103 103),Z2731,Z2731⟩⟩,⟨⟨Z270,(R Z4014 u72 72),Z6843,Z270⟩,⟨(R u93 Z1293 93),(R (R Z4783 u72 72) u127 127),(R (R Z7776 u44 44) u108 108),(R u93 Z1293 93)⟩,⟨Z2030,Z5459,Z2030,Z2030⟩,⟨Z2970,(R (R Z6002 u44 44) u108 108),Z2970,Z2970⟩⟩,⟨⟨(R u76 Z542 76),(R Z4252 u127 127),(R (R Z7016 u44 44) u108 108),(R u76 Z542 76)⟩,⟨(R u20 Z1418 20),(R (R (R (R Z4882 u39 39) u72 72) u103 103) u127 127),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2313 109),(R (R Z5563 u39 39) u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6208 u44 44) u108 108),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z900,(R Z4468 u127 127),(R (R Z7325 u44 44) u108 108),Z900⟩,⟨(R u29 Z1555 29),Z5148,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u113 Z2511 113),Z5677,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3464,(R (R Z6466 u44 44) u108 108),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3811,Z6719,(R u65 Z70 65)⟩,⟨Z1148,Z4662,Z7618,Z1148⟩,⟨Z1851,Z5282,Z1851,Z1851⟩,⟨(R u120 Z2772 120),(R (R Z5817 u39 39) u103 103),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z325 u39 39),(R (R Z4048 u72 72) u127 127),Z6893,(R Z325 u39 39)⟩,⟨Z1342,(R Z4819 u72 72),(R (R Z7828 u44 44) u108 108),Z1342⟩,⟨(R u109 Z2110 109),(R (R Z5482 u39 39) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z2994,Z6048,Z2994,Z2994⟩⟩,⟨⟨(R u76 Z605 76),Z4343,Z7083,(R u76 Z605 76)⟩,⟨(R u76 Z1458 76),Z5066,(R u76 Z1458 76),(R u76 Z1458 76)⟩,⟨(R u45 Z2330 45),Z5596,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3268 64),Z6270,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z980,Z4519,(R (R Z7381 u44 44) u108 108),Z980⟩,⟨Z1606,(R (R (R Z5171 u39 39) u103 103) u127 127),Z1606,Z1606⟩,⟨(R u113 Z2549 113),(R Z5707 u127 127),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3536,(R (R Z6506 u44 44) u108 108),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R (R Z6757 u44 44) u108 108),(R u65 Z117 65)⟩,⟨Z1193,(R Z4707 u127 127),(R (R Z7660 u44 44) u108 108),Z1193⟩,⟨(R Z1920 u103 103),Z5305,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R (R Z2839 u103 103) u127 127),(R Z5842 u127 127),(R (R Z2839 u103 103) u127 127),(R (R Z2839 u103 103) u127 127)⟩⟩,⟨⟨Z366,Z4169,Z6953,Z366⟩,⟨Z1362,(R Z4839 u72 72),Z1362,Z1362⟩,⟨Z2181,(R Z5507 u127 127),Z2181,Z2181⟩,⟨Z3041,Z6082,Z3041,Z3041⟩⟩,⟨⟨(R u80 Z711 80),Z4386,Z7120,(R u80 Z711 80)⟩,⟨(R u93 Z1491 93),(R Z5101 u127 127),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2362 109),Z5620,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3328,Z6386,Z3328,Z3328⟩⟩,⟨⟨(R u20 Z1000 20),(R Z4551 u127 127),Z7509,(R u20 Z1000 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5212,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2589 49),(R (R (R Z5731 u39 39) u103 103) u127 127),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3613,Z6546,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3691,Z6606,(R u65 Z23 65)⟩,⟨(R u93 Z1083 93),Z4603,Z7567,(R u93 Z1083 93)⟩,⟨(R Z1787 u39 39),(R (R Z5239 u39 39) u103 103),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u120 Z2666 120),(R (R (R Z5767 u39 39) u103 103) u127 127),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u65 Z227 65),(R Z3990 u72 72),(R (R Z6822 u44 44) u108 108),(R u65 Z227 65)⟩,⟨(R u120 Z1231 120),(R Z4765 u72 72),Z7720,(R u120 Z1231 120)⟩,⟨Z1962,Z5441,Z1962,Z1962⟩,⟨(R u113 Z2927 113),Z5976,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4222 u39 39) u103 103),Z6987,(R u76 Z496 76)⟩,⟨Z1404,(R (R Z4867 u72 72) u127 127),Z1404,Z1404⟩,⟨(R Z2237 u108 108),Z5542,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3087,(R (R Z6144 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u80 (R Z827 u72 72) 80),(R (R Z4438 u39 39) u103 103),(R (R Z7250 u44 44) u108 108),(R u80 (R Z827 u72 72) 80)⟩,⟨(R u93 Z1527 93),Z5133,(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u49 Z2490 49),(R (R Z5655 u39 39) u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3424,Z6434,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z6662,(R u1 Z42 1)⟩,⟨Z1131,(R (R Z4631 u39 39) u103 103),Z7591,Z1131⟩,⟨Z1822,Z5261,Z1822,Z1822⟩,⟨Z2753,Z5797,Z2753,Z2753⟩⟩,⟨⟨(R Z294 u72 72),(R (R (R Z4019 u39 39) u72 72) u103 103),Z6858,(R Z294 u72 72)⟩,⟨Z1310,(R Z4803 u72 72),(R (R Z7780 u44 44) u108 108),Z1310⟩,⟨Z2048,Z5464,Z2048,Z2048⟩,⟨Z2978,Z6008,Z2978,Z2978⟩⟩,⟨⟨(R u76 Z547 76),Z4322,(R (R Z7020 u44 44) u108 108),(R u76 Z547 76)⟩,⟨Z1426,(R (R Z4888 u72 72) u127 127),Z1426,Z1426⟩,⟨(R u109 Z2317 109),Z5569,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3173 64),Z6238,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4482 u39 39) u103 103),(R (R Z7336 u44 44) u108 108),(R Z930 u84 84)⟩,⟨(R u29 Z1565 29),(R Z5156 u127 127),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u113 Z2515 113),(R (R Z5682 u39 39) u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3496,Z6474,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,Z6725,(R u1 Z89 1)⟩,⟨Z1167,Z4668,Z7634,Z1167⟩,⟨Z1860,(R (R Z5286 u39 39) u103 103),Z1860,Z1860⟩,⟨(R u120 Z2776 120),(R (R (R Z5822 u39 39) u103 103) u127 127),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4134,Z6905,(R (R Z348 u72 72) u103 103)⟩,⟨Z1348,(R (R Z4825 u72 72) u127 127),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R (R (R Z5487 u39 39) u103 103) u127 127),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z2998,Z6056,Z2998,Z2998⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4360,Z7096,(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1472 29),Z5071,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2334 45),Z5601,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u64 Z3276 64),Z6356,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R Z986 u84 84),(R (R Z4524 u39 39) u103 103),Z7492,(R Z986 u84 84)⟩,⟨(R u80 Z1640 80),Z5180,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u113 Z2553 113),Z5712,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3564,Z6516,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3874,Z6795,(R u65 Z127 65)⟩,⟨Z1197,(R Z4726 u127 127),(R (R Z7670 u44 44) u108 108),Z1197⟩,⟨Z1934,(R Z5312 u127 127),Z1934,Z1934⟩,⟨(R u120 Z2872 120),Z5850,(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4179,Z6960,(R Z375 u16 16)⟩,⟨Z1374,(R Z4844 u72 72),Z1374,Z1374⟩,⟨(R Z2185 u108 108),Z5516,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z3048 u127 127),Z6092,(R Z3048 u127 127),(R Z3048 u127 127)⟩⟩,⟨⟨Z724,Z4394,Z7137,Z724⟩,⟨(R u93 Z1495 93),(R (R Z5107 u39 39) u103 103),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨Z2382,(R (R Z5626 u39 39) u103 103),Z2382,Z2382⟩,⟨Z3339,Z6403,Z3339,Z3339⟩⟩,⟨⟨(R u20 Z1004 20),(R (R Z4558 u39 39) u103 103),Z7516,(R u20 Z1004 20)⟩,⟨Z1734,Z5217,Z1734,Z1734⟩,⟨(R u113 Z2604 113),Z5740,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3619,Z6556,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3712,(R (R Z6630 u44 44) u108 108),(R u65 Z27 65)⟩,⟨Z1096,Z4612,Z7572,Z1096⟩,⟨Z1799,Z5245,Z1799,Z1799⟩,⟨(R u49 Z2682 49),Z5781,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z247,(R Z3996 u72 72),Z6829,Z247⟩,⟨Z1254,(R Z4770 u72 72),(R (R Z7748 u44 44) u108 108),Z1254⟩,⟨Z1967,Z5449,Z1967,Z1967⟩,⟨Z2942,Z5984,Z2942,Z2942⟩⟩,⟨⟨(R u76 Z500 76),Z4234,(R (R Z6994 u44 44) u108 108),(R u76 Z500 76)⟩,⟨Z1409,(R Z4873 u72 72),Z1409,Z1409⟩,⟨Z2241,Z5552,Z2241,Z2241⟩,⟨(R (R Z3101 u108 108) u128 128),Z6154,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4450,(R (R Z7273 u44 44) u108 108),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1531 93),Z5138,(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u49 Z2498 49),Z5661,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3452,Z6444,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3764,Z6676,(R u65 Z62 65)⟩,⟨Z1138,(R (R Z4642 u39 39) u103 103),(R (R Z7605 u44 44) u108 108),Z1138⟩,⟨Z1830,(R Z5267 u127 127),Z1830,Z1830⟩,⟨(R Z2757 u56 56),Z5804,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z298,(R Z4030 u72 72),(R (R Z6866 u44 44) u108 108),Z298⟩,⟨Z1323,(R Z4808 u72 72),(R (R Z7800 u44 44) u108 108),Z1323⟩,⟨(R Z2056 u56 56),(R Z5472 u127 127),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨Z2985,Z6020,Z2985,Z2985⟩⟩,⟨⟨Z564,Z4332,Z7041,Z564⟩,⟨(R u76 Z1442 76),(R Z4901 u72 72),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),(R Z5576 u127 127),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3206 u128 128),Z6248,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z934,Z4496,(R (R Z7346 u44 44) u108 108),Z934⟩,⟨(R u29 Z1569 29),Z5160,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u113 Z2519 113),Z5688,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3506,Z6484,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3824,Z6735,(R u1 Z99 1)⟩,⟨Z1172,Z4682,Z7638,Z1172⟩,⟨Z1867,(R (R (R Z5291 u39 39) u103 103) u127 127),Z1867,Z1867⟩,⟨Z2780,(R (R (R Z5827 u39 39) u103 103) u127 127),Z2780,Z2780⟩⟩,⟨⟨(R Z352 u103 103),Z4147,Z6911,(R Z352 u103 103)⟩,⟨Z1353,(R Z4829 u72 72),Z1353,Z1353⟩,⟨Z2156,Z5492,Z2156,Z2156⟩,⟨Z3009,Z6064,Z3009,Z3009⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z4366 u127 127),Z7102,(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1483 29),Z5091,(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2338 45),Z5608,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u64 (R Z3290 u56 56) 64),Z6366,(R u64 (R Z3290 u56 56) 64),(R u64 (R Z3290 u56 56) 64)⟩⟩,⟨⟨(R u20 Z992 20),Z4531,Z7498,(R u20 Z992 20)⟩,⟨(R Z1654 u128 128),Z5185,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u113 Z2557 113),Z5722,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3574,Z6534,Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z139,Z3878,Z6803,Z139⟩,⟨Z1201,(R Z4732 u127 127),(R (R Z7690 u44 44) u108 108),Z1201⟩,⟨Z1943,(R (R Z5423 u39 39) u103 103),Z1943,Z1943⟩,⟨(R u120 Z2879 120),(R Z5856 u127 127),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u1 Z408 1),Z4184,Z6969,(R u1 Z408 1)⟩,⟨Z1383,(R Z4849 u72 72),Z1383,Z1383⟩,⟨Z2189,Z5527,Z2189,Z2189⟩,⟨(R u64 Z3053 64),Z6116,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4411,(R (R Z7152 u44 44) u108 108),(R Z747 u16 16)⟩,⟨(R u93 Z1499 93),Z5112,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2394 45),(R (R (R Z5631 u39 39) u103 103) u127 127),(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3359,Z6410,Z3359,Z3359⟩⟩,⟨⟨(R u20 Z1008 20),Z4584,(R (R Z7524 u44 44) u108 108),(R u20 Z1008 20)⟩,⟨Z1750,Z5224,Z1750,Z1750⟩,⟨(R u113 Z2614 113),(R Z5746 u127 127),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3635,(R (R Z6574 u44 44) u108 108),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,Z6584,(R u1 Z8 1)⟩,⟨(R u29 Z1044 29),(R (R Z4590 u39 39) u103 103),(R (R Z7547 u44 44) u108 108),(R u29 Z1044 29)⟩,⟨Z1756,Z5229,Z1756,Z1756⟩,⟨(R u20 Z2644 20),Z5754,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R u76 Z176 76),Z3884,(R (R Z6811 u44 44) u108 108),(R u76 Z176 76)⟩,⟨(R u20 Z1207 20),(R Z4756 u72 72),Z7706,(R u20 Z1207 20)⟩,⟨Z1949,(R Z5430 u127 127),Z1949,Z1949⟩,⟨(R u120 Z2889 120),(R Z5872 u127 127),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z459,Z4198,Z6976,Z459⟩,⟨Z1393,(R Z4856 u72 72),Z1393,Z1393⟩,⟨Z2229,Z5533,Z2229,Z2229⟩,⟨Z3061,Z6126,Z3061,Z3061⟩⟩,⟨⟨(R u80 Z806 80),(R Z4419 u127 127),Z7158,(R u80 Z806 80)⟩,⟨(R u29 Z1504 29),Z5120,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u109 Z2421 109),Z5644,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3390,Z6420,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R (R Z6640 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z1114,(R Z4620 u127 127),Z7580,Z1114⟩,⟨(R Z1813 u103 103),Z5253,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2719 113),(R (R Z5789 u39 39) u103 103),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z262,(R Z4007 u72 72),Z6834,Z262⟩,⟨(R u93 Z1286 93),(R Z4779 u72 72),Z7754,(R u93 Z1286 93)⟩,⟨Z1974,(R (R Z5456 u39 39) u103 103),Z1974,Z1974⟩,⟨Z2959,Z5994,Z2959,Z2959⟩⟩,⟨⟨(R Z533 u12 12),Z4248,(R (R Z7009 u44 44) u108 108),(R Z533 u12 12)⟩,⟨Z1414,(R (R (R Z4878 u39 39) u72 72) u103 103),Z1414,Z1414⟩,⟨(R u45 Z2304 45),(R Z5558 u127 127),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z6200,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z883,Z4464,(R (R Z7313 u44 44) u108 108),Z883⟩,⟨Z1552,Z5145,Z1552,Z1552⟩,⟨(R u113 Z2508 113),(R (R Z5672 u39 39) u103 103),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3460,Z6458,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,Z6714,(R u65 Z67 65)⟩,⟨Z1145,(R (R (R Z4648 u39 39) u103 103) u127 127),(R (R Z7613 u44 44) u108 108),Z1145⟩,⟨Z1847,(R (R Z5277 u39 39) u103 103),Z1847,Z1847⟩,⟨Z2768,Z5814,Z2768,Z2768⟩⟩,⟨⟨Z314,(R Z4044 u72 72),Z6888,Z314⟩,⟨Z1332,(R Z4816 u72 72),(R (R Z7823 u44 44) u108 108),Z1332⟩,⟨(R (R Z2078 u72 72) u103 103),Z5478,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨Z2990,Z6036,Z2990,Z2990⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4339 u39 39) u103 103),Z7062,(R u76 Z599 76)⟩,⟨(R u76 Z1451 76),Z5061,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2326 109),(R Z5585 u127 127),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3237,Z6262,Z3237,Z3237⟩⟩,⟨⟨(R u20 Z945 20),Z4515,(R (R Z7378 u44 44) u108 108),(R u20 Z945 20)⟩,⟨(R u93 Z1591 93),(R (R Z5167 u39 39) u103 103),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2528 49),(R Z5701 u127 127),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3530,Z6500,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,Z6742,(R u1 Z104 1)⟩,⟨Z1181,Z4702,Z7648,Z1181⟩,⟨(R u109 Z1905 109),Z5300,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z2810 u39 39) u56 56),(R (R (R Z5836 u39 39) u103 103) u127 127),(R (R Z2810 u39 39) u56 56),(R (R Z2810 u39 39) u56 56)⟩⟩,⟨⟨Z360,(R (R Z4158 u39 39) u103 103),Z6948,Z360⟩,⟨Z1358,(R Z4836 u72 72),Z1358,Z1358⟩,⟨Z2171,Z5501,Z2171,Z2171⟩,⟨Z3033,(R (R Z6076 u44 44) u108 108),Z3033,Z3033⟩⟩,⟨⟨(R Z695 u16 16),Z4378,(R (R Z7111 u44 44) u108 108),(R Z695 u16 16)⟩,⟨(R u93 Z1488 93),Z5097,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2359 109),(R (R Z5617 u39 39) u103 103),(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3325,Z6380,Z3325,Z3325⟩⟩,⟨⟨(R u20 Z997 20),Z4547,Z7506,(R u20 Z997 20)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5208,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2578 49),(R (R Z5727 u39 39) u103 103),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3594,(R (R Z6542 u44 44) u108 108),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R (R Z6602 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),Z4594,Z7552,(R u93 Z1076 93)⟩,⟨Z1762,(R Z5234 u127 127),Z1762,Z1762⟩,⟨(R u120 Z2660 120),(R (R Z5763 u39 39) u103 103),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u1 Z195 1),(R Z3978 u72 72),Z6818,(R u1 Z195 1)⟩,⟨Z1215,(R (R (R Z4760 u39 39) u72 72) u103 103),(R (R Z7715 u44 44) u108 108),Z1215⟩,⟨Z1956,Z5436,Z1956,Z1956⟩,⟨(R u49 Z2895 49),Z5960,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u76 Z486 76),Z4211,Z6984,(R u76 Z486 76)⟩,⟨Z1401,(R (R (R Z4860 u39 39) u72 72) u103 103),Z1401,Z1401⟩,⟨Z2233,Z5539,Z2233,Z2233⟩,⟨(R u64 Z3070 64),Z6136,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u80 (R u76 Z815 76) 80),Z4427,(R (R Z7231 u44 44) u108 108),(R u80 (R u76 Z815 76) 80)⟩,⟨(R u29 Z1508 29),(R Z5126 u127 127),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u80 Z2470 80),(R Z5651 u127 127),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3413,Z6428,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,Z6656,(R u1 Z38 1)⟩,⟨Z1119,(R (R Z4626 u39 39) u103 103),Z7585,Z1119⟩,⟨Z1818,Z5258,Z1818,Z1818⟩,⟨Z2734,(R (R Z5794 u39 39) u103 103),Z2734,Z2734⟩⟩,⟨⟨Z282,(R Z4015 u72 72),(R (R Z6849 u44 44) u108 108),Z282⟩,⟨Z1304,(R Z4799 u72 72),(R (R Z7777 u44 44) u108 108),Z1304⟩,⟨Z2041,Z5461,Z2041,Z2041⟩,⟨Z2973,(R (R Z6003 u44 44) u108 108),Z2973,Z2973⟩⟩,⟨⟨(R u76 Z544 76),Z4314,(R (R Z7017 u44 44) u108 108),(R u76 Z544 76)⟩,⟨Z1420,(R Z4884 u72 72),Z1420,Z1420⟩,⟨(R u109 Z2314 109),(R (R Z5564 u39 39) u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6210,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z908,Z4470,Z7328,Z908⟩,⟨(R u29 Z1556 29),(R (R Z5149 u39 39) u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u113 Z2512 113),Z5678,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3465,(R (R Z6468 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3813,Z6720,(R u65 Z71 65)⟩,⟨Z1154,Z4663,Z7620,Z1154⟩,⟨Z1854,Z5283,Z1854,Z1854⟩,⟨(R u120 Z2773 120),(R (R Z5818 u39 39) u103 103),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z340,Z4122,(R (R Z6894 u44 44) u108 108),Z340⟩,⟨Z1343,(R Z4821 u72 72),(R (R Z7830 u44 44) u108 108),Z1343⟩,⟨(R u109 Z2115 109),(R (R Z5483 u39 39) u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2995,Z6050,Z2995,Z2995⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4350,(R (R Z7088 u44 44) u108 108),(R u80 (R u76 Z608 76) 80)⟩,⟨(R Z1461 u84 84),Z5067,(R Z1461 u84 84),(R Z1461 u84 84)⟩,⟨(R u45 Z2331 45),Z5598,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u64 Z3270 64),Z6350,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R Z983 u84 84),Z4520,Z7383,(R Z983 u84 84)⟩,⟨(R u64 Z1624 64),Z5173,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2550 113),Z5708,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3538,(R (R Z6508 u44 44) u108 108),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3866,(R (R Z6772 u44 44) u108 108),(R u65 Z118 65)⟩,⟨Z1194,Z4722,(R (R Z7667 u44 44) u108 108),Z1194⟩,⟨Z1924,(R Z5306 u127 127),Z1924,Z1924⟩,⟨(R u120 Z2867 120),Z5844,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z369,Z4170,Z6954,Z369⟩,⟨Z1368,(R Z4840 u72 72),Z1368,Z1368⟩,⟨Z2182,(R Z5508 u127 127),Z2182,Z2182⟩,⟨Z3045,Z6084,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z712 80),Z4388,(R (R Z7121 u44 44) u108 108),(R u80 Z712 80)⟩,⟨(R u93 Z1492 93),Z5103,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2363 109),Z5622,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3333,Z6388,Z3333,Z3333⟩⟩,⟨⟨(R u20 Z1001 20),(R Z4552 u127 127),Z7510,(R u20 Z1001 20)⟩,⟨Z1712,Z5213,Z1712,Z1712⟩,⟨(R u49 Z2591 49),Z5733,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3614,Z6548,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z6614,(R u65 Z24 65)⟩,⟨(R u93 Z1088 93),Z4604,Z7568,(R u93 Z1088 93)⟩,⟨(R Z1788 u39 39),Z5240,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u120 Z2671 120),Z5769,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3991 u72 72),Z6823,(R u65 Z232 65)⟩,⟨(R u120 Z1236 120),(R Z4766 u72 72),(R (R Z7734 u44 44) u108 108),(R u120 Z1236 120)⟩,⟨Z1963,(R Z5442 u127 127),Z1963,Z1963⟩,⟨(R u113 Z2928 113),Z5978,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4223 u39 39) u103 103),Z6988,(R u76 Z497 76)⟩,⟨Z1406,(R (R (R Z4868 u39 39) u72 72) u103 103),Z1406,Z1406⟩,⟨(R Z2238 u108 108),(R (R Z5543 u39 39) u103 103),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3093,Z6146,Z3093,Z3093⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4440 u39 39) u103 103),(R (R Z7258 u44 44) u108 108),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1528 93),Z5135,(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u49 Z2491 49),Z5656,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3427,Z6436,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,Z6664,(R u1 Z43 1)⟩,⟨Z1133,(R (R Z4632 u39 39) u103 103),Z7592,Z1133⟩,⟨Z1824,Z5263,Z1824,Z1824⟩,⟨Z2754,Z5799,Z2754,Z2754⟩⟩,⟨⟨(R Z295 u72 72),(R (R (R Z4020 u39 39) u72 72) u103 103),(R (R Z6863 u44 44) u108 108),(R Z295 u72 72)⟩,⟨Z1316,(R Z4804 u72 72),(R (R Z7797 u44 44) u108 108),Z1316⟩,⟨(R (R Z2051 u39 39) u56 56),Z5467,(R (R Z2051 u39 39) u56 56),(R (R Z2051 u39 39) u56 56)⟩,⟨Z2979,Z6012,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z548 76),Z4326,Z7022,(R u76 Z548 76)⟩,⟨(R u20 Z1428 20),(R Z4895 u72 72),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2318 109),Z5570,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3183,Z6242,Z3183,Z3183⟩⟩,⟨⟨(R Z931 u84 84),(R (R Z4483 u39 39) u103 103),Z7339,(R Z931 u84 84)⟩,⟨(R u29 Z1566 29),(R (R Z5157 u39 39) u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u113 Z2516 113),(R (R Z5684 u39 39) u103 103),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3500,Z6476,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3818,Z6726,(R u1 Z90 1)⟩,⟨Z1169,(R Z4670 u127 127),Z7635,Z1169⟩,⟨Z1863,(R (R Z5287 u39 39) u103 103),Z1863,Z1863⟩,⟨Z2777,(R (R Z5823 u39 39) u103 103),Z2777,Z2777⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4138,Z6906,(R (R Z349 u72 72) u103 103)⟩,⟨Z1350,(R Z4826 u72 72),Z1350,Z1350⟩,⟨Z2133,Z5488,Z2133,Z2133⟩,⟨Z2999,Z6058,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4362,Z7099,(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1473 29),(R Z5072 u127 127),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2335 45),Z5603,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u64 Z3277 64),Z6358,(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z988,Z4526,(R (R Z7494 u44 44) u108 108),Z988⟩,⟨(R u80 Z1644 80),Z5181,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u113 Z2554 113),(R (R Z5717 u39 39) u103 103),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3566,Z6518,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3875,(R (R Z6799 u44 44) u108 108),(R u65 Z128 65)⟩,⟨Z1198,(R Z4728 u127 127),(R (R Z7671 u44 44) u108 108),Z1198⟩,⟨Z1936,Z5419,Z1936,Z1936⟩,⟨(R u120 Z2873 120),(R Z5851 u127 127),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4180,Z6963,(R Z377 u16 16)⟩,⟨Z1380,(R Z4846 u72 72),Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z5521,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z3050 u127 127),Z6094,(R Z3050 u127 127),(R Z3050 u127 127)⟩⟩,⟨⟨Z742,Z4396,(R (R Z7138 u44 44) u108 108),Z742⟩,⟨(R u93 Z1496 93),Z5108,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2383 45),(R (R Z5627 u39 39) u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3351,Z6404,Z3351,Z3351⟩⟩,⟨⟨(R u20 Z1005 20),(R (R Z4559 u39 39) u103 103),Z7517,(R u20 Z1005 20)⟩,⟨Z1735,Z5219,Z1735,Z1735⟩,⟨(R u113 Z2605 113),(R Z5742 u127 127),(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3620,Z6560,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R (R Z6631 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1101,Z4615,Z7573,Z1101⟩,⟨Z1800,(R Z5246 u127 127),Z1800,Z1800⟩,⟨(R u49 Z2694 49),(R Z5782 u127 127),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z250,(R Z3998 u72 72),Z6830,Z250⟩,⟨(R u29 Z1255 29),(R Z4773 u72 72),(R (R Z7749 u44 44) u108 108),(R u29 Z1255 29)⟩,⟨Z1969,Z5452,Z1969,Z1969⟩,⟨Z2946,Z5986,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z501 76),Z4235,Z6995,(R u76 Z501 76)⟩,⟨Z1410,(R Z4874 u72 72),Z1410,Z1410⟩,⟨(R u45 Z2297 45),Z5553,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R Z3102 u108 108),Z6156,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4458,(R (R Z7274 u44 44) u108 108),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1532 93),Z5139,(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u49 Z2501 49),(R Z5662 u127 127),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3454,Z6450,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3765,Z6680,(R u65 Z63 65)⟩,⟨Z1140,(R (R Z4643 u39 39) u103 103),Z7606,Z1140⟩,⟨Z1831,Z5268,Z1831,Z1831⟩,⟨(R Z2758 u56 56),(R Z5806 u127 127),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R Z299 u72 72),(R Z4038 u72 72),(R (R Z6867 u44 44) u108 108),(R Z299 u72 72)⟩,⟨Z1327,(R Z4810 u72 72),(R (R Z7801 u44 44) u108 108),Z1327⟩,⟨Z2067,(R (R Z5473 u39 39) u103 103),Z2067,Z2067⟩,⟨Z2986,Z6030,Z2986,Z2986⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4334,Z7055,(R u80 (R u76 Z592 76) 80)⟩,⟨Z1443,(R (R Z4902 u72 72) u127 127),Z1443,Z1443⟩,⟨(R u109 Z2322 109),Z5578,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3207 u128 128),Z6252,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z936,Z4502,(R (R Z7355 u44 44) u108 108),Z936⟩,⟨(R u93 Z1580 93),Z5162,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u113 Z2521 113),Z5693,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3512,Z6488,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,Z6736,(R u1 Z100 1)⟩,⟨Z1173,Z4686,Z7641,Z1173⟩,⟨(R Z1868 u108 108),Z5293,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2785,(R (R Z5829 u39 39) u103 103),Z2785,Z2785⟩⟩,⟨⟨Z354,Z4148,Z6924,Z354⟩,⟨Z1354,(R (R (R Z4830 u39 39) u72 72) u103 103),Z1354,Z1354⟩,⟨(R Z2157 u44 44),(R Z5493 u127 127),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3018,Z6066,Z3018,Z3018⟩⟩,⟨⟨Z671,(R Z4367 u127 127),Z7105,Z671⟩,⟨(R u93 Z1484 93),Z5092,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2339 45),Z5610,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3318,Z6368,Z3318,Z3318⟩⟩,⟨⟨(R u20 Z993 20),Z4534,Z7501,(R u20 Z993 20)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5186 u127 127),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2558 113),Z5723,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z6536,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z141,Z3879,Z6806,Z141⟩,⟨(R u20 Z1202 20),(R Z4751 u72 72),Z7691,(R u20 Z1202 20)⟩,⟨Z1945,Z5425,Z1945,Z1945⟩,⟨(R u120 Z2882 120),(R Z5861 u127 127),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4186 u127 127),Z6971,(R u1 Z420 1)⟩,⟨Z1386,(R Z4850 u72 72),Z1386,Z1386⟩,⟨Z2209,Z5529,Z2209,Z2209⟩,⟨Z3054,Z6118,Z3054,Z3054⟩⟩,⟨⟨(R Z748 u16 16),Z4414,(R (R Z7153 u44 44) u108 108),(R Z748 u16 16)⟩,⟨Z1500,Z5113,Z1500,Z1500⟩,⟨(R u45 Z2395 45),Z5633,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3373,Z6412,Z3373,Z3373⟩⟩,⟨⟨(R u20 Z1009 20),(R Z4586 u127 127),(R (R Z7532 u44 44) u108 108),(R u20 Z1009 20)⟩,⟨Z1751,Z5225,Z1751,Z1751⟩,⟨(R u113 Z2615 113),Z5750,(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3639,(R (R Z6575 u44 44) u108 108),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3649,Z6588,(R u1 Z15 1)⟩,⟨(R u29 Z1057 29),(R (R Z4591 u39 39) u103 103),(R (R Z7548 u44 44) u108 108),(R u29 Z1057 29)⟩,⟨Z1759,Z5230,Z1759,Z1759⟩,⟨(R u20 Z2648 20),Z5759,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R u76 Z182 76),Z3885,Z6812,(R u76 Z182 76)⟩,⟨Z1209,(R Z4757 u72 72),(R (R Z7712 u44 44) u108 108),Z1209⟩,⟨Z1950,Z5432,Z1950,Z1950⟩,⟨(R (R u120 Z2890 120) u128 128),Z5954,(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨Z466,Z4202,Z6979,Z466⟩,⟨Z1394,(R Z4857 u72 72),Z1394,Z1394⟩,⟨Z2230,(R (R Z5534 u39 39) u103 103),Z2230,Z2230⟩,⟨(R u64 Z3063 64),Z6128,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z807 80),(R Z4420 u127 127),(R (R Z7208 u44 44) u108 108),(R u80 Z807 80)⟩,⟨(R u29 Z1505 29),Z5122,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R (R Z2433 u103 103) u127 127),Z5645,(R (R Z2433 u103 103) u127 127),(R (R Z2433 u103 103) u127 127)⟩,⟨Z3392,(R (R Z6422 u44 44) u108 108),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3733,(R (R Z6642 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1116,(R (R Z4622 u39 39) u103 103),(R (R Z7581 u44 44) u108 108),Z1116⟩,⟨(R Z1814 u103 103),Z5255,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2720 113),(R (R Z5790 u39 39) u103 103),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z263,(R Z4008 u72 72),Z6837,Z263⟩,⟨(R u93 Z1287 93),(R Z4781 u72 72),(R (R Z7769 u44 44) u108 108),(R u93 Z1287 93)⟩,⟨Z1975,Z5457,Z1975,Z1975⟩,⟨Z2962,Z5996,Z2962,Z2962⟩⟩,⟨⟨(R Z536 u12 12),(R Z4250 u127 127),Z7010,(R Z536 u12 12)⟩,⟨(R u20 Z1415 20),(R (R (R Z4880 u39 39) u72 72) u103 103),(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2306 45),(R (R Z5560 u39 39) u103 103),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z6202,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u20 Z894 20),(R Z4466 u127 127),Z7318,(R u20 Z894 20)⟩,⟨Z1553,Z5146,Z1553,Z1553⟩,⟨(R u113 Z2509 113),Z5674,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3462,Z6460,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,Z6717,(R u65 Z68 65)⟩,⟨Z1146,Z4654,(R (R Z7614 u44 44) u108 108),Z1146⟩,⟨Z1848,Z5278,Z1848,Z1848⟩,⟨Z2770,(R Z5815 u127 127),Z2770,Z2770⟩⟩,⟨⟨Z317,(R (R Z4046 u72 72) u127 127),Z6889,Z317⟩,⟨Z1335,(R Z4817 u72 72),(R (R Z7824 u44 44) u108 108),Z1335⟩,⟨Z2083,Z5479,Z2083,Z2083⟩,⟨Z2991,Z6045,Z2991,Z2991⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),(R (R Z4340 u39 39) u103 103),Z7064,(R u80 (R u76 Z602 76) 80)⟩,⟨Z1452,Z5062,Z1452,Z1452⟩,⟨(R u109 Z2328 109),(R Z5586 u127 127),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u64 Z3265 64),(R (R Z6266 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z962,Z4516,(R (R Z7379 u44 44) u108 108),Z962⟩,⟨(R u93 Z1593 93),(R (R Z5169 u39 39) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2530 49),Z5705,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3531,Z6502,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,Z6743,(R u65 Z115 65)⟩,⟨Z1184,Z4703,Z7650,Z1184⟩,⟨(R u109 Z1906 109),(R Z5302 u127 127),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨(R u120 Z2817 120),(R (R (R Z5837 u39 39) u103 103) u127 127),(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨Z363,(R (R Z4159 u39 39) u103 103),Z6949,Z363⟩,⟨Z1359,(R (R Z4837 u72 72) u127 127),Z1359,Z1359⟩,⟨Z2179,(R Z5502 u127 127),Z2179,Z2179⟩,⟨Z3034,Z6078,Z3034,Z3034⟩⟩,⟨⟨Z696,Z4379,Z7112,Z696⟩,⟨(R u93 Z1489 93),Z5099,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2360 109),Z5618,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3326,Z6382,Z3326,Z3326⟩⟩,⟨⟨(R u20 Z998 20),Z4548,Z7507,(R u20 Z998 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5210,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2579 49),(R (R Z5729 u39 39) u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3595,(R (R Z6543 u44 44) u108 108),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R (R Z6603 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),Z4595,Z7554,(R u93 Z1077 93)⟩,⟨Z1763,Z5236,Z1763,Z1763⟩,⟨Z2662,(R (R Z5765 u39 39) u103 103),Z2662,Z2662⟩⟩,⟨⟨(R u65 Z221 65),(R Z3979 u72 72),Z6819,(R u65 Z221 65)⟩,⟨(R u20 Z1218 20),(R Z4761 u72 72),(R (R Z7716 u44 44) u108 108),(R u20 Z1218 20)⟩,⟨Z1957,Z5438,Z1957,Z1957⟩,⟨Z2916,Z5964,Z2916,Z2916⟩⟩,⟨⟨(R u76 Z488 76),Z4216,(R (R Z6985 u44 44) u108 108),(R u76 Z488 76)⟩,⟨Z1402,(R Z4863 u72 72),Z1402,Z1402⟩,⟨Z2235,Z5540,Z2235,Z2235⟩,⟨Z3080,Z6138,Z3080,Z3080⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),Z4428,Z7235,(R u80 (R u76 Z816 76) 80)⟩,⟨(R u29 Z1509 29),Z5127,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u80 Z2476 80),Z5653,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3417,Z6430,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3741,Z6658,(R u1 Z39 1)⟩,⟨Z1121,(R (R Z4627 u39 39) u103 103),Z7586,Z1121⟩,⟨Z1819,Z5259,Z1819,Z1819⟩,⟨Z2743,(R (R (R Z5795 u39 39) u103 103) u127 127),Z2743,Z2743⟩⟩,⟨⟨Z283,(R Z4016 u72 72),(R (R Z6856 u44 44) u108 108),Z283⟩,⟨Z1307,(R Z4800 u72 72),(R (R Z7778 u44 44) u108 108),Z1307⟩,⟨Z2043,Z5462,Z2043,Z2043⟩,⟨Z2975,(R (R Z6004 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z545 76),Z4316,(R (R Z7018 u44 44) u108 108),(R u76 Z545 76)⟩,⟨(R u20 Z1422 20),(R Z4886 u72 72),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2315 109),(R (R (R Z5565 u39 39) u103 103) u127 127),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z6212,Z3158,Z3158⟩⟩,⟨⟨Z926,Z4471,Z7330,Z926⟩,⟨(R u29 Z1557 29),Z5152,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u113 Z2513 113),(R Z5679 u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3467,Z6470,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z87,Z3814,Z6723,Z87⟩,⟨Z1155,Z4666,Z7630,Z1155⟩,⟨Z1856,(R Z5284 u127 127),Z1856,Z1856⟩,⟨(R u120 Z2774 120),(R (R Z5820 u39 39) u103 103),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z343,Z4130,Z6895,Z343⟩,⟨Z1344,(R Z4823 u72 72),Z7833,Z1344⟩,⟨(R u109 Z2116 109),(R (R Z5485 u39 39) u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2996,Z6052,Z2996,Z2996⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4352,Z7089,(R (R u76 Z615 76) u108 108)⟩,⟨(R u29 Z1469 29),Z5068,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2332 45),Z5599,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u64 Z3271 64),Z6352,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨(R Z984 u84 84),(R (R Z4522 u39 39) u103 103),Z7489,(R Z984 u84 84)⟩,⟨(R Z1627 u16 16),Z5176,(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2551 113),(R (R Z5709 u39 39) u103 103),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3540,Z6510,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3868,Z6793,(R u65 Z125 65)⟩,⟨Z1195,Z4723,(R (R Z7668 u44 44) u108 108),Z1195⟩,⟨Z1925,Z5310,Z1925,Z1925⟩,⟨(R u120 Z2869 120),Z5845,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z372,Z4172,Z6956,Z372⟩,⟨Z1369,(R (R (R Z4841 u39 39) u72 72) u103 103),Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z5510,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3046 u127 127),Z6086,(R Z3046 u127 127),(R Z3046 u127 127)⟩⟩,⟨⟨Z714,(R (R Z4390 u39 39) u103 103),Z7126,Z714⟩,⟨(R u93 Z1493 93),Z5104,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2365 109),Z5623,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨Z3335,Z6396,Z3335,Z3335⟩⟩,⟨⟨(R u20 Z1002 20),Z4553,Z7513,(R u20 Z1002 20)⟩,⟨Z1723,Z5215,Z1723,Z1723⟩,⟨(R u113 Z2602 113),Z5735,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3615,Z6552,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z6618,(R u65 Z25 65)⟩,⟨Z1091,Z4610,Z7570,Z1091⟩,⟨Z1789,Z5242,Z1789,Z1789⟩,⟨(R Z2678 u84 84),(R Z5773 u127 127),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3992 u72 72),Z6824,(R u65 Z233 65)⟩,⟨(R u120 Z1242 120),(R (R Z4767 u72 72) u127 127),(R (R Z7741 u44 44) u108 108),(R u120 Z1242 120)⟩,⟨Z1965,Z5443,Z1965,Z1965⟩,⟨(R u113 Z2933 113),Z5980,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4224 u39 39) u103 103),Z6990,(R u76 Z498 76)⟩,⟨Z1407,(R Z4869 u72 72),Z1407,Z1407⟩,⟨(R Z2239 u108 108),Z5549,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨(R (R Z3099 u108 108) u128 128),Z6148,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4442,(R (R Z7265 u44 44) u108 108),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1529 93),Z5136,(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u49 Z2492 49),Z5658,(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3428,Z6438,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3761,Z6666,(R u1 Z44 1)⟩,⟨Z1134,(R (R Z4639 u39 39) u103 103),(R (R Z7598 u44 44) u108 108),Z1134⟩,⟨Z1825,Z5265,Z1825,Z1825⟩,⟨(R Z2755 u56 56),Z5800,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),(R Z4022 u72 72),(R (R Z6864 u44 44) u108 108),(R Z296 u72 72)⟩,⟨Z1321,(R (R (R Z4805 u39 39) u72 72) u103 103),(R (R Z7798 u44 44) u108 108),Z1321⟩,⟨(R (R Z2053 u39 39) u56 56),Z5468,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨Z2983,Z6014,Z2983,Z2983⟩⟩,⟨⟨Z554,Z4327,Z7024,Z554⟩,⟨(R u20 Z1431 20),(R Z4896 u72 72),(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2319 109),(R Z5571 u127 127),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3202,Z6244,Z3202,Z3202⟩⟩,⟨⟨(R Z932 u84 84),Z4486,Z7341,(R Z932 u84 84)⟩,⟨(R u29 Z1567 29),Z5158,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u113 Z2517 113),(R (R Z5685 u39 39) u103 103),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3501,Z6478,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3821,Z6729,(R u1 Z91 1)⟩,⟨Z1170,(R Z4671 u127 127),(R (R Z7636 u44 44) u108 108),Z1170⟩,⟨(R Z1865 u108 108),(R (R Z5289 u39 39) u103 103),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2778,(R (R Z5825 u39 39) u103 103),Z2778,Z2778⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4142,Z6909,(R (R Z350 u72 72) u103 103)⟩,⟨Z1351,(R Z4827 u72 72),Z1351,Z1351⟩,⟨Z2136,Z5489,Z2136,Z2136⟩,⟨Z3005,Z6060,Z3005,Z3005⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4363,(R (R Z7100 u44 44) u108 108),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1474 29),Z5088,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u45 Z2336 45),Z5605,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u64 Z3280 64),Z6360,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩,⟨⟨(R u20 Z990 20),Z4527,Z7495,(R u20 Z990 20)⟩,⟨(R u80 Z1646 80),(R Z5182 u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u113 Z2555 113),Z5718,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3569,Z6520,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3876,Z6800,(R u65 Z129 65)⟩,⟨Z1199,(R Z4730 u127 127),Z7673,Z1199⟩,⟨Z1937,Z5420,Z1937,Z1937⟩,⟨(R u120 Z2876 120),(R Z5852 u127 127),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R Z378 u16 16),Z4182,(R (R Z6964 u44 44) u108 108),(R Z378 u16 16)⟩,⟨Z1381,(R Z4847 u72 72),Z1381,Z1381⟩,⟨Z2187,(R (R Z5524 u39 39) u103 103),Z2187,Z2187⟩,⟨(R Z3051 u127 127),Z6096,(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z745 u16 16),Z4402,(R (R Z7145 u44 44) u108 108),(R Z745 u16 16)⟩,⟨(R u93 Z1497 93),Z5109,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 Z2385 45),(R (R Z5629 u39 39) u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3352,Z6406,Z3352,Z3352⟩⟩,⟨⟨(R u20 Z1006 20),(R (R Z4560 u39 39) u103 103),Z7519,(R u20 Z1006 20)⟩,⟨Z1736,Z5220,Z1736,Z1736⟩,⟨(R u113 Z2612 113),Z5744,(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3632,Z6564,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3716,(R (R Z6632 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z1107,Z4616,Z7575,Z1107⟩,⟨Z1801,Z5247,Z1801,Z1801⟩,⟨(R u113 Z2708 113),Z5786,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z255,(R Z3999 u72 72),Z6831,Z255⟩,⟨(R u29 Z1260 29),(R Z4774 u72 72),(R (R Z7750 u44 44) u108 108),(R u29 Z1260 29)⟩,⟨Z1971,(R Z5453 u127 127),Z1971,Z1971⟩,⟨Z2947,Z5988,Z2947,Z2947⟩⟩,⟨⟨Z510,Z4242,Z7001,Z510⟩,⟨Z1411,(R (R Z4875 u72 72) u127 127),Z1411,Z1411⟩,⟨(R u45 Z2299 45),Z5554,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z6160,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4459,(R (R Z7275 u44 44) u108 108),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1533 93),(R (R Z5140 u39 39) u103 103),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u49 Z2505 49),(R (R Z5664 u39 39) u103 103),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3455,Z6452,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3767,Z6692,(R u65 Z64 65)⟩,⟨Z1142,(R (R Z4644 u39 39) u103 103),Z7609,Z1142⟩,⟨Z1834,(R (R Z5269 u39 39) u103 103),Z1834,Z1834⟩,⟨(R u120 Z2762 120),Z5808,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨Z300,(R Z4039 u72 72),Z6869,Z300⟩,⟨Z1328,(R Z4811 u72 72),(R (R Z7818 u44 44) u108 108),Z1328⟩,⟨(R u120 Z2068 120),Z5474,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z2987,Z6032,Z2987,Z2987⟩⟩,⟨⟨(R u76 Z593 76),Z4335,Z7056,(R u76 Z593 76)⟩,⟨(R u76 Z1445 76),(R (R Z4903 u72 72) u127 127),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2323 109),Z5579,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3208 u128 128),Z6256,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u20 Z941 20),Z4503,(R (R Z7363 u44 44) u108 108),(R u20 Z941 20)⟩,⟨(R u93 Z1581 93),Z5163,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u49 Z2523 49),(R Z5697 u127 127),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3525,Z6494,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3830,Z6737,(R u1 Z101 1)⟩,⟨Z1175,Z4688,Z7644,Z1175⟩,⟨(R Z1869 u108 108),Z5295,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2787,(R (R Z5830 u39 39) u103 103),Z2787,Z2787⟩⟩,⟨⟨Z356,Z4152,(R (R Z6925 u44 44) u108 108),Z356⟩,⟨Z1355,(R Z4831 u72 72),Z1355,Z1355⟩,⟨(R Z2158 u44 44),Z5496,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3023,Z6068,Z3023,Z3023⟩⟩,⟨⟨(R Z692 u16 16),(R Z4368 u127 127),Z7107,(R Z692 u16 16)⟩,⟨(R u93 Z1485 93),Z5093,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2356 109),Z5611,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3319,(R (R Z6374 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u20 Z994 20),Z4535,Z7502,(R u20 Z994 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5190,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2574,(R Z5724 u127 127),Z2574,Z2574⟩,⟨Z3589,Z6538,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u20 Z157 20),Z3880,Z6807,(R u20 Z157 20)⟩,⟨Z1203,(R Z4753 u72 72),(R (R Z7698 u44 44) u108 108),Z1203⟩,⟨Z1946,Z5426,Z1946,Z1946⟩,⟨(R u120 Z2885 120),Z5866,(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4187 u127 127),Z6972,(R u65 Z441 65)⟩,⟨Z1389,(R (R (R Z4851 u39 39) u72 72) u103 103),Z1389,Z1389⟩,⟨(R Z2210 u44 44),Z5530,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3056,Z6120,Z3056,Z3056⟩⟩,⟨⟨(R u80 Z755 80),Z4415,(R (R Z7154 u44 44) u108 108),(R u80 Z755 80)⟩,⟨(R u29 Z1501 29),(R Z5114 u127 127),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2398 45),Z5635,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3375,Z6414,Z3375,Z3375⟩⟩,⟨⟨(R u20 Z1010 20),(R Z4587 u127 127),Z7535,(R u20 Z1010 20)⟩,⟨Z1752,Z5226,Z1752,Z1752⟩,⟨(R u113 Z2616 113),(R Z5751 u127 127),(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3642,(R (R Z6576 u44 44) u108 108),Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36240 ok36240)
