import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s32594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178857) (lf 57349) (lf 57349)) (node (lf 1368227) (lf 117661166649416) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768226848834) (lf 1130494776941264932) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 16577847527)) (node (node (lf 9740205138888510980100) (lf 12214255651) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 810743601713020974) (lf 1417261) (lf 1417261)) (node (lf 14832738445) (lf 5239505895649074839560) (lf 14832738445) (lf 14832738445)) (lf 16040927441)) (node (node (lf 43433863667727) (lf 711647911196475408) (lf 43433863667727) (lf 43433863667727)) (node (lf 31339638464533) (lf 7896026214343152943150) (lf 31339638464533) (lf 31339638464533)) (node (lf 65427317907527) (lf 7969822192339821985828) (lf 65427317907527) (lf 65427317907527)) (lf 1908953)) (node (node (lf 954848892909928580) (lf 12080971828) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1548467) (lf 1130484879457419272) (lf 1548467) (lf 1548467)) (lf 8523604055) (lf 3211559))) (node (node (node (lf 1204359) (lf 3178869) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 14227865684) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120453641) (lf 1130504672680280102) (lf 44535120453641) (lf 44535120453641)) (lf 15638257833)) (node (node (lf 900812294115631236) (lf 786499) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 1062952877763674252) (lf 963870387090407478) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 44535523156041) (lf 7674485122781442850828) (lf 44535523156041) (lf 44535523156041)) (lf 2007157)) (node (node (lf 783713206245908614) (lf 783705505234534416) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 134702322458773) (lf 95665967972398) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076770979996205891734) (lf 8781623046772594769956) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902398014)) (node (node (lf 118209782145171) (lf 112161729380396) (lf 118209782145171) (lf 118209782145171)) (node (lf 8389140541) (lf 1130493675819008012) (lf 8389140541) (lf 8389140541)) (lf 876647) (lf 3309881))) (node (node (node (lf 1122437) (lf 3416479) (lf 1122437) (lf 1122437)) (node (lf 100617059360903) (lf 819740898383806492) (lf 100617059360903) (lf 100617059360903)) (node (lf 128106595147913) (lf 1130538758749208632) (lf 128106595147913) (lf 128106595147913)) (lf 16040943819)) (node (node (lf 42333143932933) (lf 819750800632234030) (lf 42333143932933) (lf 42333143932933)) (node (lf 105015105872015) (lf 11275305038) (lf 105015105872015) (lf 105015105872015)) (node (lf 5839151123) (lf 7674584203072756809742) (lf 5839151123) (lf 5839151123)) (lf 69826975260727)) (node (node (lf 9731956873) (lf 79173159338000) (lf 9731956873) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 900819986267308086) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 761931) (lf 8560262142076933308496) (lf 761931) (lf 761931)) (lf 3211529)) (node (node (lf 1269899) (lf 11677958190) (lf 1269899) (lf 1269899)) (node (lf 4228309023) (lf 1130494775464869902) (lf 4228309023) (lf 4228309023)) (lf 1089999768121016482) (lf 3293511))) (node (node (node (lf 4764917767) (lf 89619862355984) (lf 4764917767) (lf 4764917767)) (node (lf 128104447385737) (lf 774706001621647390) (lf 128104447385737) (lf 128104447385737)) (node (lf 15772246155) (lf 1130534362850115672) (lf 15772246155) (lf 15772246155)) (lf 130307497500845)) (node (node (lf 95118293049477) (lf 98965710602256) (lf 95118293049477) (lf 95118293049477)) (node (lf 167130062766096) (lf 810742499248603180) (lf 167130062766096) (lf 167130062766096)) (node (lf 14832836821) (lf 7305649325995941199894) (lf 14832836821) (lf 14832836821)) (lf 2023669)) (node (node (lf 14161207443) (lf 11275583518) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 8456503360) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8389402717) (lf 3277079)) (node (node (lf 14966579351) (lf 116560447045686) (lf 14966579351) (lf 14966579351)) (node (lf 15369609417) (lf 1130522263658627092) (lf 15369609417) (lf 15369609417)) (lf 1876133) (lf 3391835)))) (node (node (node (node (lf 155655) (lf 3309929) (lf 155655) (lf 155655)) (node (lf 10773132750418740527108) (lf 13690847308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 98531217821735768159698950) (lf 891802894427799588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577781927)) (node (node (lf 92918464454791) (lf 548928) (lf 92918464454791) (lf 92918464454791)) (node (lf 3020201997) (lf 95668786692142) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 7969633025762309292040) (lf 61028331806795) (lf 61028331806795)) (lf 1908945)) (node (node (lf 81605370723245044590043142) (lf 92368640933904) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 101716973740197) (lf 900815587818078254) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415303) (lf 8560181053094384680996) (lf 135804250415303) (lf 135804250415303)) (lf 1108019664322756792)) (node (node (lf 1237015) (lf 13691584588) (lf 1237015) (lf 1237015)) (node (lf 1564843) (lf 1130504670667014152) (lf 1564843) (lf 1564843)) (lf 8523603999) (lf 3326247))) (node (node (node (lf 1335443) (lf 3162487) (lf 1335443) (lf 1335443)) (node (lf 30239724199943) (lf 14362312790) (lf 30239724199943) (lf 30239724199943)) (node (lf 57730333810761) (lf 1130531060959739942) (lf 57730333810761) (lf 57730333810761)) (lf 1908965)) (node (node (lf 5033287691) (lf 1335422) (lf 5033287691) (lf 5033287691)) (node (lf 3154468903) (lf 11275075648) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412305) (lf 7305649320498383061004) (lf 53331750412305) (lf 53331750412305)) (lf 68727329169461)) (node (node (lf 1140973581) (lf 819734301314039824) (lf 1140973581) (lf 1140973581)) (node (lf 9002839869819446395028) (lf 7896026217641687826484) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332287348821) (lf 9076843009546522525732) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 118209782145159) (lf 11543511084) (lf 118209782145159) (lf 118209782145159)) (node (lf 4094009373) (lf 1130517865075179532) (lf 4094009373) (lf 4094009373)) (lf 876611) (lf 3522875))) (node (node (node (lf 11074183301) (lf 3383707) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707362447522) (lf 7822338307344378200092) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 15638143177) (lf 1130533262130511942) (lf 15638143177) (lf 15638143177)) (lf 68726792478797)) (node (node (lf 81000834017453136196747268) (lf 95668451377198) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 855780147877691534) (lf 117659019477078) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14295916691) (lf 8781388847497343172622) (lf 14295916691) (lf 14295916691)) (lf 13798732086116386390102)) (node (node (lf 114908697043081) (lf 95667980976156) (lf 114908697043081) (lf 114908697043081)) (node (lf 101717107957927) (lf 963870384137617462) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810643) (lf 9076861061328427384936) (lf 1810643) (lf 1810643)) (lf 3326217)) (node (node (lf 10478164998020038606860) (lf 109963242962996) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 1130522263255973902) (lf 8523341855) (lf 8523341855)) (lf 7047258149) (lf 3359055))) (node (node (node (lf 11208302727) (lf 10940039198) (lf 11208302727) (lf 11208302727)) (node (lf 1044928033423917192) (lf 7379481342685233922078) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 59928820162573) (lf 1130534363923857512) (lf 59928820162573) (lf 59928820162573)) (lf 69826438291535)) (node (node (lf 6346382602072256233604) (lf 112159850332176) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12282405043) (lf 7527172396562072010796) (lf 12282405043) (lf 12282405043)) (node (lf 134704738771093) (lf 7969930271034297679894) (lf 134704738771093) (lf 134704738771093)) (lf 2023657)) (node (node (lf 46731190509587) (lf 100066161770526) (lf 46731190509587) (lf 46731190509587)) (node (lf 35737953558581) (lf 954875277631717452) (lf 35737953558581) (lf 35737953558581)) (lf 8389369933) (lf 3490077)) (node (node (lf 8191210140077751713934) (lf 12214845494) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 15369674957) (lf 1130538756333289492) (lf 15369674957) (lf 15369674957)) (lf 7047274567) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3244397) (lf 548875) (lf 548875)) (node (lf 99517413531813) (lf 13691224140) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200129735) (lf 936838890701586468) (lf 126458200129735) (lf 126458200129735)) (lf 1621353597059760200)) (node (node (lf 110510650499205) (lf 639011) (lf 110510650499205) (lf 110510650499205)) (node (lf 59926403915789) (lf 98967321313332) (lf 59926403915789) (lf 59926403915789)) (node (lf 61028331806735) (lf 7969885227341442498568) (lf 61028331806735) (lf 61028331806735)) (lf 7852679219)) (node (node (lf 96216999387271) (lf 92368641441808) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702322573461) (lf 95665833639982) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 9076689887159191650340) (lf 118211661586583) (lf 118211661586583)) (lf 1007723)) (node (node (lf 47830836371463) (lf 1376352) (lf 47830836371463) (lf 47830836371463)) (node (lf 1400987) (lf 1130531058946473992) (lf 1400987) (lf 1400987)) (lf 1585320401457348696) (lf 3211569))) (node (node (node (lf 1409359877) (lf 3277175) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 1032316) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14027399367) (lf 1130538757541249062) (lf 14027399367) (lf 14027399367)) (lf 1908937)) (node (node (lf 13624270987) (lf 89620801896478) (lf 13624270987) (lf 13624270987)) (node (lf 3154436111) (lf 109962438082632) (lf 3154436111) (lf 3154436111)) (node (lf 12396576851988690042896) (lf 7969930265536739541004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 16443662517)) (node (node (lf 1140957193) (lf 900799095143661584) (lf 1140957193) (lf 1140957193)) (node (lf 31339772796951) (lf 7896107282434980642868) (lf 31339772796951) (lf 31339772796951)) (node (lf 1549287205854937160) (lf 7674737348549831868472) (lf 1549287205854937160) (lf 1549287205854937160)) (lf 3285391)) (node (node (lf 963870385950048390) (lf 100067235512366) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 12685058205) (lf 1130533258238197772) (lf 12685058205) (lf 12685058205)) (lf 1892581) (lf 3440961))) (node (node (node (lf 1006706695) (lf 3506559) (lf 1006706695) (lf 1006706695)) (node (lf 101716168335525) (lf 954848889352650780) (lf 101716168335525) (lf 101716168335525)) (node (lf 119311039013001) (lf 1130522267685158992) (lf 119311039013001) (lf 119311039013001)) (lf 68726792233005)) (node (node (lf 95118293049483) (lf 112161125810252) (lf 95118293049483) (lf 95118293049483)) (node (lf 1071961176664227982) (lf 11275321468) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1744981) (lf 7969930266636251168782) (lf 1744981) (lf 1744981)) (lf 13798732086115580952630)) (node (node (lf 1204243) (lf 109961632350236) (lf 1204243) (lf 1204243)) (node (lf 135802102669479) (lf 112156629106752) (lf 135802102669479) (lf 135802102669479)) (lf 1827019) (lf 3211535)) (node (node (lf 12684861581) (lf 117659824472116) (lf 12684861581) (lf 12684861581)) (node (lf 105015575691422) (lf 1130534357884059662) (lf 105015575691422) (lf 105015575691422)) (lf 16443580645) (lf 3293523))) (node (node (node (lf 13355835527) (lf 11544059948) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 783720904437121068) (lf 1400875) (lf 1400875)) (node (lf 114912724082829) (lf 1130537662727225452) (lf 114912724082829) (lf 114912724082829)) (lf 13503584176538181550126)) (node (node (lf 7527046286980775231620) (lf 9664462864) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16308953267) (lf 954857685445673004) (lf 16308953267) (lf 16308953267)) (node (lf 1761367) (lf 7674593222366639472676) (lf 1761367) (lf 1761367)) (lf 16577798329)) (node (node (lf 99516339626131) (lf 10603839518) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416639157) (lf 117656200593486) (lf 12416639157) (lf 12416639157)) (lf 14832803997) (lf 3490079)) (node (node (lf 1294492) (lf 14227767360) (lf 1294492) (lf 1294492)) (node (lf 116561924391044) (lf 1130512368188047382) (lf 116561924391044) (lf 116561924391044)) (lf 7449927719) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 1138821) (lf 1138821)) (node (lf 125906229469349) (lf 786510) (lf 125906229469349) (lf 125906229469349)) (node (lf 126458200121478) (lf 1130533259848810532) (lf 126458200121478) (lf 126458200121478)) (lf 197919140266056)) (node (node (lf 900799099506311300) (lf 14362632278) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739076749) (lf 98967321821236) (lf 130303739076749) (lf 130303739076749)) (node (lf 100948774286038799349235726) (lf 8560262102494514708488) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16443662515)) (node (node (lf 6420178585566483398790) (lf 774698305979777040) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702591025317) (lf 900815591307804718) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 8781587017975575740452) (lf 135804116066455) (lf 135804116066455)) (lf 14020088513050675347516)) (node (node (lf 10256777044238822162438) (lf 98967589650476) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1548349) (lf 1130538755527983112) (lf 1548349) (lf 1548349)) (lf 843877) (lf 3424567))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 92369446748188) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311039013063) (lf 1130531062167699512) (lf 119311039013063) (lf 119311039013063)) (lf 7449976939)) (node (node (lf 42333143932939) (lf 11275624512) (lf 42333143932939) (lf 42333143932939)) (node (lf 61026049777679) (lf 112161461354572) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399313) (lf 6051207674188580175886) (lf 14027399313) (lf 14027399313)) (lf 134705544077493)) (node (node (lf 10035389073414974177288) (lf 79173159223312) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 65424767508519) (lf 918833288352202804) (lf 65424767508519) (lf 65424767508519)) (node (lf 14564384969) (lf 8560226107782356140102) (lf 14564384969) (lf 14564384969)) (lf 3482023)) (node (node (lf 253979) (lf 11677581358) (lf 253979) (lf 253979)) (node (lf 4362592311) (lf 1130484879860072462) (lf 4362592311) (lf 4362592311)) (lf 1990887) (lf 3162439))) (node (node (node (lf 1543626759) (lf 92369916657680) (lf 1543626759) (lf 1543626759)) (node (lf 128105521160359) (lf 900812295054622750) (lf 128105521160359) (lf 128105521160359)) (node (lf 7181295691) (lf 1130537660848177232) (lf 7181295691) (lf 7181295691)) (lf 130307900154029)) (node (node (lf 112709673787525) (lf 86871082516496) (lf 112709673787525) (lf 112709673787525)) (node (lf 4362461201) (lf 6715425585324827770924) (lf 4362461201) (lf 4362461201)) (node (lf 12544308438262711230484) (lf 7674584206371291693076) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 16577781943)) (node (node (lf 10134659219) (lf 117658213859356) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 8322138176) (lf 135801968320663) (lf 135801968320663)) (lf 2056395) (lf 3195157)) (node (node (lf 10551960982613777399830) (lf 12214337590) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 1130494775867523092) (lf 581699) (lf 581699)) (lf 1941733) (lf 3211609))) (node (node (node (lf 7305658333200028598407) (lf 11677491246) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15772000427) (lf 900814494748966956) (lf 15772000427) (lf 15772000427)) (node (lf 15906513101) (lf 1130538762238869612) (lf 15906513101) (lf 15906513101)) (lf 16040960233)) (node (node (lf 43433863553039) (lf 6420178585559972954128) (lf 43433863553039) (lf 43433863553039)) (node (lf 31339638579237) (lf 810743598760230958) (lf 31339638579237) (lf 31339638579237)) (node (lf 65426915254343) (lf 8781397866791225835556) (lf 65426915254343) (lf 65426915254343)) (lf 2007225)) (node (node (lf 117108525670533) (lf 10604216350) (lf 117108525670533) (lf 117108525670533)) (node (lf 499739) (lf 137997836312584) (lf 499739) (lf 499739)) (lf 6510338135) (lf 3227941)) (node (node (lf 319523) (lf 1032256) (lf 319523) (lf 319523)) (node (lf 1630279) (lf 1130533258909286422) (lf 1630279) (lf 1630279)) (lf 16040927463) (lf 3228003))))) (node (node (node (node (node (lf 155653) (lf 3211625) (lf 155653) (lf 155653)) (node (lf 1400995) (lf 13422559304) (lf 1400995) (lf 1400995)) (node (lf 98530627489893313900199942) (lf 1130504672546062372) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 16040911047)) (node (node (lf 1188989884648439812) (lf 12215148598) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 3020251149) (lf 819750800967778350) (lf 3020251149) (lf 3020251149)) (node (lf 15906480269) (lf 7674476113383164837896) (lf 15906480269) (lf 15906480269)) (lf 1958097)) (node (node (lf 81604190059559036492267526) (lf 774711504548495376) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 64325255864357) (lf 819750796135940142) (lf 64325255864357) (lf 64325255864357)) (node (lf 65426780905495) (lf 8560118002699601379364) (lf 65426780905495) (lf 65426780905495)) (lf 1908921)) (node (node (lf 954862087519248530) (lf 12215189558) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1548459) (lf 1130485978969063432) (lf 1548459) (lf 1548459)) (lf 6376054815) (lf 3227943))) (node (node (node (lf 1335431) (lf 3195253) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 14228095060) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 57730333745223) (lf 1130512369261789222) (lf 57730333745223) (lf 57730333745223)) (lf 15638257865)) (node (node (lf 1138699) (lf 1335420) (lf 1138699) (lf 1138699)) (node (lf 8707709974640019669132) (lf 100066833203254) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750412365) (lf 7969633027961332547596) (lf 53331750412365) (lf 53331750412365)) (lf 68727329415253)) (node (node (lf 783713206178758790) (lf 783705508321542160) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 6936804533563976614036) (lf 95665968119854) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 9076798002144061472918) (lf 9076770951952484466724) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544365527102)) (node (node (lf 100615985488007) (lf 11543363628) (lf 100615985488007) (lf 100615985488007)) (node (lf 4094074925) (lf 1130494775330652172) (lf 4094074925) (lf 4094074925)) (lf 942183) (lf 3326265))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 127005875364007) (lf 819740902410338332) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564335817) (lf 1130517868967493702) (lf 14564335817) (lf 14564335817)) (lf 16040943787)) (node (node (lf 42334217805837) (lf 900815593925050414) (lf 42334217805837) (lf 42334217805837)) (node (lf 131404458746023) (lf 11275321422) (lf 131404458746023) (lf 131404458746023)) (node (lf 102158438002440724053245970) (lf 7969732108252646506510) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 65428660084791)) (node (node (lf 114908697059465) (lf 86871887822876) (lf 114908697059465) (lf 114908697059465)) (node (lf 93696104730989123407855654) (lf 900819989354315830) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 761883) (lf 9076770976141740277840) (lf 761883) (lf 761883)) (lf 3227913)) (node (node (lf 1286173) (lf 11677974574) (lf 1286173) (lf 1286173)) (node (lf 8523341879) (lf 1130504671069667342) (lf 8523341879) (lf 8523341879)) (lf 1876069) (lf 3342663))) (node (node (node (lf 4765048839) (lf 10940022812) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160329) (lf 7895981169550786134046) (lf 128105521160329) (lf 128105521160329)) (node (lf 128656552321162) (lf 1130537661385048152) (lf 128656552321162) (lf 128656552321162)) (lf 1067481769849749676)) (node (node (lf 112710479093893) (lf 100065222246416) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 810742499382820908) (lf 3691421747) (lf 3691421747)) (node (lf 121510599237781) (lf 7674584207470803320854) (lf 121510599237781) (lf 121510599237781)) (lf 16577896681)) (node (node (lf 7748434236364146507923) (lf 94568603549726) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 963880277863219272) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 6510321693) (lf 3326231)) (node (node (lf 12819095695) (lf 117659958689846) (lf 12819095695) (lf 12819095695)) (node (lf 13758963845) (lf 1130531059751780372) (lf 13758963845) (lf 13758963845)) (lf 1892455) (lf 3473755)))) (node (node (node (node (lf 548871) (lf 3342697) (lf 548871) (lf 548871)) (node (lf 10773348927599370608674) (lf 116561923440716) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 127008023060679) (lf 1130512369127571492) (lf 127008023060679) (lf 127008023060679)) (lf 15503777959)) (node (node (lf 110510650499207) (lf 13423108168) (lf 110510650499207) (lf 110510650499207)) (node (lf 7315234853) (lf 95668786921518) (lf 7315234853) (lf 7315234853)) (node (lf 61028331806791) (lf 7969669054559328321544) (lf 61028331806791) (lf 61028331806791)) (lf 130857723298000)) (node (node (lf 87420906365067) (lf 900812294115098640) (lf 87420906365067) (lf 87420906365067)) (node (lf 101716973740181) (lf 918829986595995694) (lf 101716973740181) (lf 101716973740181)) (node (lf 119311441649815) (lf 8707755005684329529380) (lf 119311441649815) (lf 119311441649815)) (lf 2056315)) (node (node (lf 30238650327059) (lf 1376334) (lf 30238650327059) (lf 30238650327059)) (node (lf 2056383) (lf 1130512367248523272) (lf 2056383) (lf 2056383)) (lf 14967038111) (lf 3326251))) (node (node (node (lf 729663413244969092) (lf 3211639) (lf 729663413244969092) (lf 729663413244969092)) (node (lf 10846928735012479320070) (lf 14362329174) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 48933703852041) (lf 1130533259983028262) (lf 48933703852041) (lf 48933703852041)) (lf 15638241449)) (node (node (lf 9597722763) (lf 1032259) (lf 9597722763) (lf 9597722763)) (node (lf 3154468879) (lf 109962437705800) (lf 3154468879) (lf 3154468879)) (node (lf 53331750395977) (lf 7674584201973245181964) (lf 53331750395977) (lf 53331750395977)) (lf 13724936101522781798452)) (node (node (lf 1140973577) (lf 7379517363785671557136) (lf 1140973577) (lf 1140973577)) (node (lf 9002857884217955877012) (lf 918833285130879028) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 9076861023945032040484) (lf 53332287348809) (lf 53332287348809)) (lf 3219847)) (node (node (lf 819742003734659206) (lf 11543740460) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 8389107757) (lf 972862741059141644) (lf 8389107757) (lf 8389107757)) (lf 942147) (lf 3350935))) (node (node (node (lf 1220741) (lf 3408255) (lf 1220741) (lf 1220741)) (node (lf 8486285992611741450374) (lf 918820092333621276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270217) (lf 1130534361642156102) (lf 14564270217) (lf 14564270217)) (lf 68726792478765)) (node (node (lf 86321394720907) (lf 95668451393582) (lf 86321394720907) (lf 86321394720907)) (node (lf 1071961176664260774) (lf 117659019493462) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16309215443) (lf 9002749776382260445198) (lf 16309215443) (lf 16309215443)) (lf 13798732086116386390070)) (node (node (lf 14026940557) (lf 98966515908636) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091751) (lf 100064014630966) (lf 105015777091751) (lf 105015777091751)) (node (lf 1810635) (lf 9076870070726705397868) (lf 1810635) (lf 1810635)) (lf 3195149)) (node (node (lf 85837127663780156267462668) (lf 112162266251316) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12819292335) (lf 1130531059349127182) (lf 12819292335) (lf 12819292335)) (lf 7852630117) (lf 3457359))) (node (node (node (lf 13355786375) (lf 10603749406) (lf 13355786375) (lf 13355786375)) (node (lf 8560118005452542083208) (lf 963857187447767070) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285802504266) (lf 1130537662458789992) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 69826438094895)) (node (node (lf 7526974222789667537028) (lf 9664315408) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12148170899) (lf 900814488709169196) (lf 12148170899) (lf 12148170899)) (node (lf 14832803989) (lf 9076861016248450646038) (lf 14832803989) (lf 14832803989)) (lf 2023641)) (node (node (lf 29139004465157) (lf 10603724830) (lf 29139004465157) (lf 29139004465157)) (node (lf 171527639580724) (lf 954875279510765644) (lf 171527639580724) (lf 171527639580724)) (lf 6241755165) (lf 3522845)) (node (node (lf 10671595665) (lf 13422362688) (lf 10671595665) (lf 10671595665)) (node (lf 14295867525) (lf 1130493676490096662) (lf 14295867525) (lf 14295867525)) (lf 7047274535) (lf 3375457)))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 95119098552453) (lf 13691240524) (lf 95119098552453) (lf 95119098552453)) (node (lf 117661167575174) (lf 1130517866685792292) (lf 117661167575174) (lf 117661167575174)) (lf 197919140266084)) (node (node (lf 110512261111941) (lf 639043) (lf 110512261111941) (lf 110512261111941)) (node (lf 90673421238057828838834188) (lf 900818892795478068) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 61028197556239) (lf 8560181037701221892104) (lf 61028197556239) (lf 61028197556239)) (lf 7986896979)) (node (node (lf 96217938927759) (lf 6420241635954756255760) (lf 96217938927759) (lf 96217938927759)) (node (lf 103916265447589) (lf 95665967857710) (lf 103916265447589) (lf 103916265447589)) (node (lf 135804653068487) (lf 7969930278730879074340) (lf 135804653068487) (lf 135804653068487)) (lf 2056435)) (node (node (lf 47832447049751) (lf 1376380) (lf 47832447049751) (lf 47832447049751)) (node (lf 2056363) (lf 1130533257969762312) (lf 2056363) (lf 2056363)) (lf 1585320401457348688) (lf 3244337))) (node (node (node (lf 2483101701) (lf 3309943) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 900812294920405020) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14564270279) (lf 1130512370469748792) (lf 14564270279) (lf 14564270279)) (lf 1908905)) (node (node (lf 7453250302387237781643) (lf 94569275613228) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7449468967) (lf 109962438099016) (lf 7449468967) (lf 7449468967)) (node (lf 14027432137) (lf 8707800028486463782924) (lf 14027432137) (lf 14027432137)) (lf 16443547861)) (node (node (lf 44531361882121) (lf 918813493921579024) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424767508531) (lf 900818889842688052) (lf 65424767508531) (lf 65424767508531)) (node (lf 1549291054346977352) (lf 7969930289725995352120) (lf 1549291054346977352) (lf 1549291054346977352)) (lf 3293443)) (node (node (lf 963870386419851398) (lf 11677466670) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 12684992669) (lf 1130534357749841932) (lf 12684992669) (lf 12684992669)) (lf 1990885) (lf 3506497))) (node (node (node (lf 1543577607) (lf 3539327) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 954848891231698972) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906121) (lf 1130531063778312272) (lf 128107668906121) (lf 128107668906121)) (lf 13429720636300764741676)) (node (node (lf 112710479093899) (lf 117653516173379) (lf 112710479093899) (lf 112710479093899)) (node (lf 8781505959233624260750) (lf 7379481350381815316524) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 48933972369429) (lf 8781623034677966864398) (lf 48933972369429) (lf 48933972369429)) (lf 16577880279)) (node (node (lf 1543675923) (lf 112160655638556) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669463) (lf 116553870327872) (lf 135802102669463) (lf 135802102669463)) (lf 2056415) (lf 3244303)) (node (node (lf 14832345229) (lf 12080382004) (lf 14832345229) (lf 14832345229)) (node (lf 4362592313) (lf 1130538755930636302) (lf 4362592313) (lf 4362592313)) (lf 1908965) (lf 3342675))) (node (node (node (lf 11208417415) (lf 11543273516) (lf 11208417415) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 810742502201393196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906480331) (lf 1108015258624950299) (lf 15906480331) (lf 15906480331)) (lf 16040943791)) (node (node (lf 7527046286980976582788) (lf 9664692240) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 16308920467) (lf 94566456492076) (lf 16308920467) (lf 16308920467)) (node (lf 48934106587207) (lf 7969741127546529169444) (lf 48934106587207) (lf 48934106587207)) (lf 16577667257)) (node (node (lf 117108525670547) (lf 116558836432926) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416639145) (lf 8456503374) (lf 12416639145) (lf 12416639145)) (lf 14832738461) (lf 3522847)) (node (node (lf 1294480) (lf 14362001472) (lf 1294480) (lf 1294480)) (node (lf 125358017413252) (lf 1130517865746268182) (lf 125358017413252) (lf 125358017413252)) (lf 7986798663) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3309935) (lf 1204357) (lf 1204357)) (node (lf 99517413499013) (lf 1015886) (lf 99517413499013) (lf 99517413499013)) (node (lf 1646665) (lf 1130534359360454692) (lf 1646665) (lf 1646665)) (lf 197919140249672)) (node (node (lf 7379454313395251101828) (lf 14362001475) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 846771849111306380) (lf 100066832941110) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100949364644900102929465358) (lf 9076770936559321677832) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16577880275)) (node (node (lf 711647915559436422) (lf 6715398548333900709904) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 134702591025301) (lf 900815591442022446) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 9002947946860493013028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 14020088513050675216444)) (node (node (lf 10256777044239291965446) (lf 100067101294636) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 4362575925) (lf 1130481581190922252) (lf 4362575925) (lf 4362575925)) (lf 876645) (lf 3178809))) (node (node (node (lf 9463472261) (lf 3219847) (lf 9463472261) (lf 9463472261)) (node (lf 100616656707719) (lf 774704906136551452) (lf 100616656707719) (lf 100616656707719)) (node (lf 128107132035271) (lf 1130533261190987832) (lf 128107132035271) (lf 128107132035271)) (lf 109412288176133265261412394)) (node (node (lf 24740957921293) (lf 810742501865848876) (lf 24740957921293) (lf 24740957921293)) (node (lf 96218744414351) (lf 116559507521614) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912656949392) (lf 6125057700878335901710) (lf 114912656949392) (lf 114912656949392)) (lf 1103514964915290292)) (node (node (lf 79724190736521) (lf 900799095546380304) (lf 79724190736521) (lf 79724190736521)) (node (lf 65424767508503) (lf 98964368638004) (lf 65424767508503) (lf 65424767508503)) (node (lf 14564368585) (lf 8560262136579375169606) (lf 14564368585) (lf 14564368585)) (lf 3514795)) (node (node (lf 1286299) (lf 116559910174766) (lf 1286299) (lf 1286299)) (node (lf 4362592303) (lf 1130485979371716622) (lf 4362592303) (lf 4362592303)) (lf 1892515) (lf 3211591))) (node (node (node (lf 2617368583) (lf 819744752043212816) (lf 2617368583) (lf 2617368583)) (node (lf 128104447402121) (lf 963862689837924382) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 1130538760359821392) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906676941)) (node (node (lf 95118293082253) (lf 11275468816) (lf 95118293082253) (lf 95118293082253)) (node (lf 4362444817) (lf 7379508371979579588652) (lf 4362444817) (lf 4362444817)) (node (lf 14564368595) (lf 8560027921910960783380) (lf 14564368595) (lf 14564368595)) (lf 16577650871)) (node (node (lf 12013707411) (lf 10469769244) (lf 12013707411) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 8456355904) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 9224371956932425629850) (lf 3277077)) (node (node (lf 10551960982613777399822) (lf 109963377180726) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 614467) (lf 1130504671472320532) (lf 614467) (lf 614467)) (lf 15906676901) (lf 3277145))) (node (node (node (lf 1122313) (lf 12080021539) (lf 1122313) (lf 1122313)) (node (lf 11745452171) (lf 94569274916908) (lf 11745452171) (lf 11745452171)) (node (lf 14027432077) (lf 1130537662861443182) (lf 14027432077) (lf 14027432077)) (lf 1958125)) (node (node (lf 43432789794827) (lf 711647910256951312) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638579221) (lf 819750793988456494) (lf 31339638579221) (lf 31339638579221)) (node (lf 48934106488855) (lf 9076545771971115532324) (lf 48934106488855) (lf 48934106488855)) (lf 16443580633)) (node (node (lf 117110136348821) (lf 10604232734) (lf 117110136348821) (lf 117110136348821)) (node (lf 516123) (lf 138004682096667) (lf 516123) (lf 516123)) (lf 6510338127) (lf 3260709)) (node (node (lf 352291) (lf 112163608428616) (lf 352291) (lf 352291)) (node (lf 47834058006599) (lf 1130534358420930582) (lf 47834058006599) (lf 47834058006599)) (lf 16577798375) (lf 3260771))))) (node (node (node (node (node (lf 548869) (lf 3228009) (lf 548869) (lf 548869)) (node (lf 1466531) (lf 13422788680) (lf 1466531) (lf 1466531)) (node (lf 98531217785703672605851654) (lf 891802890870751259) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911015)) (node (node (lf 1188989885118226438) (lf 524323) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 7315234859) (lf 95668786429998) (lf 7315234859) (lf 7315234859)) (node (lf 8707854109071898132620) (lf 7969624018563054534664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1941737)) (node (node (lf 81605370723237347941498886) (lf 783718703803252752) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 819750798014988334) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441748167) (lf 7674737337554715590692) (lf 119311441748167) (lf 119311441748167)) (lf 1777849)) (node (node (lf 954862087049461892) (lf 1376320) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2056381) (lf 1130493675550572552) (lf 2056381) (lf 2056381)) (lf 8523604047) (lf 3260711))) (node (node (node (lf 1204363) (lf 3228021) (lf 1204363) (lf 1204363)) (node (lf 8412526040113556504708) (lf 14228111444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 48933166964745) (lf 1130517866820010022) (lf 48933166964745) (lf 48933166964745)) (lf 15638257833)) (node (node (lf 1006739467) (lf 1015875) (lf 1006739467) (lf 1006739467)) (node (lf 1062952877763625100) (lf 109962437656640) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 44535523155985) (lf 6125057699778824273932) (lf 44535523155985) (lf 44535523155985)) (lf 68727329415221)) (node (node (lf 1187857) (lf 6715425569931664982032) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 95665968349230) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 8781695104366632828964) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3162371)) (node (node (lf 118208171532423) (lf 116559775957036) (lf 118208171532423) (lf 118208171532423)) (node (lf 4094074909) (lf 1130504670935449612) (lf 4094074909) (lf 4094074909)) (lf 843843) (lf 3359035))) (node (node (node (lf 11074117765) (lf 3539325) (lf 11074117765) (lf 11074117765)) (node (lf 127005338427527) (lf 85768349941788) (lf 127005338427527) (lf 127005338427527)) (node (lf 15638077641) (lf 1130522267014070342) (lf 15638077641) (lf 15638077641)) (lf 9224444023324234301610)) (node (node (lf 81000833945388945089052676) (lf 918829992434565166) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403384938639) (lf 116559507619924) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430150867) (lf 8560027918612425900046) (lf 14430150867) (lf 14430150867)) (lf 69826975162423)) (node (node (lf 14026940559) (lf 11275567132) (lf 14026940559) (lf 14026940559)) (node (lf 93696104730989123407855638) (lf 900819989488533558) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608356753915930) (lf 9076861048134287851600) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260681)) (node (node (lf 10478164980977407000588) (lf 100067638165556) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4228243487) (lf 1130512367651176462) (lf 4228243487) (lf 4228243487)) (lf 7315726437) (lf 3244363))) (node (node (node (lf 9597689991) (lf 10469531676) (lf 9597689991) (lf 9597689991)) (node (lf 828755251310133384) (lf 6715398556030482104350) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1679437) (lf 1130538760896692312) (lf 1679437) (lf 1679437)) (lf 1957999)) (node (node (lf 112711552835717) (lf 9664200720) (lf 112711552835717) (lf 112711552835717)) (node (lf 7717969971) (lf 819749694476828716) (lf 7717969971) (lf 7717969971)) (node (lf 16443449557) (lf 7969732112650693017622) (lf 16443449557) (lf 16443449557)) (lf 16577896665)) (node (node (lf 1220629) (lf 95668115193886) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 963880279742267464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 8389369941) (lf 3375389)) (node (node (lf 14966579343) (lf 12214599734) (lf 14966579343) (lf 14966579343)) (node (lf 15369674953) (lf 1130533258775068692) (lf 15369674953) (lf 15369674953)) (lf 7449944167) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3457387) (lf 155659) (lf 155659)) (node (lf 10773348923200854310916) (lf 117661435084876) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 118210990497927) (lf 936838887815544859) (lf 118210990497927) (lf 118210990497927)) (lf 9076870068535266164902)) (node (node (lf 110512261111943) (lf 13691543628) (lf 110512261111943) (lf 110512261111943)) (node (lf 4094009357) (lf 95668786937902) (lf 4094009357) (lf 4094009357)) (node (lf 44535523106831) (lf 7674584199774221926408) (lf 44535523106831) (lf 44535523106831)) (lf 1990771)) (node (node (lf 96216999387275) (lf 954855489643642896) (lf 96216999387275) (lf 96216999387275)) (node (lf 99517816152213) (lf 954858784151830574) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 8781541981979301953572) (lf 135804250415255) (lf 135804250415255)) (lf 1024123)) (node (node (lf 47830836371475) (lf 14228455508) (lf 47830836371475) (lf 47830836371475)) (node (lf 1466539) (lf 1130517864806744072) (lf 1466539) (lf 1466539)) (lf 14967029918) (lf 3391789))) (node (node (node (lf 1089541) (lf 3228023) (lf 1089541) (lf 1089541)) (node (lf 10847144912193109418018) (lf 1015904) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 57729796874249) (lf 1130534359494672422) (lf 57729796874249) (lf 57729796874249)) (lf 15638241481)) (node (node (lf 13624254603) (lf 963857187447791646) (lf 13624254603) (lf 13624254603)) (node (lf 7449468971) (lf 963880282695057480) (lf 7449468971) (lf 7449468971)) (node (lf 53331750395921) (lf 7969732107153134878732) (lf 53331750395921) (lf 53331750395921)) (lf 13724904574675183108148)) (node (node (lf 44531361898505) (lf 7822239221555506102288) (lf 44531361898505) (lf 44531361898505)) (node (lf 9002857885867424645268) (lf 98961281515572) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 53332287332425) (lf 7969930279830390702118) (lf 53332287332425) (lf 53332287332425)) (lf 3227907)) (node (node (lf 963857191810515078) (lf 11543756844) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8389107741) (lf 1130522263121756172) (lf 8389107741) (lf 8389107741)) (lf 548899) (lf 3375425))) (node (node (node (lf 1351813) (lf 3441023) (lf 1351813) (lf 1351813)) (node (lf 8486322021408760414342) (lf 918820094346887196) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012041) (lf 1130537660177088582) (lf 15638012041) (lf 15638012041)) (lf 68726792429645)) (node (node (lf 95117487743115) (lf 900818886352863267) (lf 95117487743115) (lf 95117487743115)) (node (lf 1071952929991475342) (lf 11275305056) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14430134419) (lf 9076536752677232869390) (lf 14430134419) (lf 14430134419)) (lf 13798732086116386258998)) (node (node (lf 14026940553) (lf 100066027552796) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 109956397858880) (lf 105015777091735) (lf 105015777091735)) (node (lf 2056413) (lf 9076897092324469669996) (lf 2056413) (lf 2056413)) (lf 3244301)) (node (node (lf 10537312397) (lf 12080234548) (lf 10537312397) (lf 10537312397)) (node (lf 12819292319) (lf 1130533258372415502) (lf 12819292319) (lf 12819292319)) (lf 7315693605) (lf 3178833))) (node (node (node (lf 10134610055) (lf 1376419) (lf 10134610055) (lf 10134610055)) (node (lf 1044936279962468488) (lf 918821190637289502) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249052440094493458444) (lf 1130538761970434152) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 13503516619794991923246)) (node (node (lf 7527046280383705464964) (lf 116557896908816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16308936883) (lf 900814491930394668) (lf 16308936883) (lf 16308936883)) (node (lf 16443416725) (lf 6789149506826970382372) (lf 16443416725) (lf 16443416725)) (lf 2023609)) (node (node (lf 46732801187861) (lf 109961766567966) (lf 46732801187861) (lf 46732801187861)) (node (lf 171528109367350) (lf 112158642536524) (lf 171528109367350) (lf 171528109367350)) (lf 8389369885) (lf 3359007)) (node (node (lf 10604478608) (lf 13690830912) (lf 10604478608) (lf 10604478608)) (node (lf 15369674885) (lf 1130494776001740822) (lf 15369674885) (lf 15369674885)) (lf 7986864231) (lf 3408225)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211631) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692598437) (lf 14227767374) (lf 125905692598437) (lf 125905692598437)) (node (lf 126457260597382) (lf 1130522264732368932) (lf 126457260597382) (lf 126457260597382)) (lf 1621353597059760200)) (node (node (lf 110512261177481) (lf 14228414548) (lf 110512261177481) (lf 110512261177481)) (node (lf 130303739125925) (lf 98967321575476) (lf 130303739125925) (lf 130303739125925)) (node (lf 61028197523471) (lf 7969930263337716285448) (lf 61028197523471) (lf 61028197523471)) (lf 7986896947)) (node (node (lf 96217938911371) (lf 7379472327789397770256) (lf 96217938911371) (lf 96217938911371)) (node (lf 103916265447573) (lf 900815588220796974) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976533143) (lf 8560226089090658467876) (lf 122609976533143) (lf 122609976533143)) (lf 2056427)) (node (node (lf 10256632915856606773254) (lf 1376382) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 2056347) (lf 1130534357481406472) (lf 2056347) (lf 2056347)) (lf 1585320401457315920) (lf 3309873))) (node (node (node (lf 1409392645) (lf 3342711) (lf 1409392645) (lf 1409392645)) (node (lf 100617059377319) (lf 92369446354972) (lf 100617059377319) (lf 100617059377319)) (node (lf 15638012103) (lf 1130517868027969592) (lf 15638012103) (lf 15638012103)) (lf 15638012073)) (node (node (lf 1155085) (lf 95668787241006) (lf 1155085) (lf 1155085)) (node (lf 4228243471) (lf 963882481718313036) (lf 4228243471) (lf 4228243471)) (node (lf 114912724066449) (lf 9076861010750892507148) (lf 114912724066449) (lf 114912724066449)) (lf 16443547829)) (node (node (lf 5435957261) (lf 79170072215568) (lf 5435957261) (lf 5435957261)) (node (lf 65425170178103) (lf 900818889976905780) (lf 65425170178103) (lf 65425170178103)) (node (lf 119311441764553) (lf 9076861034940148318264) (lf 119311441764553) (lf 119311441764553)) (lf 3326211)) (node (node (lf 7896026205551422750854) (lf 109962840309806) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 103915929829532) (lf 1130537656284774412) (lf 103915929829532) (lf 103915929829532)) (lf 1876131) (lf 3522881))) (node (node (node (lf 2617319431) (lf 10939924496) (lf 2617319431) (lf 2617319431)) (node (lf 128104447402149) (lf 963856090620674076) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769480) (lf 1130533262801600592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 15906726093)) (node (node (lf 86321394720901) (lf 10939777148) (lf 86321394720901) (lf 86321394720901)) (node (lf 4362461229) (lf 783720898397323308) (lf 4362461229) (lf 4362461229)) (node (lf 64327135158293) (lf 9076861011850404134926) (lf 64327135158293) (lf 64327135158293)) (lf 16577880247)) (node (node (lf 5570207763) (lf 10469621788) (lf 5570207763) (lf 5570207763)) (node (lf 100617327796375) (lf 117653516173376) (lf 100617327796375) (lf 100617327796375)) (lf 1728715) (lf 3260687)) (node (node (lf 8117414155484147122316) (lf 12080611380) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 4362575929) (lf 1130485979774369812) (lf 4362575929) (lf 4362575929)) (lf 15638241445) (lf 3391829))) (node (node (node (lf 13355901063) (lf 11677319203) (lf 13355901063) (lf 13355901063)) (node (lf 11745468587) (lf 819749701456150572) (lf 11745468587) (lf 11745468587)) (node (lf 13758980237) (lf 1108015261108060268) (lf 13758980237) (lf 13758980237)) (lf 16040911023)) (node (node (lf 1171471) (lf 9664708624) (lf 1171471) (lf 1171471)) (node (lf 8929043885775664726162) (lf 94566456721452) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 65426915254355) (lf 8560036937906308562980) (lf 65426915254355) (lf 65426915254355)) (lf 2007273)) (node (node (lf 117110136283283) (lf 117658348077086) (lf 117110136283283) (lf 117110136283283)) (node (lf 12416622761) (lf 963886876946251860) (lf 12416622761) (lf 12416622761)) (lf 121510263619740) (lf 3178789)) (node (node (lf 1278096) (lf 786496) (lf 1278096) (lf 1278096)) (node (lf 125358554284164) (lf 1130522263792844822) (lf 125358554284164) (lf 125358554284164)) (lf 7986798631) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3342703) (lf 1335429) (lf 1335429)) (node (lf 125906229502117) (lf 1032270) (lf 125906229502117) (lf 125906229502117)) (node (lf 48933703852103) (lf 1130537657895387172) (lf 48933703852103) (lf 48933703852103)) (lf 1908967)) (node (node (lf 900812293645844612) (lf 786467) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877763674276) (lf 900819992307105846) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644899552838074382) (lf 9076861008551869251592) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 16577880243)) (node (node (lf 783705509597364358) (lf 783705504295010320) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 103915996881045) (lf 918829989817319470) (lf 103915996881045) (lf 103915996881045)) (node (lf 8191327264458147414166) (lf 9076734923155465437220) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 14020088513050138345532)) (node (node (lf 100615985488019) (lf 11543248940) (lf 100615985488019) (lf 100615985488019)) (node (lf 4362575917) (lf 1130484879725854732) (lf 4362575917) (lf 4362575917)) (lf 942181) (lf 3211577))) (node (node (node (lf 10000343173) (lf 3375485) (lf 10000343173) (lf 10000343173)) (node (lf 127005875314855) (lf 7379481341585722294300) (lf 127005875314855) (lf 127005875314855)) (node (lf 114912455614601) (lf 1130534360702631992) (lf 114912455614601) (lf 114912455614601)) (lf 16040960235)) (node (node (lf 42333143965709) (lf 900814494413422636) (lf 42333143965709) (lf 42333143965709)) (node (lf 131403384971431) (lf 117659019165774) (lf 131403384971431) (lf 131403384971431)) (node (lf 1728595) (lf 6789140487533087719438) (lf 1728595) (lf 1728595)) (lf 2023543)) (node (node (lf 9731956877) (lf 918813497142902800) (lf 9731956877) (lf 9731956877)) (node (lf 65424633258007) (lf 918834384642506806) (lf 65424633258007) (lf 65424633258007)) (node (lf 119311374647496) (lf 8781623065464292442182) (lf 119311374647496) (lf 119311374647496)) (lf 3547567)) (node (node (lf 1302683) (lf 117659421818926) (lf 1302683) (lf 1302683)) (node (lf 4362592287) (lf 738675560569667598) (lf 4362592287) (lf 4362592287)) (lf 1990891) (lf 3227975))) (node (node (node (lf 4764852231) (lf 918823943845543952) (lf 4764852231) (lf 4764852231)) (node (lf 101716168319113) (lf 92369580720158) (lf 101716168319113) (lf 101716168319113)) (node (lf 15772262603) (lf 1130531064315183192) (lf 15772262603) (lf 15772262603)) (lf 15906676909)) (node (node (lf 112710479126669) (lf 94567664025616) (lf 112710479126669) (lf 112710479126669)) (node (lf 167130062766124) (lf 810742496161595436) (lf 167130062766124) (lf 167130062766124)) (node (lf 119311307530389) (lf 9076861015148939018260) (lf 119311307530389) (lf 119311307530389)) (lf 135805995245751)) (node (node (lf 14161191059) (lf 10469998620) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 116554675683392) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510321749) (lf 3162391)) (node (node (lf 10671546511) (lf 112162400469046) (lf 10671546511) (lf 10671546511)) (node (lf 680003) (lf 1130512368053829652) (lf 680003) (lf 680003)) (lf 2007269) (lf 3342681))) (node (node (node (lf 1188959098322862084) (lf 12080930868) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15772016811) (lf 963864889532268588) (lf 15772016811) (lf 15772016811)) (node (lf 121510062301325) (lf 1130538762373087342) (lf 121510062301325) (lf 121510062301325)) (lf 16040960209)) (node (node (lf 25840603750407) (lf 7379409277394614468624) (lf 25840603750407) (lf 25840603750407)) (node (lf 64325255864371) (lf 7379517380278345973806) (lf 64325255864371) (lf 64325255864371)) (node (lf 65426915254295) (lf 7305739405685070168100) (lf 65426915254295) (lf 65426915254295)) (lf 16443580601)) (node (node (lf 117110136283269) (lf 11544100908) (lf 117110136283269) (lf 117110136283269)) (node (lf 94905178124558540946620442) (lf 1130480481410842632) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (lf 8523620447) (lf 3309861)) (node (node (lf 417827) (lf 13422411848) (lf 417827) (lf 417827)) (node (lf 56630687948871) (lf 1130537656955863062) (lf 56630687948871) (lf 56630687948871)) (lf 15638257863) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3260777) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 13422805064) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 891802896575283236) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16577781959)) (node (node (lf 1188989885118226436) (lf 1335360) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 59926403964941) (lf 900815594260594734) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523139655) (lf 7674485120582419595272) (lf 44535523139655) (lf 44535523139655)) (lf 1941713)) (node (node (lf 81605370723245044590043146) (lf 819747500822282256) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 64324987297813) (lf 819750798149206062) (lf 64324987297813) (lf 64324987297813)) (node (lf 122610110881991) (lf 7969885242734605287460) (lf 122610110881991) (lf 122610110881991)) (lf 15638143161)) (node (node (lf 954862087519248516) (lf 13423149128) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1564851) (lf 1130494775062216712) (lf 1564851) (lf 1564851)) (lf 6375989279) (lf 3309863))) (node (node (node (lf 1335435) (lf 3342709) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 14362083414) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 1130522264866586662) (lf 57729259986953) (lf 57729259986953)) (lf 128108608430249)) (node (node (lf 2885804043) (lf 1032227) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 117659019165760) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 6789140486433576091660) (lf 53331750412361) (lf 53331750412361)) (lf 68727329300533)) (node (node (lf 9346855575561) (lf 810727102059282448) (lf 9346855575561) (lf 9346855575561)) (node (lf 9002857885867424759956) (lf 7379517383576880857140) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1777753) (lf 9003056033251550101540) (lf 1777753) (lf 1777753)) (lf 3187075)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 8389107765) (lf 1130512367516958732) (lf 8389107765) (lf 8389107765)) (lf 942187) (lf 3391803))) (node (node (node (lf 1155205) (lf 3359103) (lf 1155205) (lf 1155205)) (node (lf 6715398561535624495238) (lf 85770228989980) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14027399305) (lf 1130531063107223622) (lf 14027399305) (lf 14027399305)) (lf 1941613)) (node (node (lf 81000834017446539126980612) (lf 95668451147822) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 131404458745999) (lf 117659019247702) (lf 131404458745999) (lf 131404458745999)) (node (lf 16309199059) (lf 8707601871202370748430) (lf 16309199059) (lf 16309199059)) (lf 69826975031351)) (node (node (lf 9731940489) (lf 94568469331996) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730988573316399126) (lf 918834385984782390) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1827037) (lf 9076861052532334362712) (lf 1827037) (lf 1827037)) (lf 3293449)) (node (node (lf 10478164998020038606868) (lf 12080119860) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341871) (lf 1130517865209397262) (lf 8523341871) (lf 8523341871)) (lf 7852597349) (lf 3391821))) (node (node (node (lf 10134560903) (lf 10603487262) (lf 10134560903) (lf 10134560903)) (node (lf 1044936279962468516) (lf 783713200876404766) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162635) (lf 1130533264412213352) (lf 59928820162635) (lf 59928820162635)) (lf 69826438324303)) (node (node (lf 112711552966797) (lf 109960827043856) (lf 112711552966797) (lf 112711552966797)) (node (lf 92487031301390908245950482) (lf 94564442964012) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14564368533) (lf 8560027923010472411158) (lf 14564368533) (lf 14564368533)) (lf 16577896633)) (node (node (lf 29139004465171) (lf 98966650126366) (lf 29139004465171) (lf 29139004465171)) (node (lf 1515577) (lf 963880279876485192) (lf 1515577) (lf 1515577)) (lf 6241820701) (lf 3391773)) (node (node (lf 105014031999119) (lf 12214829110) (lf 105014031999119) (lf 105014031999119)) (node (lf 14295834757) (lf 1130537656821645332) (lf 14295834757) (lf 14295834757)) (lf 7986815079) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3195245) (lf 286731) (lf 286731)) (node (lf 10773348927598900822020) (lf 13690994764) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 127008023044231) (lf 936838892849070116) (lf 127008023044231) (lf 127008023044231)) (lf 1908841)) (node (node (lf 92918464454789) (lf 13690830915) (lf 92918464454789) (lf 92918464454789)) (node (lf 7315234829) (lf 819754099502661684) (lf 7315234829) (lf 7315234829)) (node (lf 52232238784527) (lf 7674737322161552801800) (lf 52232238784527) (lf 52232238784527)) (lf 7986913395)) (node (node (lf 87420906365063) (lf 963862688898400272) (lf 87420906365063) (lf 87420906365063)) (node (lf 134702322573477) (lf 95663954591790) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 9002902910864219226148) (lf 135804116164807) (lf 135804116164807)) (lf 1040507)) (node (node (lf 47832446984211) (lf 14362673238) (lf 47832446984211) (lf 47832446984211)) (node (lf 2056371) (lf 1130522262853320712) (lf 2056371) (lf 2056371)) (lf 12986944728738600517712) (lf 3178801))) (node (node (node (lf 872488965) (lf 3252619) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1032288) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 57730333745161) (lf 1130537658029604902) (lf 57730333745161) (lf 57730333745161)) (lf 15638241449)) (node (node (lf 11476787339) (lf 89620801880094) (lf 11476787339) (lf 11476787339)) (node (lf 4228243495) (lf 109962437853256) (lf 4228243495) (lf 4228243495)) (node (lf 53331750363153) (lf 8560027917512914272268) (lf 53331750363153) (lf 53331750363153)) (lf 16443662549)) (node (node (lf 5435957263) (lf 819734305340571664) (lf 5435957263) (lf 5435957263)) (node (lf 1499191) (lf 98962489475124) (lf 1499191) (lf 1499191)) (node (lf 12691792317210438565960) (lf 9076861025044543668262) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3260675)) (node (node (lf 963870386419851410) (lf 98967723868206) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12685058221) (lf 1130531059214909452) (lf 12685058221) (lf 12685058221)) (lf 106994141370981130044981282) (lf 3408193))) (node (node (node (lf 1105927) (lf 3473791) (lf 1105927) (lf 1105927)) (node (lf 8486322024707295297670) (lf 963856087936253980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107668971721) (lf 1130538759688732742) (lf 128107668971721) (lf 128107668971721)) (lf 68726792429613)) (node (node (lf 112709673787531) (lf 112161125564492) (lf 112709673787531) (lf 112709673787531)) (node (lf 1071961176664260750) (lf 11275321440) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16309182611) (lf 7969885230639977381902) (lf 16309182611) (lf 16309182611)) (lf 13798700558169410289718)) (node (node (lf 936828446616682632) (lf 10469507100) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101717107859607) (lf 963880277192015936) (lf 101717107859607) (lf 101717107859607)) (lf 1827027) (lf 3162383)) (node (node (lf 12684861589) (lf 116560312827956) (lf 12684861589) (lf 12684861589)) (node (lf 12819226783) (lf 1071941932995690510) (lf 12819226783) (lf 12819226783)) (lf 7852564517) (lf 3244369))) (node (node (node (lf 11208351879) (lf 1376323) (lf 11208351879) (lf 11208351879)) (node (lf 1044936279962452104) (lf 963857190132301854) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14027432139) (lf 1130534364192292972) (lf 14027432139) (lf 14027432139)) (lf 13503584176538449985582)) (node (node (lf 7527046286980976582794) (lf 117657408552976) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12282388627) (lf 94566456344620) (lf 12282388627) (lf 12282388627)) (node (lf 9003002018649834406036) (lf 7305658340891777351716) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 16577798361)) (node (node (lf 10182981059645083369476) (lf 112160789856286) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101717107974313) (lf 117656066375758) (lf 101717107974313) (lf 101717107974313)) (lf 14832804045) (lf 3408159)) (node (node (lf 10604478608) (lf 639040) (lf 10604478608) (lf 10604478608)) (node (lf 125358554317000) (lf 1130504671606538262) (lf 125358554317000) (lf 125358554317000)) (lf 7449927751) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3244399) (lf 1106053) (lf 1106053)) (node (lf 99517145063557) (lf 14362001486) (lf 99517145063557) (lf 99517145063557)) (node (lf 1035945575462789254) (lf 1130531060825522212) (lf 1035945575462789254) (lf 1035945575462789254)) (lf 1621353597059760200)) (node (node (lf 756683911430455428) (lf 14362001443) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130304812884133) (lf 98967321804852) (lf 130304812884133) (lf 130304812884133)) (node (lf 100949364644900102929465414) (lf 8560226073697495678984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16577896691)) (node (node (lf 96217938911367) (lf 7527046280379342618640) (lf 96217938911367) (lf 96217938911367)) (node (lf 101716973625493) (lf 7896107279136445759534) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653068439) (lf 8707800041680603316260) (lf 135804653068439) (lf 135804653068439)) (lf 14020088513050675347548)) (node (node (lf 10256777031044682629126) (lf 95669054717996) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150015983770) (lf 1130537656016338952) (lf 9224227824150015983770) (lf 9224227824150015983770)) (lf 1585320401323098192) (lf 3195187))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 96218610196615) (lf 92369446502428) (lf 96218610196615) (lf 96218610196615)) (node (lf 13490512009) (lf 1130522266074546232) (lf 13490512009) (lf 13490512009)) (lf 15638012073)) (node (node (lf 24740957888523) (lf 95668786454574) (lf 24740957888523) (lf 24740957888523)) (node (lf 7449468943) (lf 112161461108812) (lf 7449468943) (lf 7449468943)) (node (lf 14027432081) (lf 6051198666989325418510) (lf 14027432081) (lf 14027432081)) (lf 16443416757)) (node (node (lf 5435957257) (lf 954842291477413904) (lf 5435957257) (lf 5435957257)) (node (lf 31339772698647) (lf 918833286473154612) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384981) (lf 7969930297422576746566) (lf 14564384981) (lf 14564384981)) (lf 3416479)) (node (node (lf 237595) (lf 112161863598126) (lf 237595) (lf 237595)) (node (lf 1564735) (lf 1130538755796418572) (lf 1564735) (lf 1564735)) (lf 1925351) (lf 3547567))) (node (node (node (lf 4764803079) (lf 9664225296) (lf 4764803079) (lf 4764803079)) (node (lf 101716168335497) (lf 85770363469852) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 1130534362313244752) (lf 5302231115) (lf 5302231115)) (lf 15906726061)) (node (node (lf 95117487743109) (lf 85771570872336) (lf 95117487743109) (lf 95117487743109)) (node (lf 3154485265) (lf 783720901484331052) (lf 3154485265) (lf 3154485265)) (node (lf 64327403610133) (lf 7305649324896429572116) (lf 64327403610133) (lf 64327403610133)) (lf 16577781975)) (node (node (lf 3422740499) (lf 116558702215196) (lf 3422740499) (lf 3422740499)) (node (lf 135801968418967) (lf 6443089984) (lf 135801968418967) (lf 135801968418967)) (lf 2056403) (lf 3522833)) (node (node (lf 1302559) (lf 12080627764) (lf 1302559) (lf 1302559)) (node (lf 1441187619047702584) (lf 1130493676355878932) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 16443613413) (lf 3178841))) (node (node (node (lf 13356032135) (lf 11678277678) (lf 13356032135) (lf 13356032135)) (node (lf 11611234443) (lf 94569274802220) (lf 11611234443) (lf 11611234443)) (node (lf 14832771277) (lf 1108015258960576620) (lf 14832771277) (lf 14832771277)) (lf 131407344877742)) (node (node (lf 43432789811215) (lf 6346391609265000529936) (lf 43432789811215) (lf 43432789811215)) (node (lf 1482805) (lf 810743594733699118) (lf 1482805) (lf 1482805)) (node (lf 48934106587159) (lf 8707610890496253411364) (lf 48934106587159) (lf 48934106587159)) (lf 2007257)) (node (node (lf 99516339626117) (lf 10603986974) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717040857256) (lf 117656200904790) (lf 101717040857256) (lf 101717040857256)) (lf 1826911) (lf 3195173)) (node (node (lf 303139) (lf 1015872) (lf 303139) (lf 303139)) (node (lf 125358554316932) (lf 1130531059885998102) (lf 125358554316932) (lf 125358554316932)) (lf 6912794663) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3482023) (lf 1138823) (lf 1138823)) (node (lf 125906229436549) (lf 117661971955796) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874311) (lf 1130538757407031332) (lf 57729796874311) (lf 57729796874311)) (lf 15638257865)) (node (node (lf 900812294115631238) (lf 1335392) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 1062944631225090188) (lf 100066833055798) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 6051171644292049518604) (lf 1712209) (lf 1712209)) (lf 9224480056519836713138)) (node (node (lf 783713206245908618) (lf 7379481334988652527632) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 134702859460773) (lf 918829989951537198) (lf 134702859460773) (lf 134702859460773)) (node (lf 9076798002144061571222) (lf 8560262117887677497380) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529118)) (node (node (lf 118208171532435) (lf 109962706092076) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362575901) (lf 1130485979237498892) (lf 4362575901) (lf 4362575901)) (lf 827459) (lf 3277113))) (node (node (node (lf 11074084997) (lf 3391869) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774343) (lf 810733701276532764) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502125705) (lf 1130537659237564472) (lf 119310502125705) (lf 119310502125705)) (lf 15906726059)) (node (node (lf 42334217707533) (lf 810743593928343587) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384971407) (lf 11275075662) (lf 131403384971407) (lf 131403384971407)) (node (lf 7718232147) (lf 7305649321597894688782) (lf 7718232147) (lf 7718232147)) (lf 69826975260759)) (node (node (lf 114908697059469) (lf 963849490866487312) (lf 114908697059469) (lf 114908697059469)) (node (lf 65424633159703) (lf 100063880151094) (lf 65424633159703) (lf 65424633159703)) (node (lf 778333) (lf 9076861042636729712710) (lf 778333) (lf 778333)) (lf 3178761)) (node (node (lf 1269907) (lf 11677728814) (lf 1269907) (lf 1269907)) (node (lf 8523358271) (lf 1130493675953225742) (lf 8523358271) (lf 8523358271)) (lf 1925283) (lf 3260743))) (node (node (node (lf 2617434119) (lf 89619862126608) (lf 2617434119) (lf 2617434119)) (node (lf 128105521160357) (lf 6420241643651337650206) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980235) (lf 1130533263338471512) (lf 13758980235) (lf 13758980235)) (lf 15906480301)) (node (node (lf 112711552868493) (lf 95667175669776) (lf 112711552868493) (lf 112711552868493)) (node (lf 167128854790160) (lf 810742497369554988) (lf 167128854790160) (lf 167128854790160)) (node (lf 14295916693) (lf 6125057705276382412822) (lf 14295916693) (lf 14295916693)) (lf 1112522164304265398)) (node (node (lf 12013723795) (lf 10470015004) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 8322285632) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6510321741) (lf 3211543)) (node (node (lf 12819095703) (lf 12214452278) (lf 12819095703) (lf 12819095703)) (node (lf 14295867593) (lf 1130517865612050452) (lf 14295867593) (lf 14295867593)) (lf 16443547813) (lf 3359067))) (node (node (node (lf 9740205138888510980100) (lf 12080144436) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8633859947400709554314) (lf 94569275064364) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 15906611405) (lf 1130538762775740532) (lf 15906611405) (lf 15906611405)) (lf 1958121)) (node (node (lf 43432789794823) (lf 7526983229984559317008) (lf 43432789794823) (lf 43432789794823)) (node (lf 64324987412501) (lf 819750794927980590) (lf 64324987412501) (lf 64324987412501)) (node (lf 65426781003799) (lf 7674674287159932289060) (lf 65426781003799) (lf 65426781003799)) (lf 16443449529)) (node (node (lf 810733704834072708) (lf 11678318638) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564861) (lf 1130481580922486792) (lf 1564861) (lf 1564861)) (lf 6510338079) (lf 3162407)) (node (node (lf 1351843) (lf 116561655005256) (lf 1351843) (lf 1351843)) (node (lf 47834057990151) (lf 1130538756467507222) (lf 47834057990151) (lf 47834057990151)) (lf 15638257831) (lf 3342691))))))
set_option maxRecDepth 524288 in
private def p32594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19b43f4881a9dc71bd468d4e2983f20154043c5f51c5102160428001010d3b861a8824c9dbf0ce43f487871da13b762788edb865e06c276cc28d05060df2760cd151b763b0276bc51919c51b462f88ec68d9b09f41cb45a38da2168c3664ec19a2a3b0476ac7011a293b4e0258ecc9da307e42fb82309bbf17fc6ef4ecf805a00c466c84e70ba63b3622483f49d8b07e419b8ec49d9707746604ec584623b143bf4ec9856208ba763c67f1a313b1641c873f01093b0e3e08ea5045d3b0668280571a2602143a487ab0f863af475d4ebf839a010c2364ebd87b217cc27c84069d771ba468e4eb98c1e099a75bc68f0d9d39fe73f87889d6b0cdc1828df31cd53ace00b85dd09ca0fd2758c5eb066e39ac7088ea09d5f1ee4756c8391d571cfc0414ea984d6261a753c1cd03e93a963f487869d47120c0764ea18b8a185a74fc6010dbe16f433b4e9d8c2e3a6e6ff88009d330d4c68e4e97856608ba74ac12b1982077441f4e9399823a460ee81ae907f04940958e2f1981148e21b883e8a4314842a785229d1f01dc6ce4e8d898a147a745c6970bba1702744c5dd09ca3812743c0530332000c0414e858bce1a3c36784f10a0613f46828d1300ee182c21984169d07010c71bc1cd1c6d3a0619f8e6a9cff1eac40586129cfb00cc0178caa9cf70f6420381971cb61efa73cc4fb140139de2f98503080d39d60f08e469ce7394c02b88091ce3020c737c7e90e8d39b6033809c86c7181c035841686c30d841c383629beb07dc6fa4e6b83f2397a734c1f9067208c4733ce110c3139960fc82b1045e040c731c7830ea720bc3a94e6183f208bc70e80829cbf17ac02f82309cbb07e40a98337046206643c28e5b90321d8272cc26308a6027a196c21702fa0ca619683810651395e0dc870f0afa0f243908d5703b1362603b8d8883670e841cd839d15c106be0d98021035d39560ac817e9ca717a430b4e518bc20892727c35906a6099a726c4df0ab5392e05580e89c930f2c1ad4e4782b206b2722c7ab101508360fb803705220832721c159030939060bd83269c7f02ac0764e3d82b202ac0154e3b840238e6304824e909b047413b80ab05451ea61be87b70f510d161a28837909a1e6641b87989c6f02ac0754e35898e1a7a3ddce310f7538ce4018e319076208a717c0ab023538b61018277005538ae02b8e0c9c530ce41184e2780461702712c5f7080b0f642024e2387b2018c2034e2185d20e5a70fc2010c0a170270ec1210e7d386e12b860500d2092a3bbc0810eee20ec3a04e19900a385e41787929c2b1854709c22f1c2304844004e0f90721e3a706c3d9080a382e04087b910721cfa704c42d083e2e2a703cc3f06022f9a702c44b107f01041fa469b8b821c4c34d855a8e6f20fc39b87ed0b211c661d087189c07158438b4e0187b210026ffc8390f7137f619c8a9c9bf707dc10647198e1a1c626fcc067013137de3a687789beb0c042e48039041d37ce1b5877f10721e6a236c159030103ce22b855f08d903be077801901e537c60dc83c50202076a6f7c3ab0ca21c726f6c7ef0fe21eca6f5c1b70b22135c0e341838306006c0c340a183fe00fc2ef831904ba088a04fc0a1002e027a6f4c04b07e1379e01280210b16046a395c0150e561ca26f2c64108c5363e03a8d8e9bc7164c3918de19aaa1faa6c7c5191b1d377e100834f04b209326eec5e50c31376e2e4820c8e6325fc33589948e4f1e6c3cf87270e6220a44038dd98d9e167430b4dd783ba06b4012811a9bab0bc41cb4dd38ade12126e8c6b70e11373e174835c9b9b012c0c24dcb809613b40c24dc99b621e726e3c7310fb614c26c1c1bb1b0537160ac81b09b8720643cf4dc183fe01340154dbf898a156a187c30f063e0e5a6dec477097536ee21a8daa8eb309d414d4009801200043ac48139072204a5e7cbd1179e156a6dccdb1100536de2f0804d07e536d630184189b6707740d5802502311d660b787590a6136c641d87769b5f077408f44398a1610e42094dad887636ae2fe84149b53142c21c84169b4f056c1cb4da580920c840c24d6183ba3582059c1c10165368e40c87da9b07156c1c281d48edb360c3b64da1861e177c34c86ba9b2b36543b64d9f8cca0b3a38bc70d0e2d358608d802503551f2e6b087ca9b3b182c20a4d9b8c1209326ccc201049d365e0ac81aa9b2b21243f54d9382f205cc0154d9184ea0b3a6c7c607083136366c285929b17182c20c4d818402182c127474d905e1d323e4c8490f911d6e40c875a902320bc40847599b021d626c4c60b0499361e3b387ec8e731ce43e5478d90821e326c2cd5d0fd9360e424883c9b0320ec3ec4d7f84ea0b2a6bec73b108535ee6aa883c9af3080c10283969aef09d41504d638e1a358a6bacd6507ad35ce3d7876790821d9a6b8c211075e0a6a238c4710ab535be0b286a109dd35b603a84149ad70ba46b4c275075e0e5a6b3c1b70ada071a6b2cd5d0f5d23f649d810111f9358e2b6871a8f6b17741fa412190721dfa08fc11f003e048239ec73d0f691fd639387f50b5d358640f884e9abf13142774d5d908220fa6adc7ad1ab321243b64d5790a21dc63f887709aab21244234d53816a0a826a8c3af05391da642388490f591cee39d87689a9f15ec2c94597836e158c1cf81c68b2b06e42bf83bd03b114fe2cb853f0b29) (ReplayFast.packedGroup 6 0xf642898f539cee3d463758d1c9e83171c7294ee18c123b8276ac513080d3b3e3738e458c2a171c68d4de780fe183c382826e9adb01dc6c54481809608046098c0f024a04ac0988cc1195601bc0558e370056120423a815d1bcd345672287488f2b020c3b0c7490f56202c30a451380fe109c2f487c10f721fa441c880903371cfc04180851dfa3a8468b407f9a2a3b542fe807f0836066c7a58c8c8337345476a85fd00fe106c0cd87608a1f387403e419b83363d4402a8d151daa17f403f841b1826303c19f8d1d0ba63d0400b807107ea0fcc660856f02560ac43ca84110a26143a3cac47508e632ac73e8d1700fa0a3c3a382df0fd21e520cdcd151daa17f403f841b1ea634747678d1303361d866b68ce283373d440fc80550bea08c43c288190ec21dfc41c873f1daa13f40cd819903ae000c03e8125025604c46608cab00e238ba767cf5103f201547a98d1d0bea08c43bf88390e7e345476a8ecf1e8201c4660812b00f93d4e03f841b1a2a3b542fe8f5100aa07e47aa8ce31e8201c466082b104561dfc3c2883910321cfc3b08f529eab01d428c84169ea701fc7a880551a2a3b542fe841b1e8201c4660812b00fa000c0cc84f108213d4668a8ed50bfa01fc20d8de319e11fde33685af102a20ec3fb4f4f80be39727a6c56f09dd3d2e03584149e8f106c20a4f419daa01fc20d8dab1a29378e03b84148b47168c1b683bf105715f46f140138bda18e4367882b106a20ec3d587f70ec616bc00981989dab34546828ed5009e3d1c646806700d201946718cf1198207e42fb8f4119fe1c1c37886fd1a26347468d84fb067e1a3c367883110321e1415882329e833d1c6468f4b1e82344a7a5ced51e8e32340348cf100ce338c19b8d050bee013c68a86ef0df6347468d85030d1e1b3c41888190f0a3cf27a3ced5009e005c682807f083634542128d130e0e1bbc37d85d30e8a0fd467f8d1d1a3633641948537060a3b8c4e88cf10a0601cc6714f419daa01a4678806719c6005c682807f083634542e983f308ca3d02771c3051e91203e41d880e9dab341403f841b1a2a3b543838f469dab341476a807f1a26345420d8425191a33fc7968cf100c617dc7a58d1d09f20ce404387890f5620d4367868f1dc53d2e3748d149e930ce46f980869e8f344c2128f4719191d3e41c874e902f20bc40b4f4784c63caa7a2ce0f05bd3d0e01281229e2b07e478a4f4180c60cdc27d8f3d0f021e1441d88190e961d840cc819b000600340eb81f303e204940a381c3018a32aa782c03d013920763c487ab10391d162e98744904f1e2435687ab104d3bb60ee81ac8a1b018c2864ed38032046a764c14101313b1e1478ec119553aee0a0883e8e8b139c76946d190921e941be44418ec220643a2407f9a2a110403f8071198201ac646807719e2013c09580850e8e1fa43c386d10be520ce31785c08fb7170c2738e0480ff3454220870300fd17ce0fc8ec880ff341403f806919e217dc67f806719c60f6402785f31a2613ec78245f380d20194033845319e233fc67183371982276c1588f1d136901fe67f8d05191a17cc689807f1d7633c2075c3df01d501fe646806f198204ac6828c8d0be6344c0398ce309f6005c010807f006239f466c81cd0302134429887db10323bb203fcd05191a01bc660804f00fe1d243d587c31e7e3b1a2f9c04f0be601cc0368cf119823b3c2fb82b11cc117ce67f83d9009e338c37786fb1a3a346c2f98503067639dc34788329e7f17bc24a84049e7b0cdc7684f3b807a0262797c635013120fe0208098888320fc6468d151e5e17f422084149e7308046c44f379cc6041279ac6db06c13cbe41f8c8d1a2a1c0c3188f2e9e6700f404b47299e2e1ca46554f3186520c144704f2f9a0a3cb46788cff0e02344c75dcebb1de7018c7794f2d84b63cae020809c9e0b0cdc7824f2999b233fc68d8329060a2722793c6db0a413a6627884f91d3206c2792cea5080d14367688087065e143468e4f23820a3c863a987bc9e3f15542a8851a8e531ca40a08cc08e5317dc03181f907b20ac4052822f1cca1e043c481d710761eac39487c3080e13c472381ad19b2054401a80149e0b3c142034f1d9c920f2c78dc38d05913c6613a829e9e2f00ec0a380969e2b08bc1708e0f9c1e1dfa760c03b028e02623aec8390eb920fe68a883f1d813c4e19d86ce9e230cdc1184eff808e3bfa780c59f0b3a16642818e77067620ce3e088330d9d3bd618a830b072d3bce75e8ea5010f07e40434ed786720cdc76b8d1c9dbf0494779483f8e0620fc77a4e9582623a54655483f8dd2347467f8131195604ac660812500ae20fc7808cf11dbe1f02787c6390ca53c360e680ea9e17054c0cc4f0983ae38ba0f6c1cd03d9046e0ee811a9e0f0f6419f8e771e0b3b44752cea50f8120fe1008057024a304c607812b0262330465580ab1e021ee441c873f1e0600b40188cd91c6e00ac240847502ba156c0f2883e9e07015c0414f0187b239dc67181dd1c5d3bfe24183f29dfb04c4655803119b23bee2418e369df3120477bc4750ab5143e287855a9deb36ec6824de79bce156a286c50d03613bce055811c9de30a9c08e4e37808604940958e3719813bbe02b8ebc9ddb1d140424eeb8f5620d2774c83b0fee16ba419c7e910653b9e100824c9dcb20e4414481b8f82)) (q (ReplayFast.packedGroup 6 0x73e6828335039e336439487a58dda3472394c72900fd1b2e3478503067e1b2a19ac07f0336344c68287a51d12346c2e3841b066a33c40fc85e91822066c606c04100ca303404c4c1199820ac473f822e981b05040cd484780320472411c1f9056638523d2c1cf066a33c468284811a251e8e020844b1cd912062408ce31e0e1bcc68e448183f201fc2f483d90902346c2e38e53100220e43bf87b9046208bc203832f056213c47494335839e336403f8d05033601a412b8de71a3a0cd46898729884613e475e87b910721f5c29884d70d1b1be468d43358336073c12b8069066a106c7954335839e34140cd825700d2379c68e807f0bd20f6419a8ce30d1a39da19ac19b04ae01a4100807f0bd20f641a78247049a181468c833509e2101c346c7c10fd220242408e448b47171c30844819d12066a19ac2a7033606bc0d881d70036025c092811319823cfc24a87bd0ea604220e7cd05039e344c67f8cd900fe17a419a8cf10902338c27d8e5c8903066c03f8d1308460cd4678804100ce120404b81250e51120603f8eb9066b01fc21185e907b20cd467184fb080e1f043f488090b450cd619a8d1d0c12080403f84230bd20f641a883590b46200c400883b1072208c3dc840709e206bc34684811a311a3603f8cff19b21a5c68d83290b8e0c1426b89cf0d5a19cc34685c107ca3ca234bc6970dbd0cd603f84231d7a1f043f4880900fe17a42d141cf866a073a3b1c68f0676140c365c1990d9e3bac3b1433599b233fc0cd807f1d12346c18283290c1e0cd41338980866b3d4467f819b00fe34147448d1b0d1e106c0208069013a026429385e918223034760814113a632ac660853f0fd6212442387a5066a0cbc11a836b135e1e8c15a82b70f5620d436586cf0b021c8a19ac41b00d23b0443e89c506660cd476c89991c7214dc70285b10bb23c641274e3993a20fec4e64e37810e384670886169b3708041ac8d9a9baf019c0a08dd6862b3a2468d41cf8336112c0cd8e891e51061e18a81cf030d379e1008ee08fab21043ea4dcb87b23d6a6c4c4eb1c99323603f86170b8e3afa3d0c1f904611d1e0fc85eb1e21144e0fc8f3f05723b0a240cf3f1d951106093808086a301cc10083591c71066e6468de703361104240807f09e2144c682835119e23d7c217860f1826303c3a3808501063b3c092812b005a39f477e8cd9198202ac0e68e3700e2392c4c3886d07be00ac345811d0306056c1638d688e8f01fc2f5842f0e921eac3a3435180fe10bc1008d891df60cbc1a88ce30f561d243b18e86890332346f3819b09e2144c682807f0c1e09a42408ce30a3201fc68e85e70a26341403b842f0f421eac3a48e9501091e8603f874790161862240c07f085e014c3a380851d9e120466c474780fe10bc3a487ab1016168c2cc861a8b47186403f4351906a202c03f832f06a234742f38dd8888332346f3819b09e2144c682807f085e183c6088cff04de110467185191a3a1d1c79c8cf100aa3b5c04387890f56168a3a3c07f09e2144c6828cff0882338c28c8d1d085e304419781a70b461eac3a480850e4f04940f945a38bce1c9c3ee880b106a14c42998ddd0aba168a220c4f10a26341403f842f00a6110467881f90bd63b5c7588ec50462345c3bf8efd1d59110627885131a0a01fc21782011b120cbc2208cd90e8e12040424747865e01fc278842f18221d243a387ab0fd21f7440588350f4214c42998ddd0aba168c36d8d1c8883014c76784411e15144e03f842f07b217a402b8ed4863707340bf419b80fe32346f3842f0a2639e47718f5f0336338c77d8cf10bd63acc3c4877f0f5620e4405873f1d9e33640ac86170b8e346c18d8dca9df708047ae419b9ebe01fc2178efb19e217ac75987890efe1eac41c880b03353ace03f85eb1ec23acc20c4efb840236241a88d1d09fa263a771c51300fe183c6b682689d9f00c40414e798a2601fc6468de7085e33fc73c8ecf19c601d47b2807500fe363c68e85e71b1639a46784ecf9d9e35b46784ecf80a601fc21785eb1d623b1468b81311df632aa73cc07f1bce3234289842f19b239e403a8f6500ea00c403f80830e921eac4058ddd1b6a346273ccc8d19b200c403f860f1bce09bc289842f19c6014c4c7808309fa1d1c68e87e90c0e1e1c7b084188a2701fc6468de70a4e183c68284551dc6144c134807f085e261a289c05700fe17a42178e7919b200c404185130e923af43d58d1d10163b3a73cc07f085e39e46718073069e37127adc4fb080d3b8e646807f1bce149c3078455085e09bc4c34ebf8dc2346a6f3cd130e0a379a759c60b0c0633c468c8e9783f23a5a6f3cebf1a26379c67f8eb30a7214242858d1d19c60cec4c18e8f1e693ace75f8d13191a3d8c66c843319fe3b8c7598075082d3b8e303860b1a3a33c402a8ee31eb53ace67f807f19c63acc20b860b19e23ad47ad4f639d7e344c2198f629ecb01546c58cf09ec7139c02583f50b6210427b0c07f00ee01c46788f5719813ace03f80771d6633c475a8d1a9ebf01547af820119e13d7e02a805319e2338c7aec34f1b113d5e2f585f29d7f344c6468d051d7e01fc21380311ce6171c7ad4ebf9a2632346828f5719c6015c03f842719b2139c75f8cab1cfa04c404087490f56202c7a08f5b8dee346a7acc13101013d5e02b807f084e) (ReplayFast.packedGroup 6 0x1d6c00a4cff8852107468444178c16105a424c6971a2121062fe84169077158c6f546978c021a5a41cc0611cf520c602d8e64905f17ac734482380aa398240fc4271ce520662f58822866b17ac19a480d8bd638da289c5ef0a251ffe02a8f488ffb01b46d947fb80da3582240c07309011fe62118f408fe301447ab47ef80aa17ca3f4c0631e0d1f9e1ec8e768fcb018c79e47e383ee376a3dbc70d1bdd03ce25180f2838f06dc0e341db8372076a105c1f7041508260fb8208841f07dc10741c9836e07220e5c1b7039507160db81c483b306e40ec423383f208ca115c1f90455101e1ec8406845f07e4117422d83f208b2390c70f0e411c7e387871e8e371c3438d440387b2100a204c3d908111c76386871c8e471c3c39147738f6e1dca3b5c7b70ed51d5e3db87568f2f1fc43cb47ab8fe21fba139c7ab04e51cd63d587348e931eac3a4472f8fd21cba399c7e90e651f063f487c08c77207c31d478b90821e2a1bec84106f91f1e42087c68f4f21243d347e1903220c222dc82f08b51f3e41787ce85cf20ec173474b90761d2a392c8390e4918ee406863a8b5f1ffc2d747df8ffa16ba3e9c7fb0b5d1f463fc85ae8a8b1f9c2a247c58fc615123d3c7df0a891e5e3f285448f171f842a244c38fa6130a397c7d10985116e3e2845a86fb1e9c1be42e78f2e0b9a139c78b04e5005639780148e5b1cb400a47258e4a0052399c73300291cd639a801499e317dc0318ce3891a101266cc6030821330602e8f3e9957019c78b4c8d80c63b42609c4251ddd30460ff8e50981f080470d4c0d8e2638d2106c5cd041920d60318e249053161c6f8443980ea10e2405c0751b51058e0df81628d3f1c4c34f427f840609fa125c20104950926100824883ab06ec0ea422583fe0892111c1ff044508860ff8220848f080412346458e2a191217ac20505e907a60de81e88fbb0eb46b147db80e6366a3dcc6071ea91e7e0398dde8f2701dc6c042a580ba018c65d41cf88f60fca0cdc38d07120d7203fc07f1a0a073c02e8cc10336050403f8d05039e066c15280670f2601746608ed3012d1e4e03f8d05039e018c678805d1982066c15280670f261e7c04a8d610f4b069c11a811e8f3f066c03f8d05039e01746068cc08f27066c03f8d05039e01746608dd7054910062f483d91d3a100218ac1411b5d01fe3cf819b054a019c20984150a2214542d8860303361e7c03f860f181e304c020852307e615bc2ad84730d150a960cd831500d2338c15280611a0a182c20a819b19c60a9403084371a090a963d2819b062a01a40e787930c163d1a14fc29f07060a923d2cce30f4a0c540cd806900c2341430587888f4b0c540cd8257039e10dc3dc4789886e105218acce319e2017c0e7819b086e066c02f81cf00d60c5419f8d1d0c0e105218ac05f039e0c5468987a5033601ac03f85eb1cd61e243d5880b106a105403f86071a3a1b3c2ce86128f73073c0cd806b1e550c560cd807f00be073c2848d1d0bd60cfc73587890f56202c18a861300fd1e963dc819a8f271e4c6898ce3039e066c03f8cff0f4a33c40fc85eb066e397c3c487ab0fba202c30b85c3086e148c26885310f7313c427e83631a391e960e7860b033601ac20a81cf0f3f10dc0cd47938336073c03f83150a1234742f3879f1a321e4c4118cf08f3f10fc035879b8c0610523c9c43f00d63672284c43f0a120d8a3bfc1d703e51d8e02080968e53176477f468d879635aa126c25700d2080470d8605057a0b0c126448182b212022dac1dd02310c560cd807f0b8e0c52127c06904ae379a118c7ab0f11073e2da807f1a0a093c68984230bd20f6411881cf19c613ec20387c10fd21e1c03f8e810f49073e118807f1a0a093c68984230336073c01e85e907b2019c0ac8e99080e1ee441c87d70a621344236818506ea0dc43948096846316d403f8d05049e344c21185e907b233fc1188ce309f63c943a3423199fe34141278d1300fe108c2da8ef31a3a066c0e785e900ce0564118883910023d0475f423183f20f643bf87b904623b7420345b5833633c4034807f1a0a093c68984230bd216d412b8de71a3a3af43e087e91012184403f85c70d191ca60f58d968b6b34141278d13039e33fc2da8ce300fe17a41ec842309f6101c3e087e91012394c7808c8d1a3916d66898d0502b216d43e087e9101201fc21185e91ca63d047508ddd0b86346c68b8d1909da18f46e686b11c3d16d60cd806900fe108c2f483d9080e3af42788d1d09030d640d8424f839e3414127870519fd093e03f85e90902106c2738de903363a2468d8e050b6a16c42ec824f19e21ca4671803d066e1d1c3bf88390f360dac17b81850dd605443b18d1c8e5300f403387290131093e68b879f033600f403f8069013204943098801100a20e441788290f261ca467187db054e093c1978e851ea11f6e0cd8ec705bd1ca60ac846d005603742b9850d88be1212126c24d06920e5a240c72919e214342408cfe8a1b1e7c0cd807f0bd2185c40088390efe1d1c671806702b21432394c70519fe1ca4671879f00fe17a41ec8617100220e43dc8f528e53066c034879f00fe17a439486168f3f1f6c0cd472980fe05640cd803d0bd20f644008807107220643dc879f080e13c472381b1065e0dac17b8e55030a07ac29d8f3a866b07e46ee82b31c25))) (q (q (ReplayFast.packedGroup 6 0x24ec0a386f1051a280243dc4b10c2a119473c428d8a0613ec6f8828d0de633ea146ccdb03260a32378cd0919de32a42f580a50de11376670848d1cd10d8e4fe823380fe13741198cbb00d2105c7968e248467040c26e8cb9046601fc1b1870709ba01fc119810319720d8c7268745196e3a246658cbf197a0ca41828e3886c7389466283630bd63a246668ccb067e171c73f8e6a89bb08cc38084dd00d2105c119810300fe329c0208e8900b2026404e8257028e32b4052853d1a06339426884e71a260ca40a98035060a05bc43f887b1a091cb6396810499ff11943bfc0410ba60fca26ec4dd0e0208ca26ece4f00fe33fc26e809f024a340403f82331d1233940818ca700b2051c65680a505621bc4117848d024234244008de689bb393c03f8cff1a0208cc7448ce50206329c02c812f056208bc090880109ba02247608cad014a346c37844dd80b20ac4680822f024220040978e8919ca1dfc26e8d1b891a379c6844d018bd617dc6844cff99de107c67a4ce59a4e107c6874cad995e107c65446f18562346a119c07f0de208cc7098cc31c9a107465f46f1808201a420b809d04b633fa119c07f0082040c6808e4f19fe33941318059013e04940a38cad014a1bc4119841d091a33cc69185f70562140c0828f21081108ce37880591a0e33bc1588d811a22186c19f82330f0a396c3f08f0b19ae394475b8d0e9b0317d43788d109a0301fc0818d8119ca340402c812f1cf6051c65680a51cfa10742468cf305623cdc3f24e7d814a04bc02c8cff19de0cdc158822b0f061d4c082867f1cb939ee0978ce51a0239f420e8e7b19e539f66778e7b866e0ac44718f1d11bd3606020806b1082360404e492b99fa33846778337025e0ac44958f1d123d37be02e8def19bd39e62e183f29cef17a473ac4051ce73a6c2cc4e6999be016c6f78ce09ccb0bac0b14e6384b601a404d4e61860a343a72fc2ef02c51cb63a9872c8c3713ec27e8d108b33186c2cc86189cbb12442468d0c9ca313b43da4e4f80d6104a726c06b108132b6654841d1959340667e841d1a013396672841d19c133b622f80b2998f301c605855a994f339c20f8ce09063396c00a47518e02330a377c7bd0f9e12c2081c04102050a3602e8cf10f7a1d4c15881088207019c03f810308260a3404e806704b6098c6768cbd19fa04bc2fb805b05621234653428d80ce02740338413020601fc3a88099028e0a3412b8cbd19fa138e24689fc851b04940c484e3051a123468e8c9f0cf6331c14f86ee851b342465f8cef195217ac247805b056238d40528f150f0620c41de8e1703b20b7c6ac828d0f5a0f5a725c0ad08ea37923a8c0670826040c03f8cff1c4a02640928d0304ae3b043a8848d1a1233bc71a85eb02421bfc4008d0f1bcf171c3094ca7845e1e0c3a98105014a02640a38ca689c7138c7258de71989392e1528def1bce33d2722c46509611d4671284e3083e0a9467a8751195d38de2f484049c6b016c7ab4e338bd608ba681cd03083e33f2712ccc5083e32fa709ccc30852331226ec05b056208bc7318108820701fc26e87010205336e41a8ea51919040e03f84dd00ce104c04c809d024a051c12d810319b627f433f8d1c99b7104c65f84e30df7124468686798cf21bea081c07f0ba60fcc1fa8103083a0a946618cad19e62d362468751856202942fb8d1a820701fc0c48cbf19de32a402d82b1014a138c248848f1a1a1d440ac8e470362075c19781031cc608aa3a8cca9181230142328cd70ea23444371856f09de155433c84848ea300d405282b100b6021c19c85f50f021e144188f150e96370c1de81d907aa031c1b5876f05070a0c17d837c89c732fc65480a519de0ac402d8751020a05643a981b10f060cbc11544dd80ce0274033841306ce336c712809904ce080471981591c8e120473a81b1037a07ac1aa8235047a14f472a84e909ba138c17b8325070a0ebc2ad802b08c219dc7098d1d169a2c5416a8aea9c67389437580670826336c7128e3313fa12346628cb7199a17a430c88031c623a2466585c7060a1a3c35684d10a7938ce66b86eb1d12343c1828e129c4b336c033841306ce0264092814704ce27f47128e47090207ac2368dd11ca938961b382671c4a123468e8cc3198a17a430c8a01100a13e470b8ccd1c9e0d444ed82a70d2e0b8419483691391389665f84911a1a386e33d86fb8df632a266dc0670826386c66d84a71c4a107c2468cc49c4b33fc1b38cd71d120ca4687830513a5386e67f8e1589ce14f266dc36700ce104c67f8e1b083e336c74483291c2a349a70dc067082633fc1b38cd71d120ca46878e15860a2732709cd091a1e171c68885e70d1e14f430984d11b3537c61528cc319e637be2fb82b11bd7346441a4de78bd2186440088051bfe1f3c20284b100ba119464f84691bb6331a6efc46508d2342c6edc5d907e536ce2f48619100237fc2028e0100ba330c27c8ccc8df70a7c68586ef851e267a317c62f0dde1bec34f85c09b530f2c1ae4751997e33bc66b8ca903f20ac402d8035014a04143a887530f0608ac117832f0b4a06c40a8872a9b3738cc3564d8184ce105c67f4d6b819600aa6b1ccf10bee35861588d189a3b12342458cc89a370414731822e99ff33fc683841f1a3d34663e18231045d345e302824a9a27336c20f8cd69a0b) (ReplayFast.packedGroup 6 0x226e05a8253113530162ff85d5112f3b9c12582230d1a0882271c897025233ac6a384371a7e14842714bbd8bc2088a44bc129112d226e695829f0512237244bcd47112e33ac72784e31a7d225e290806b107d21fe1c482a090f70104223809a9093178411048319b8e1efa3bdc83f0e8e019c67547638f36352a3adc429083a352469f806b1b551d5601f80968ea71d6c3bd472580aa3b3a34bc1210c3632340128eda831f17dc03181f907b204846ff861b191a101c051818f0e4919e62fb80630566122c6f5461b8bee018c308c1210a673bc411744dd8cbe1a2a247c5e9083e10143de8dff0f9e200443d4417858a100e3028d9885870b1468b42a5879a0d7a0c3c6df099e1a740b140eb854a01a40c380eb1b1632fa15ac2f70305040e6728e0081d70ad40928187054a01a403f80eb012e00ec09a8c9e81d70ad40928187054a01a4081841b00fe096c12b8093198a17a409a8599193e20044038dff1b46105c66181d1197203ac68e8db306b20d440d781b103be0094167868b04ea3a8a0e8c0611b9503ae6618135193e049420d80eb199a36cc27c853281d732f45df8bbd09020d641a88cb703621a5c16182bd004a057c6658329072e135c18281d101d6273a15ac18709ba32fc15a8cb9082e330c27d81030806263a20bc44b0205100e65c809509c619e215ac187054a0ad43ed8ccd09ba32fc081844b198613e44c742b5830e1374152810304ae025433c8cbf0806105c15a8ccc882f32f42408359196e1a5c7988cca880701fc68e88ea830f061c226810286ef04140068198830f040c2258186851b16443c587ec830f01fc097818700ba01fc24682a500d2040c20d828d1a3e0ddc04a8147195e02941ea8d250c0a092c77382a7020a1d4c3de84031d7a13ec694835919cd0f5602e8cc1056e3c8a1bbc18700fe1234475428d851a061a15ac4f911dd0a3603f848d0206106c146424d8c12092a0c3c103030e149c67d4187854a01a4081841b00fe0ad412b824f1e2e0f5404884dd180e302c6848d071a2232a42f380a506ee32b4302824d1dce0cbc1a78ce100b2186c20b8cd7030e13b468785c70d1e184436787e1100d105e01a81531e16225c44d883086ef0a9412b80691e2e32a4052824f1a22179c03f812f0206106c2478d0d056e105c258846508d2342c2ec83f709a226e43aa837705ee1adc68785c70d1e366c308475586960b3c13e82750cc5123e1278d110bce095c0348605181e3b9c153832f069e338402c861b020a1d543a787e1100237621eac2a5056a095c0348762856b0a940348103083601fc66f8491091e21fc6568605083234240978599100a201c70b8dc3056a02540a3824b19520a9c16f828f0cf6342a15ac0690c0a1064097804119fa080415a8f33121e33241258ee719ae19cc670832f0c360dac7458e60856b01a43028419025e0ad4153823505c20f5467e88ef11c60da447a88e10d8e212419442b58c0a10640978cfd1b320cbc15a83d59d4e32a433d8d0b053e0a3c46e42b59812301466b88df06da0dac15582b507aa0bec1be884b0e4623d266fc10319be02544c54cdf80fe04bc475410984fa1702083c109000e041a656cd8b1cb91bbe37784049957205c652c2b70cd9186627683f689bb0a940348d8a882f17943e687cf10262014336859b0c210d8e27d898e854b0d8c081867906c632ec03f8103086e32fc1528417089a331220bc41b09ba34742fb8619100217dc0908dff0f4208bc75e832f054e105a26ece7310690d8e0818cef06c6112c67943638206137403f848d19de0d8c6528cad19bd329620d8cab194a02942268cf5025e017424685e9080a1ef46ff87531002041475082b719ee33e633d8cf899df040c20d84dd0df601fa26ec10309ba10dc67744dd820610dc226841b09b933fe0eb81f089bb1374684487f9a0e01ac43f4cfb889610dc6834533895214ca672cda30f7d33260338096995b13ec50b492b80be1d1a43fc4910832180c69047838a52263a1b1c1030c6a040c20d807f06c6331467a86fb086e342237dc05b1ac5138e27d88ee86c7040c03f841b086e0d8c65d8cbf0bd60a942cc8335100204846ff8c8d045e0a9c27186798896330a271c32f19923af420bce9f19990d8e26e8cef091a0a3602e8e7684670cec27e89e28207040c119828d06c632e44c38069082e32fc030825b198a17a42cc88011bfe1f9c2038ccd09f61bac6614363851a01a420b823300fe138c12d809d00760d8c24686fa89c70a340348f2b04660a34034841700fe138c33c475182ea058a33ccd09025e19e472e88e7028e386a33cc12f1276023c0a38ca91bbe12c43e788050b310a361198103051a19e44c38e4d197e32ec2fb8cb900be098c65e87e50f0e1f0420384fb0ea119e6119807f09c601fc0818233051a1e0c04f8e4d0cf20a347268cef0562040c670805900fe08cc3c1809f024a051c65480a519fe04143a787cd09611e0e3c1848d1bde280427d87011be11e0e1318e4d19c233bc495812f05621e0c33cce5d028e19e23c1c05904c633f419b822b0f061d4c08280a5028e32a2146c233130e0a341338103197208cc727887f197d329e3d08ea5080d21fe50084fb0e0a330a378c4e707e90a3611989871c9e08cc081807f051a12346848cef09bb17ac7338e34851b04bc26e805904ce)) (q (ReplayFast.packedGroup 6 0x36ac03b807d1a5e1cfc2f88ce782421fba672c5cf041d33860908dff045e07441538daf19d5337e2458e2a998711743224c9f85d20d7a5a6cdc906d5210621d8d3e8ef701b430d47538ea605ba0cac047032916d603685b48c23063c64e841b084210ac69f8d47008e174c1fa80770a6e2102229c0811c3a08ba131c43507e5096e305824a826717bc02b802f091604cc7064195831e327420d8421193d063e0ca818f04b634fc035843f1d81096e0c7803b032a096c69a86110bd217dc6a48d2f08a6098c65f4611831e065412d8d350c2235240a38e588c23063c01d819504b634d43bd8611003e01a40328d2f19aa38d43c081211b62200466c8d4508a2052404f825d1a5611ec1f880ed09ce0a0466e80390fc518460c7803b04b634d4661809d0132095c0a4813b1a5e351466a841f0df5063e12d8d35032a32d43088ceb169a097413182571a5635246978289006e17ac02f87e30eea04842f98cd500ca337c20d843f012a063c69f4cdf969a096c69a82571a5e1844675805f04c635242f5825d1a5632d401b82890fc61dd409085f319aa019411782b31a960a9c6d888030ef61e6c69f8cd91a8a050c423809899b3107c30a4b4d832a2d346a2845119af053404f4b4d996a06545a68041089602725a6c135009e01ac03480651a7e34bc5a68cd4999b050404f4611996a06543d1825b1a6a065412e826304ae34ac6a48d2f0b920a242f584e30eea1de46d881211c2e200c71a8cd50c22351409a861505be106c20f82b31a7e352c2858cd88c23065422881430c2210e469f4ccb866e260a662ce9d080932a6032876382760262271c037051237ea12dc25b09c63522308c06300ce026400c802d007e00ec6958cb5051237ec30887748e03017c19b87a084b7096c69781950bd61c0469f806b087e1dec309880102421d8c02f8ceb10f7142c727477b832a171c43d47638bd608bc15987628e03096c69785eb032a018c744844b1a9a171c380841f1a8a053473f877a8e0306547448d4d0b8e112c12d8d2f00c617ac30b8801024232a43bd425b832a112c38082531a56096c0ca830310f73a246a6425b89c6352438082531a561724034887b04b6337243dc70104a634ac2718d490b9201a46fa8db11006331430985e910f533162f186128e0301a479544e38e02065212dc25b1b3a34fa12dc0691a56331412d8d4919863cec665841f09c5332e2f48e53100620046d88dff041e000401b8405196a04ec0a48cd5091a3512662cf051987112c0ca489b85d20f2c1af4195913610dc0ca4cbd85be38642cc475b8a8e147a0cac89b00d606543ad8d2b197300fc04e4cad875e35da0cac75b1a5606546a382611a9232b421484e2995b06543ad8d2b04c235241298d2f0b3220040908ca99c6a32a244dc75b1a5606546a38d3f197235242118cad1136094c6978ca90df6138a656c1470329226e656875b1a5600fc65e8223075e226a65ec75b0bc234aa44dccad1aee351c69f8cb91a92108c44d875b1a5600fc0ca8cbf1a5e32f46544cbf80d2027265ec2b1150d32e644d8d3f0eb634ac0ca8d47197210746a284b71b6d32e60ca8ca9032a138c3ad8d2b04c200fc2ea8223195a226c69f81ff032a04940a3848d075e32d415080a5071a09e41ea8d4b0bf20fd42e08cb78d6e3032656c89b1a7e1d6c695803f032a04946a38141029a33546a2805d083a12346568d4904c232be2ea8220995b17a420287bd0f9e39146db489b913634fa654c14119a9226e20d844d088e35246a285e91136335402e848d1ce9301e4048598913705040ca475b832a138c10381951a8e127c0a38cb5053e0a243ad809512f91d6e65a8289040e0a7c6a2875b133d138e0a68d44832b01046a3819509c634fc44d8c071a92019c2268098980f34ac033860f0bd2108c2e48041180e34d4664861704ce200c40082011b6237fc6fa8cdd02b20264223802b1a8a32a417b8303030a13b46a64ca98416083c1448001196a1014055848d19a9301e2e484230bd2019c664809904ae34bc03184471a8a1bec60386149137138c69f81951a8e226c6a4803f199232a41298d2e995300fc21180670132018c2f48067088e351437d8599180f33544008dff0d2e13c4203489b807e06541308cc889c701040ca84371bf106560ca8d3f00d6138c65a803b086e02623a3c4a311d514ce23d8d44832b33ac0ca8cd500b2138c65a803b1a8e0fe427d85210a661d1c69780691cc6026c6a482530bd2108c69584070b92226a3a3c4fb00b200ec15885f7180e35246b08747193f35142e981ce980f17dc2118d19080d14ce6038ceb09f63354246812f127d06562718cb50076019404b84e3196a33ac6a381951a56327c20d85331a5e096c6a485c9086e34fc03084fb0bd2101c44dce9b1ca514ce20d889b00be02ac03284fb0bee101c3e182310a65327e2718cb500ca243e01d809890f7105469f474789f6107420341958156019412e825304c234d46978d4900be1d1c19b87851cb637040a88f090329138e2718cd510f620fe032883e90f721ec44dc4371a7d21ee6a38ceb09c63354032889b10f60fe427d8521121d21ee09a887b1a89226e44d8135180f111c6a2489b883633ac44d8d2f180e34d412e82631a563524607c037051217242f587e3181336c44018614980f0d9c19b836111c5) (q (ReplayFast.packedGroup 6 0x962287c7431a5e063c64e803119aa0144095850f1c69204e3408d44901719fc00643639a8e34fc290836319d51e7e34c82f48f2b063c64e8051083610d46718d3e8f1b01cc1a78ee688830034302818f088232723b8c0490bbe0c841114753808e0fc2378c4330de11d0e0c78c9d19aa04ac30887531a7e109c3a14753801a181403b8f470e8711dc37ec18f010a3272377c02f08f919c62e484e28cdf178402683f6815b02b46f24611801a141e33f8d488a0b11dc042447d810211de7378c0688e317a421380330b92065a220c41b084e378c69f43d38b92179460484e282a300bc028844082370154074400d823639bc40481511a9600346ee8d488237054408d8cb5031e327415cc1310109096602683f4832f1d840404151801a35241e98ceb02a234ac2e482b882a3063c64e83d319d6014c08d8cb5083600346a4842d1a8a109c69f842f1a8e05440178c7918ea36dc2378477032e01f4209873f024209621e9c00d1a92063c64e842d1a8a109c69f842f0872351a15cc11b196a106c0068d49031e32742168d45084e34fc2178d4702a200bc029807d031e32740068d49085e351c2138d3f085a351420d811b196a00bc63c8c750e821cfc6d88121041e096415c83d3032e11bc20a85b10b6e0fcc00c846287a711dc27083ef1bd2177466e83071a9909660068d491a9601dc03882588573063c64e800d1a92109c69f841b0825096669782b919a9065e28385050ab505460c78c9d18f231d4092812719aa01c42098dbd0976141c282846f0ab5046e0068d49031e327408d841b085a109c2178d451a7e351c023847b09d236dc1f885c30b62177469584d109ce202c6a6803319ba33ac18381530ea6083a08dcd4b001a35242f2818f193a046c69585c902a2013c029805119d633540558615101239bc042813707a635120a8c00d1a92046c69585c90c22352c2f2818f0f2a327208dc611031e32740a88cd500a2020c0a88cd5023634fc6a5800d1a92179439f8e6f1026202430a859b0b86329427484911a89054602281ff0c22046c69f800d1a92063c64e80ab00e200ac0a8813d1c5e075c23880830e7e04843ae825909e2067c0cb8cea88e3063c64e805300aa33ac697819f1b150966038811d08320a9c305825883cb01140ff8071015600ac0ae8c7918ea04942d08d451c5e02ac78681e508fa11c215cc2b91c65184608d8d3f001a063c64e80331a561784274868a8b43063c09b8c9c89d310c40e74195901239bc042411b9a9600346a485e5031e32741fc8057023604942d084051c561ef43e0802d006600c43e788091a5633740ca85e11a8a041c258848f0b8e119422a8d4d09d20fda2d0c4950916335409f8d448237011c08d42599c6634ba08dc18f193a015c6a5811b19aa33043e187c10e922024041800d0d1606560068d49031e327401980311a5633742f0847b039e0fdc22184ed1a8e1fe46a6411b8156063c64e80571a9600346a485e5023600c466e8f0d08ca11ec6a2848b026e1bba08dc0ab031e327402b8d4b001a35242f282591a8a11ec0ca8f0d1a8e3374767873f1bfe33840e88d2f19d601bc08d4259831e327402b8d4b001a35242f2848b1d5e10120cac44308f612ea083c5e509163312006c18f193a003409b81311a8a32d4082c5d3088a073a006c00d1a96063c64e8c7918ea041c69f805704b206542128cb51a8e00bc3a28cdd0b421d0439f8db1024203a4697806f020a34ac14484e30412173c1808d4d0dfa34d22d0c18f193a32d4017807c84b3352c0838d3f0bde063c64e80570ba6096469782b30cf208bc6a28787088a39bc0e78081005e32d212ccd4b020e34fc2f7818f193a015c0068c7918ea01bc0828d2b04b200cc66f8d44820b013408242598ba611140e78cb5031e3274695803301021d046d8829f0512138c1048a790b9e09646a68d350602337421dc04b1ca1073e02381ce87a7051408d434b8b9e138a149c18f193a10ac3a28d46820f00340388dba820b095460240e98be23a5a006cd4b031e327466a8051056e04ac0068d3507a610ec0908dff0e9e041c69785ff04b2168408280a3014a32d41498d3f00ee3ce4125834b059e09d433781cd008603c4074846502963514308808109621f3c3a1466f99aa003469a818f193a352c21d8121020e34bc12c8dff0e9e014409582b70b4204140528cb5052634fc79c832f0bfe01dc3cf8ceb0eba33740a9819909e210622d0c491092a351469f80771b5910ee0068d3507a6063c64e812b00a21cfc03e43d3831e32740168033006234ac66e82f984be1754170c317044500360c78c9d0256352c4208cb5001a00b401980311a5633742ea87451a8e0b8439f8085083610ac0e78d4485c3063c64e81211bfe041c1498d2f1a7e01dc6dd400d908232d40c78c9d0256352c0288cf30e7e37fc149800d1a7d0a4e0ca8cc0820f17c43f7400f86063392006cd4b18ee31cc15b818f193a04ac420805119e61d0439f88130e86385c21d874f020e0414007800d014e36c416f82e10b420e741e985890e42212c428878d06fa1dc414982f903b2083c198859d05cd168633785a10ce110ee6a5849119de10ec6a24841831e32740958d4b056e014401780a519e61cfc3a781050922125467788411a8933ce0c7807d193933be0c78c9d025601446a584951a7e) (ReplayFast.packedGroup 6 0x109c02b80c5196a00cc09887770ce103160c78c9d014634fc02b82071a92000c028800d015609a4162811d024a11c2051c20700060144006818f00e2028c65a80ab04d20b140f340a39a920034301805100e23d1c0c78c9d0066081c00181310ce209bc134877d082e39bc1a7808100a633aa001c0a3031e32740068051020a34bc02a80031a5600cc09180810e8236c406280af025a32d43388126825b04b402880c500e202ac0f3c13d023906ae2e48614825b028c0c78c9d001a01440828d2f00aa000c69580330246020439f8121018a02bc1538e33024f10d46a44123801a014406280af0b4210c46a240c5825a048c69f80c5001a01440828d2f0bee06ac6a2844f024e35220d5c18f193a04dc096c1231a7e03140068051020a34bc0c78c9d000634ac02a847108923522091cd3f0246003402881051a5e17dc051818f193a000c695803300aa04b409280811cde202430b8506825b351c69f800d00a2028c0c78c9d000634ac01981051a5e0154755800d00a2041469785f70146063c64e805519c1048e0018d2b0b921842062c00d0a0e003402881051a5e17dc0018d2b0b92048c6a280c5024f000c69585c90146063c64e8033001a01440828d2f00aa185440188011b6204846fd82d71c65048e02880031a5600340828d2f031e327402a813708e10316051818f193a000c6958033001a01440828d2f00aa242c040813f0e8232d46d884e281470144006818f193a106c0578d3f084e028c6a440af80e21e6a051c00d031e32742108812800700340c78c9d0006028c20d879b1a7e109c21080c48147000c00680a31a7e1e6c21980af19ba1dc400680a31a7e000c3cd84350092178411183170e1102be00180a31a7e0034028879b031e32740828d2f00aa10d46a484771d9d028e001805118f231d40578d490baa04b409180a319d6049c1848313009a0884716839703ce0d340d54127815e35242ea81268147048c0c78c9d05f23374018800d00a2041469783d9000601540fc815301061d0439580a31b81048e096818f193a0be466e8031015e35242ea800d0bf201440828d2f0bee000c0ff805518f231d400d822306120c64189812319d6058c26480830e7e37fc0e88ecd1a8d048e01281610d3e17043218397058e079c091412d831e327417c8cdd0062003402881051a5e17dc001812d10460a9c26f80250585137e0068051020a34bc2fb818f193a015417c8cdd0062020c39f8dff080e13c40908c8d065e04b4001846f83ba06d217cc0af1a9200340018051020a34bc02482f9025a05642fb818f193a015402881dd1dda365c278832f194d02be057846f19ba012418b8bbc88df02bc0068051020a34bc2fb818f193a015401880831cde2024187831906c7168c6a6430f8bc2049e0268222815f003402881051a5e17dc001818f193a015463c8c75025a049c66e80310106208c39f8e6f054e04846ff88090bc23234203832f09e2168c6a6830f004a02bc0f381b4861f0144161c1dd024502be00c80af061e088a093c00300a2063c64e877102b235342e3881f005e32d40558dc08007014403680711a7e049c6a4812d001a041469780031a8a0b0c00b8bbc8587063c64e84270bee015418b831919ba353401885c7010639bc4048cd88007063c64e805100e234fc0938d49084e00340828d2f0bee01b46758055056a1e1c6468003010a1cfc6ff81d1080e351c0c984431216043c52c4003801a01440828d2f00e234fc2fb818f193a01540368ceb024e352421382b50f0e08bc1538125023e075c161846f000620e427d836288df063c64e84270bee0154041873f1bfe07441b1c4431a8d0b0e02880711a7e063c64e81271a92109c4c342b5831e327473787c1010607440178d47196a0a4e2f08443039d04b60068051020a34bc6758d3506c2332a093c00d00a2041469780711a7e01b467580170baa088c17b81271a6a1f9419b8df2824f014403680710e0e0d8a082c06f058503166a286811a91014628787431a5e063c64e8cd500a2031465a81051a8e1d142738d49024e34ac019812d0526020420d842d0a6637a2149c18f02563272096c73f02421fc2093c7431a5e143c02581051a8e139c0628cb519aa178433786f107ea11ec69f841b0df63512082c0c5196a143c66a818f193a0ad46a481051a8a04b41498126856b063c64e8cd5085e04ac093c1270df9098e6a6832109da08941fb815181ce060a093c7431a5e063c64e8cd50e7e048440587f11a910316287804b0e8634bc66a818f193a098c6a485eb08de39446a685c7018a351c217876102a103161318d490a1e012c2378e511a9a171c3a18d2f0bd6063c64e8cd5024e029427383f507e217842328d2b018a1e043f740c5831e3274017874b1b62031410781c3056911be20d87431a5e063c64e8cd504c635242f5815119ce1cfa131ccd5031e3274093802f0a1e1d0c69780510e8a351c1318d3f0bee109423784451a8a382c3ca446f8a1e174c00680b500960fd41f984eb180a174c287804b07e61d146a3818f193a098c69f842519aa049c01787431a5e01442378d451c1633c2131c5d30a1e1d1400685f9009610d41fa84df04c615446d5841100ea147a131c50f0ba6012c21a83f509d6098c00680b5180b1a042424841808a0882287ccdd1016143c6a442598bc2))))) (q (q (q (ReplayFast.packedGroup 6 0x90c1ae4def843217026f5c38d0545379e36a86d90b81110622083871b5d0a9617482a49bcb08441374de3875e08746f0c2750539377e33986750b8120ae387882a9b8f17ac7504c75874231d26d9c4251e0534262128d08820f107c0834cd98bd23362685c6b71a1520de2ee88369a9715c46d9472f8b8e352a029c03100a50c262c4830888830ebc2204725885e1c922f9c05b0be51c461ee872e89870f74261463b8e2218ea173c1fd05cd09ce0fd827288b70f6c22d4c79875231e26cec5891b8d098e1e182629b170eb46ce402d80c600b2340c5650d011bc602586f08fcf01843f34d618bb6362a188c3111ac118662ee861890930134424477f889a1dfa608c04d182131e62b58c789bb305e40ea4d0b85d205ec6854dcb8b1220f46ac8d5503b6372615b87949b8f0f243904417875a15b43b38d5d038e105c3ee4581846a3922131c58104c5371636a86d918ed20de1f78573106d36f62c48d591aaa076419d87209b1b15ac6c64dbb8afa16426d9c17b0d6e13ba6d7cdaf0b821c4c1768d689b5f08e433a8d7e8d1b0ebc0dd80db0d1a15340ea4dad8af2158c2c84bab975a2eac2ad416f814a00d40b74da58b22367e6f0872082a30f2c0a842b5875e0dd410882b5088136762b681c89b370e241bf865f0541363605e81c89b17011414c82249b0311cc23f855a9ac704f47414d6182b61e7a6adc0551c65186602586189a9b019c6e24d4b8bce185a6a4ce11045d06d603681b49a8f02244c3451380c6144a2f7c48b0bdd35160ff8045005534fe09b84709a6b10c46954d2f9b1a1c72695c4791b6d34a602285db053208823bbc7771bf5349e29d84549a4b16240ed4d238ada0eb438e4d219ab60f5a12dc07704b5347e2b6871c99c719c467182de9a3b0ac45384133884204ca68dc2b31e8a03a2682c33f160105be682816e9a3336dc48fc479054123f647e891e9a27147c7274ceb8bb201042238cea9a230a2403f4d0f886e02ba3a5c74b018d343624584b08bdf17bc7154d0b86e20c9a684c0571c16304a683cdb11a07200c3094d01815e053a67ec5bd0cc511c602b84709033018c40c43d5814a04a424a83d499f7012c72a4cf788ee0ae267ac057080d33ce31e8e1e99e3053404c4cef8bb2110c675c47907e5339e2db866280fb0ce4547405380a601f2672c0a50252031a0cbc0570b8a109c2f4819699c736c43c84ce18afe204a66fc1bb037a07c266ec2b702520b7a0e0c1bf0382370266ac5ff0495332e15985f100aa0b7c707822e998b345415c4cb585662f3a653c3bd07ad10d620a8437086a09a2418c4f910623af264ec2370472106263cc0c3039131de32a865b0b8131d62b08d750e3931ce2c586db034e147a3d8c6310dae102c33a82390c190d061dc834107ae1e663cc87b098131c54320855a980f067c0d2802a980b15f438781b70ac61e2a5dec27b059d2d36254857b0ac602ec41ccd870b251d5e3ab87f2906f177421d83f501c7038c0ea48238aaa154428f481383b61ede6ca859081770ea405d81c885a308d416640ad815a156a166c2d107120b321a6c55f069a1eda405c23506c11fc611a87bf83360b2a124c60904911e9626681628f3701bc123479587921624391441782ca105a3bec0f51b3d1d8611a82ca8e8715a43db474184823922395c65d0cae170237ec3bf0e411a061d386a90e35033606b80cd0055190e10882648c230ba419345a18aa21212299c5d907e9143e35e818906c1141e11d835a89d720dc390446b88ae11aa271cd550e45137e26481628447176c111444f875a15b4323871c888308441924433898a147220bc6a1064d0d8e22b849a869b210c3d5858e8627197c06f82a086130f2439082f99aae076a163c66b0e450b0e39187cb09350ad61c6829c84c71b1c390420782260b3a0f3c6071e9507960258dda831f062435e835e82a308d4164412d80ea104a093c03f0441031600783031699000e4058002814704dc042405182b23702016c5f7045d003627881228007000c028800d031e32746a4802d009e014c02a805719d634bc69f8605058a11043c984190f4a0494282402d805a34fc6a4800d0c0601440388f47031e32740518cdd00620312051c02d1a7e0034301805100e23d1c0c78c9d014632d40178e711a9200b469f800d0c0601440388f47180d028e0518d2b1a920034301805100e23d1c0c78c9d03ca1412016c18f193a04b40168031005e337465a81511a9217a40c78c9d084e04b40178cb5024e0a9c02880ab014634ac4048e6f010a04942d0811d1a8a01b415a8cea82a3063c64e8d49084e17a40518d2b0bc235242d18262824f01440c78c9d025a00bc65a80ab006233740168d49084e17a40518d2b03fe00340a884070f7e1f0c72d82310e9238cc697806f024e00ac19781591d0e33aa0a8c051031e3274096802f196a02ac0518d2b0bc200c466e802d1a92109c2f481ff03ce00ac0ac8ceb09f6351c27383f50cde110c6a2813702a20c8437e8d4d1cde20242d1415182a208920f3c18f193a04b40188cdd1a92109c2f480a31a560144010806f00da34bc6758e3309f604846a3880109ce36941b1412d831e32746a48427018b11dc062412780de105a091c1dd00da3d0c0da40c5831e020c64e40a3800601440c78207014601bc13440a3831e32746a480a31a7e) (ReplayFast.packedGroup 6 0x164a47dc12b025e325216bca6114ce0b5c47d48f9950a242453b477d9f6a1df247bc8f914be0b6447b48f985aa0b6c47c4fbf8afe0ef46cac5931b2a076a0cbc02f0262065a7decd2103b5242616b890896d715842af855d16d53eee06d81f29f730754015854902c53ede16a897e902715fc1de8812920b0b644bf477d8efa24127dac2db05b229c27cfc65118e938e616c82db132d240e00f8e388efb0b5448146b39aaa356413a83cb0ef91abe35786b2836b06f40da81e89a3f0eb43b38d5d1b16347c05a8f9e9af735ec38e4ea380ca3a8c04c419b86e608d40cd8150836b3ecc1cb4119823206d275bc3751d6d3b6e1098eda9f670d5c7d94f7f80323dfa08cc025004204627d9c15f0d3b1a7417a449b8b0a03e424d4fb183260d12730c3b31cc137662b883b301c237627d7c58b1d193eb61e58f729f57012414d458185de1602169c1dd05a53ea61d0871c9f4f1b4c36b872a8d37181c34d4fa58cbe383a24dc66b09353a9629d84ba8b030dcc2c04799879608d41e485890b023a941ae434385c60ee47b6879906853dc61b9835c9acf3dc46b34fa3842a0a7a7d0c0250042047277bc56f1ded3e7e323829e9f3b0bc41ae4f9b846a0f2c7664f99846a0f2c6bf4f45877e3d127cbc4cf0d3d3e563758f9486830b8c1a04f958dee1a7a7c9cf8d0e453cbe797826486830da41a04f919ab235543be4f7b9ace1f740b28f7a9f1f159c6be86809f07162c7c14f8d875a3e32782cf050ca53e3642588531f173d9c7094f8983fe0804133449b88ae129424d4f878426039414f4f85823a07a27c1c5371d193b561e38ed496970ee41df8b4a9f030a1c36845fd8bfa17027bfc01702393c2e1e68f0a9efb18dc1364f799ef205427bdc6a11abd3de61c685809ecf0eb47b3434587861b1c1a2826286ab0d541644f7785e23dd63578c0c9ee735646aa818f071a1df2768c3c71da13dc618387dc8acf0e942b3816d038d3dbe3d78f6d87720f5a3bec3c90ef938361e08e0c9ed7199472e4f698ece071a7b3c7671aba359c7b2c3050fb93d8e13886d08d671acc2e04f61802e06027afc46d1e813d761938049064921060e6884081db007c00b80ec9b7b0f0c6de87649eb716241e481d89eaf0f246de4d25879234927aacf41007e0c8a7a9c27b01a633b27a8c66501ea0b323a0c1a30e813d2e0bb8f47843e0ca2220c44113520b6c4fa4f459d5e1c8a7a1c20304020b2a17cc7950792162417c4e2f859e0b2c0378e2e9e830c8c79082209e7f08e41664f3d85d21ad43588df08d9b1c543664f37893e1a2a798c1a3033a00aa796cf2500e60b22794c56f1abd0cf61e185891b3a0cf40ec4e518e263942021c043008a0ca2792c2cf05923c8e3028ee69b7f15bc6df40e38ae60ec40714ed9879a3b62467c8cf0055390635b8e409e3b1adc2b88f1c90833c844208322831f16241e48d591aaa063a790c3230bbe0c9a283c3cd0a0d37be0bd8e4106520bb46f74f1d82f6357a78cc26704de01a46cc427f84fe0e5a78bc1a71df5357e29b8d5e9e2b019404b4f118b1607a2786cd650fb93c2e2c581a703d13c2639d88509e0f35cc1eb42c38b0a0b0a782c81110093c0e032806905913c061d7821b1db53a9635e81891d493bfe1d68d66888311044fa4efd89961b4c3588e6a9d9b0f247664efb85d20d6a2d0c3ad0ada1682778c83d1aaa098a705c5711c153a8e00c81188b07160c1e4826303263a8a777c30d072d3bb603381b09d9b09d41648d7f01ea19947668d249dd7019c664801b03613b8e12182ca9dc301a41264edd859e0b243028ed780d23b9a71dc26f04ce01a471d440380d2100a766cd570f29141e0d185069bc719746f144419dae09d476681bb075e2644108829d0cba195c1ba8e85040208e42204edb81c20a6a76cc6db034e0d7a76bc2d9137d3b566aa8ed09c4b15c47124ed38ad211a438e4ed1858e2862124c2490f26091c03985209d9b04940fa4ecb87421c6a763c25305913b1635e8d9c9d8721241944ebf8c021b7a220c72b0d62110275cc211053d3ade35a821906513ace32f829e858f16141634eb1846a0d72757ce1310a53ab674785209d573ce42904ea59b3a3a8e6ab81d8831f36740c781d89d3b08147334e9b848635fa749c3bf1d251df63ca877d1a49168638e8d7d1b15151e2a385a09d331c5413c83969d2f0ebc10e86b506493a56332868a9d2720f44228e879b7a384a730c0e71cc13a16319821104cd35a60df82eb1ad139ee2b683ad1cf6071a741c62d1cfb1ad43844e71822e39c2071c17701c539ee6be87dc9cf312cc26e4e4d8cba39320e9c65d043a0a8a056c1d301ce02b2125c073049515d62ba855a9cef05c40bb802a9c830ec47204391871a0e0c1c881089ceb0e341c183249ce304540154e6b85da1a7a734c325064e01241104a4b8ad215b45254e6785d600aa730c57303a939761658e5d059d09fe22e845f04fd04266bc8109072d39760378ee69cb321241954e5185da0e5a6f5cdeb0655393e1cb8d7904f21702726c21d053d391602383f69c7300940d84e3380d2091a715c21b053d38960bd81d49c3b0ebc2b980e703aa0c5c14f4e1b84f2330a70cc3b91ae9384e39e83d69c23160c0ed4e0f8766039c1504e0d8326160c0ec4e0b875e05ec07381d49be7086413740bb8ada02ea6f8c5c11bce)) (q (ReplayFast.packedGroup 6 0x13c448d8b4106ba1c5a5a0c71507260e2c30090490ced246e81a8dd717811c5e1298d4d17b2308c12e8c21023e16644018e311bfe30c475e8c270896096474484d1185e171c34783050d590c561298599100e368c82185b1086e148c268812d09e2142c2988c26845308a418a86978c0e410a18ac22904a6047c0908715062a018c38b869712360acc8228c4a923708b4197843c8d2f0e4c1c58696862b094c114839307160c5434bd04b05950c56611805d062a2f02114c25304ba047c09082290d2e1c5c611805d17811c5e71a806317891a5e1c7838b06ba05043fd4695984a018c6214229871e0e2c129825d06ba0e4c11482af093b0b2c21ec1410ff90abe1c7838b04a609741ae80af012a1fea114c2af04a6097408f8121007e0e4c1c582c9045210f471a8bd306722f0a21ecbc1093a309421e9022893b04bc4da809511bd08a61148694855f0e3c1c5825304ba0d7408f81210e2a0e4c15782c9093a1a5471a82b30b3a2f4234ac71517820adc2ce8c2c893b08b457e8bc1087a0254612812f12350abe1c7838b04a609741ae8393055e127468782ca893b127457e42af84a61c5415382af18620acc63e859d8c0619da157c2a7071e0e2c129825d06ba0abc24e80af168a1a5c616449d812a1ff2157c25304ba047c15982a7071e0e2c1ae80671dca0abc04a87150e2607fc08e890309e2102c36785c10cee1a3c2ef8c7a855f0984129825d023e0aa415782b3071e0e2c1ae887b01ea0fe42cc8803101e3b9438580af16862d145bd87090d422d040968585058e13c4425884f0d9e357439c85a70b3a1a5424e837d0a82115c1d586530e2d21ee21f887a8d2f19ac5a041af82861a5a08fc80104ba094c130803f07160e3c2cc8c39185240fc6238063023e1af477987e90672021c1ae8c5d17ee336c3c387c11c4613c40d781dd1796123462984512045047e130825304ba20042cc903f188e31b4823811f20971804821411f985217dc031822f0f0e1f047118c3907260e2c1c782cb18d2144c33c8bcb18a6050c08f81dd06b62fdc27d833718ba114457e50499bae0b22823c26118da094c6148715054e0acc63490458c0219da821c7150e2607fc2f085c0a07f0984129825d207d41061538676a07f30a461c87150726156438983950aa60e2c2a6838f03fe178421b869b0b8231b41ae860306720b2c63482b315f93a8675085a318e140f62f485eb184540ee6248ceb188540e662f8ceb18a140de81a8bc5178220645e850359bfe048471a8c2d1982308a819cc271c6a2f2204dc06904ae026a6a4c0631a91016e02d82b11a9140c62f58616a05f018428184089a9317ac6a44355871a0d52816cdbb1bda3db2815c0f709523efa814c7af0f66409e3b38d5d0f56409641d87dca047019c6784119828a077408c481d903a3292810c0df013d3d660178f58a03f01540404e238bee388a80ec28b0415406e4258d5d1a4540662948dac9d5f3abc37e49098afa242437e4ff38afa3fca7b0c0211ec137ae1d782111bd5405e2be83a1077e164c3f587ed0fe635546ae873d0dfa1c6c1eb86bd0d420d9c3844f97874a071a742c3751d0936ce0198db29497158452542c7878e0b1a685c3b11a150bce1798f96a02b00cc03f469780da1a5a317c6250c5d1b2e03186caa0270ec473b8e9d065540464f5852d13e12bee1e18afa9e0f0e7c7834dcb8776372a271c57d09c61642553caa50a562a9a807c3bf07760ee4583500d931a14b44c34fd984023f62805c325201310ec191500787561c6a802c3a90391400e7498742803f007c00b80f09e0f3c1c0e44a6f8afa15fc2bc8a6ea00313941934fff9afa1d0a7fec7671b1602d41d782a1071a105a6a9c4171b160e346a94ffb856e3492641c12b025204bc6414ff98fda164a7fbc6191ce9320609b81351901328e30585c0991315fc3b287671ab21fb40ed812f0b2532166428c890262328a722c4831c893f6e7ed88e69fc33f844734ff58a5a12ac5054cd18fb6146a47dc8fb19a204dc64448f791ee0fc2668c8fb19a13216094812b1909242648488509fe7367c2c944e389c61faa7f8c57d0df93fbe02a882e9fdb05740c04fe383fe3f8a7f5c3e10b813fa61df882a9faf01bc7eb4e5d871a0ba472e4e25876238927f3c42d07a51d462648750996f0bb465b4fe5873e07227f1c20305393f8629688ec9fbf010c71f4fdd831214827edc52b11dd3ee61d88e771d3a3ee27ecc60b18ed3f5e3cd824d193d32ce145828919650fbe6db83ef1bd217741944bad988a2eb45c78c5f032e31727eac4ad095e27ea2e8c5d10baa0c92275c5d307e90d1e27583469fa727c429489f29fa3288c2948a289493158c2af855d149123de02688f69b4b15f46d24cfd8b6633f27e7c6f906553f361d88e9d064e0c940ff8e769f8307fc7e04fcb9b6e0ca27e4c0d900551d461758750824f176c0934ce78b62339a7aac38d07063d527e3c6b906493f162b0855f1279393e1d78e4e916722d416a88b29f8715842b1855d14a53f0610082649a831d9c63c4c959a6e35042138c949f6b17641f74e458bb23912733c03d065535e61b383d694770e7c1ce83a1147529de035803f01351ede2bf87b703b1299e0ee816291ef0ebc023804b1bd50b5e47b82d691f30e341c1832a8efb1df447c4a619af2399c1cb49098f56) (ReplayFast.packedGroup 6 0x371c11886010d3631bc6258cef18c21fe43738c7a8463371c02a80e9208617c430182308be3410c3068d3518dd08c682186830c1901165c88c2900aa31a407487871cde3d645d780450f8217c40ff85e1052613a462e8c47106a12540e88bcb17ee08c4036802f00622ebc71e8be28a271c541c9838b0c0602bc1648676845f08a412f8c29010e2e441c9838506ea08bc5fb8513009a304434b8c47084a108462e8c530de30a4c67782a08a270dd412f80871722304434b8c470fd21bb4636422f84520dcc1ba825f010e08bc5c84231985201541c9838b059631a407485130f0e2f2c737806d1eb2020476f8bae845f30443768c290d2e311c026805507260e14636822f175e0a8401781311a1231746778c5308423d6437d873f179637fc71184f11d2108be34b8c472086178c026805503fe1bc41498c5d18261f0c11887ef045e2f2c153814b0ff91bc6629813708421bec5e5806d015600ac0ac8be300623424365c70518b91a5e14090430bc201543018c690d2e2ebc2748c53026e346a34bd0430c0631a414080550262346a237c06d02b211ba2fec7150e2617f2310c02f00622e722fbce7f1c5117ce80082588a3330946118d35185514266228c6108a3180c821443d8b8a184a130cc5d084e2e3a114c08704da188482141e786720cfc5f7411f8d8e3104618833717fd021e129825d023e106c114843d010e079c375838f07160d6c1c987130aa6155c81e851d0dbe1804165833b04c2308c5f88c4b188a0cdc1598b010a562c0a130c423083e309c81c845104c10cee61b84231865098603187e501d22fea043c43d0452047c20d825d04a6098428480870aa6155c29282591d121344273833b188230c45ff8be91d6a31fa19dc385071e0c9c81e838b06b60cec6108bef18662f6c61f81530d950cee81e851917da308c5ec8c2f0676140c1828b288a330ce428c8bfd17aa2fc42e383050d1e209c646451992561e143f085190a06313475a8bdc8a330ce47a78b4916521b3c3528be6810f40f420d8087188a09646198c2317e2313c27e8f4f17ba13b43844509887a047c20d85530aae344c21e811f00d6106c01f83930ab20e3c2ab81ff1d8202640a080b30056058c24ec5e10de110f608f841b087a1274285812c893b10f48218603023e106c01f85e107e6148c12e87b904c2408c26e8dd1044910f6114811f04ba00fc24e8509087a31142148c428a1300fc08f841b2045127620d803f04b237e4273841b007e0e4c1c2838f0bc20fcc744832706260892043c423083e309c61b8c652072018c04384518b8a39fa21ec41b0846107c8118c508813073c150436d98b233ac63842af85be1e3c70b8121100a00b430985c7185d08a608f825d04a6098401f8c39185208a462380630bee0abc1b6832f067231b482185b10c0231a407487870f8210246a686eb08360e4c1c2854d0aae317420e8c5304b233ac0e784ef05421adc6084409883613c4204848b08790db620d803f06da30a4623841b007e0e4c1c5838f06ba410c30082cb18d20acc8118c53091626e221ed02318a50db60338c4718520e4c1c590230132314c0a082c917960ac42468afe855f09841298c290452311c2fb825d1872047c20d803f0726154c1c5838f06b62fdc3f283370f0e1f0415782c9179607a41588a65160a2c1c1e4836d1606158421e852709c6369424a902e887b158462e841d202d0db613082531852097461c8bf7066e08a462387e50f0a370c1b642af80ca3b22114c26104a630a408f841b04ba08a415782b3056231a40578bca855f01ac20d803f1d9230a461c8bf7066e0e3c1c5835b00d6106c01f8393059208ac67882ae84571c542ce422984c2094c614825d1872047c20d803f0e2a0e4c1c5838f0f7231b41ae8339045208ac16490230b3a0abe6298bcb18d2124457f422b84a6097408f841b0f720e3c1c5835d07260abc24e422984c2094c61482b3056231a41578bca823f0984114811f087a311a08fc22904c2047c090825d1872094c614822b17ee37fc03185f7005a323471180e90be60a9c197871709e23a7c634443d845240fa157cd8f055d08ae38a805f0e020cdc07485e3045641046344229823e37fc090825d04a61c541c5838f04520d6c21e85eb1c6a142422887130aa6155c5f78bbb00ca14645ff869717e2147403186df01d218045fd451997ea154c2ab86bd06723bcc28f822d17e20acc6da8bfa8a1338d42f5851917de2eec2848bff067232341168bf1056610fc0578bfa8a1314245f88063005a388c07482a709e23a7c5fd45198bd61c54228c05f0e023a0411780e9187a31041539044887b094c1c7838b04ba08a41ad811f1bfe00fc3898bed087a40f461181d100c21f9c6138407080a30c427886df0c0240d46168bc109160194612814308a2026221ec22904a62fb412e8c21071e0e2c1ad803f0726154c2ab90430c0e180c61882cb185a0cec21e8c270a3e08ca21ec06b087e2bf415b8ec9178108a611483158bc6410a114c11f02421c4c11483151c6a08bc3d082a7065e1c5c21e86070a321b7a21ecdff024203a43d0832f045e0a9c71a85590e26154c2a6855712361b7c300843d179d246e2788407087a2f1238bc32f04ba1c5c21e8bc28e2f047c0908087087a2f4a18ac22904a6097408f8dff07160e3c18a8c23080e))) (q (q (ReplayFast.packedGroup 6 0x10e45fc42318a3230b431c8f05087908a61fc841b00160c3c12c86b708dd048e042841b00162e444248db70246171432f8b92824707fc2f085530a9a1c542ac83950d362e6420d8085172208a40918b8c8453106c12c84d12086178c005830f05ee10a45c784e5172e1a3c3568e311a05048e00588490bc20e4c1c28d35081100365ca8b8707260e2c006408780d632e2042c1ff0baa17f2041cc69001b0b2c1598a828017002c041841b1d1e020c006800b04aa021c5c58c47085a10bc62182291889020e0418123001a002c12a8553071e155c0ff85e12086097c11c823d047e18246238c430452146c2cc88091cde021415c812b174e2f1423d8d63015604640b18dc08107048c006800b04aa07fc04185df04be08c462340a39c3e1a2a041c00b0106028a115ca0513f619444cf40a38456191c18a8123001a002c12a80a3188d08ae18a8123001a002c0ff822b0bc2097c6268137032a168a051c0a31d41097e38a8713194508ae006800b04aa1c5438981ff188e319c30585db0b81048e006800b010e2e2c041c60b208500360058255010e1c5438985530aae0fe40418b910bd208ac0068b8f0b3220046ff81d1170617848218e1f047208f43048b950a3633040918b7e84a3158480b422f8c0a1c542468677058a2dfa006c22b001609540438083172217a438a87130bc2410c70f8239047a18245ca8b990b3220046ff8cc10fce2dfc5c18229171a122c0068e008453002c1288385071e110c1144197832e0962115c00b04aa021c0418b9107f209441c2838f083638242118b8d171e08a61148258832f139c80040838016094412a8385071e065c041841b084a108412c8c5d18a608a627284e7064e19f2041c00b04aa065c02b87150e2617848218e1f0c1231a463682290f7a1f0c3e78749010600bc0188baf17c608ac62e8831010a134409b866f08f6314a115c29309ce314c337813708ca3432114c19700160954821860918da1c5438985e11c3e31a411e82390bc633d466087e709e22f2c0918bf6832f109c2cc800b2086182411f823d0472109c2f48057100237fc67a84f1101239bc114819718263b3c15c808517d2316c5db812b08f6358c5e94229884e028e4048e6f0145065e02b8083005e00c41148085024a04ac0cb422984522edc3f38b9e845308a43f38c650526316a114cbf505262fca0cbc903036204740ac8bb880a31c4c30483590dbd002e043800b170e08a41178393070a17840288c2300be309469a84e90df5017e09b842d2086180c61681951bb90146821804d010e002c5c38229045e097c1fc8057084e0144613805f08aa309409b848f091630b43008c311ce6304a02fc00b045208bc0438b8700a2309c21383f92086178c1c9838b00be00bc0188ba317b211ec30c8c2f0b8e1fe44008dff19ea304c0e884f118622fb430083530596046481b405f801608bc0438b87009a017c092813102562e8c5e0847b1c7e0a6461585c5103d017e0058229045e021c5c38051184e109c02b90431a1202046188e6f0c0220246ee8c2c80a317840288c250886073c6958ba3032e30aa028c6ff185e171c2138057208601340838cd9026e30b440088090c0237fc7378c310fce02045f6803117b20c5c2738e42801708bc114808700a20dd40058b8b00be38242118b8d0cfa2e3a02fc051010e08bc37888010242002c5c5806301d22e5401682a700be18045cc8e81170617ac71a8b7f04560cbc6ff800d1c45017e38a8676801711440288087172a021c11480510de2200409080e900160acc1178e3516fe17ac1ba805f0a16201470b880303f21bb437c8b99172e171c3478ee90c7230442188b9305020a645c682df026a2df2285c393071602bc1658b95056626d202fc051010e08a411786f11002048471a8b7f00e20dd420d80af172a03a402f8b830e022e3c28584128e03106c1c9838508522e342f084e91a323042115c22d191a0a9c1598b8b04562e52378c22f0b3201440438229045e17ac20d86130b8a171c5c98b971a561bfc373cb8d08522e3a028c22f00a2048440086e7084e166411746e780a20484400822f0bd608a437c813f8c2611bc216859880a30154117822900a2106c216842f084e04fc1ba86e68a1338d407485088dcf38d407485090cfb1414608450998ae310c0578bc68a0b01341c983850de111be2e285c718e2316469a8c4c827f03a4284405180aa08bc074813f00a2315c118c1370a0901b630a8d15203d01461178599045e17ac02a87a11c6a04fc821860100a2356c153847700da3a0419788011bfe388c23784f1045e08a411881230e0a40ca118c70517e901b60518c5a80a3410c30086031c6a2f146278c431d0204dc5f8847700da01547ac8081174e00c4055805117b904fe02a80e9045e38d48218d5b054e17ac1188801101239bc7ac85f10c06180433e8bc5189e2e9c740813f015616d45f8467da08608bc2f58e3500aa03a41188801101239bc7ac85f10c02180c6ff87a1065e08a412f808707260e1433e846f0dce0a4c37dc2a106ea3042373ce3518ca2eb45e48e81027e02ac3bd8bf488df388c27885eb03a21c946098bff17d211bc5e945f19bfe17845e88bb3052613a409f80ab18c2312c30d81d100da2fea118c05501d2410c2f0804d045e08a412f87150ab20e542a9854d03fe) (ReplayFast.packedGroup 6 0x311c5ee8d290bf217fc0188ba71896177c6114053862a002c2f081f904620c3c18c80a3009a410c2f188490502048c38a871300be31246268bdd1a52171c0188ba7026e01b43098c23100a202470f8e171cde312c16f8cdd00a60a9c5e28bf1069e1e6a02fc1ff0bc2097c18a805f2086002c187831503fe178412f81370aa6153438a8559072a1a6c0fc8319014601342f1812300aa11bc0408e6f101204fa18ac00b0146013442482812086048c5c98b8b1a5202143018b7d17222e5409a8513197907e605190430bc2002c38a8559072a154c1c5854d071e07fc0fc8b8b1712097c34d8603170e0d74157cb99067200320fcc0a3009a002c82185e102461c5438981f90bfe182c70f8c49188e312c6948ba7198a37720fcc1370146002c4248281208607e40638c47184617e402a8d1b189507e609b80a3009a410c2f18123001607e469482af174e30cc611802f08a6015441782b3189e180462542af8c1e178409187150ab20e542a9854d03fe1a6c67b86f083f3002c424828120863124615860300aa346c63740a387f2127c82185e10e2a1c4c05185ff1c3e07e422a800b1092127c26e8db683f307e409b80572086028c38a87130bc2387c2ff804d0246002c18a82af18de34a43778bb2855f0c5409b849f0246002c15785ef0ee2139431084399c8a1a2a18ac04d0016319c6348d2902662eba157c057009a04cc08385c7087107e61fc849f0146410c2ff804d0016212418a8b928147048c82180a3055e0fe4026849f001621240fc85f918ce0c5632f8db71a4e19ba0fcc04d001607e402685e10016212409187150e2607fc33c8c6f18d2114432f8db6855f0e4c1c58b87172217e41658b9509160acc30f8b148147048c05182af170e19e45ca42af809a002c0918057055e11dc09b8081005e11f4694831488fb19e45d942af809a002c0fccc2b185a34a40998ba28147183c02690430016048c30080a300ae0abc6158d29026e07e423e42af80ae410c300804d08de048c09b82af203d11be30785e10246002c01881f91a52000c5f2882f046230ea157c12308ed07e62f08123001600bc31082310de1028e82186010cca0f6402685e300160c3c17b884905021784091870b17262de45c38b991a5207e40318b7d105e04d45c4831904622e5c5c0868f0e5e171c157880310020aa47188ee91bfe1aac3568e23106a159426a8501090e18ec3e2404d893e410c32385fd0df601343618b8b001621243238393070a0a8409185e1208617f437d804d1722171427480ab0bc60fe40518b870d2e35243008615054e2e6440087e908de2e0c06f85b481471bec323849f0bc21c5438980a289d32e4424f87150e262dfc02d80a3170d013637d800b1092191c1c983850542410c09186ff0e021814274804d178a311c61185c500b50136380800b1092191c1c98385054213a482186010c0a1bec2f18123009a12345e08bd31796018c2e286150fd220045dd81211bfe1e8c75e9032809b410c38086010c0a002c424864707260e1415086ff009a13a40a38cc907160e4c1648553071e155c0f4852506ca2a7c3838255025e0ac4480893f03262fb2383cbc117760cfc5e947018c8e1bec79b46ff8016212421b8a7701be36da37dc00b1092191c1c98385054217f482185e3024602142fc85ff0d2e1134810877e8d2f2e2c5ca8b870c72122c159881b106917f632385fd0d2d1bc65d78ba3176e3fbc5d24697893e410c34b80850d87180c3454697801621241c983850542410c09186970c3e36dc06f813712151a5e005884907260e1415080b500f6127c821812308aa1a2c6db86751c1e28cc5558a8715622acc2b683ad03923c24163467d846213ba2fec5fd0c8e127c0058849072615642a6853b0cde121470780df03e918661c98385054117f612c800b061e1564323849f1b6e21242a6848501be382c0fa406d8bd604dc03645df8566114a2eace8f185514661598d5a8a270a9c159825b170d114e098805508a5142e74785128a0b181433b44e980ca002c09d8754891f01742468e3688df37fc09083d903f2323471186c30d8e1fd456886491571114630f85c08873002c6388d2917690c5633c8c6e801313e4004883085c33c9471942b986ba37f2149c063101908c602482e08247106c6db841b04b20ae4118800b0092175411082930246106c1c983850e8a0c54695835388f60a8218ac3151716310c2158c44862b0c545c6841d171d0c56210842518a10ae6118800b061e0e142a6838f0aae1adc2778707064d08c615c829302462e446238425084209841188c528573048c149829905722e2c2118231171d0ae609182930532109c217823118890a667048b8d084e310a149c41b001621246db823f847e027a12ac48d025e248211fc393070a0c4a118c00b0a0a2122114c429083a311a091c41b0452048c043c00b010d08a611480c7810a07fc2f0825f1852002c34b88488023208441287f50e9a00440634229883610b4217822907f2002c38a8559072a154c2a681ff1092178418790431b6e0964140825f0d360bdc2f1860308ca1344118823f18ae318463e84e518f61a3c356882102423a0421c8bfa847f410c2f1861300aa36dc232800b10920a044018801101e048478783f90a12154c0ff854d0e2a15641ca85e10d3634d40018c5f1d02)) (q (ReplayFast.packedGroup 6 0x319c5c88baf08d204dc48b8d010d15114e017828f0d86114c284861916f9142621681370a11186614781350a1210b4214860b8e0a2e3a147c0030c160a3c60c460b85160a245d845098d16340448a445387f2000c03f8b8d175204c433886190eea0a9c0908453184a01dc305825b84b60dcc6cc445380aa1422017c6c300061c5438985d90e52198c33d8fd904d21bbc017807f171a2ea462b8c2502620acc30c402f87260e2c165802f00062e1c6008c2d1fce2e8a017c0030bd61bc434a8b8518362e8421682b3005e114a34ac5c905121a545be46f194f229c421682b317291bbe0018c1718a62e445d78c69185204dc1448cca8d87000c1c9838505361ca423746ab8dda316a34dc03b0ec51a5e3828c148d2b10b4019806c851f0a3c5d0467d94b22acc54385fd15550fee53d8a7907f629f233cc5dd04bd18fe0a4890e81df052c07742b987160e3c35e82b88c7b12a46a7463b877a0e7c2b18c89039118860ea84ef008e177423a83f28c3f0e341c183228c330a24671417f819e3f2206ac0d51ad5032e065817e8c2b26343c189908c0f3f4c4fa45ff8d06053a2fec2c71aae20a22fdc2e70da117ce31887088be3158c6dd8ded0b3517be08983cf1b210c666ac8d550b2a0c6437e45df86e2063a103c3cf040d16d639e83cb194e0d9c7b945a790260adc27145a38c621a2a2cdc39f027d148e2b185928a27036c14d423f8afa08fa07cc3c70cd603e416145018e6e1c72274c003051601fa237c39308dd1396001829a89af044c785449d830a0752243c57d0e3d11f63328fe888f30f0c41542f981ea0be223bcd7b0f2911be001829c88a30ea414781c8889b000c1c98385053910261d98408889337b41eb44458946164a221c7eb1ab2383221bc003112d102606d8d76880b037471243958ae603740ea43539ae6071a19ac3bf1b490c660c486bd0a410c563f682939aba1a0211fc4ad0b25046e08d8efe84633ffc63c41f983f607f41be419781ee349209fc3bf07ad048e1d687671aba3b4c6c5411b9afa348a063c6a102ca39ea050c0b50b41021603f9015001d02060a681471a2232c2031c63d0c7e0b3a02fc5e500b638d4248859b1039014e2d386ac809b015c0198776808b3f0445c4031851200dc234820d1bee3392005c5c919b1000e0ff87130e2a002c09188490bc20c3c82182f7000600c40228c51009a30d402984d104b219bc02f8c5301021c542ac83950aa6153461280630a461a6c5c687ff18b5018e6128c430d2a3bcc19a8c5b0c02315a02fc0450006013461a803118a2410c09180850bf617fc6218c5b1de63092029c045000600c462890430246014c62980850bf617fc02f4053808a000c0188c512086048c0298c570c061814300805f98861a544188c5a80a7011400580530c1e0c3c42486650d6e13743374053808a000c82185e3024631642d18003008a048c821800b061e0bdc0188c5118b2171c0298c57100638c4356868f18b6181c3048c4310323092026c03100060114628800b061e0bdc82185e11092048c2a68557063208c462c84ef17be19bc26b804d18a6171c26e80538c0618143008c430d2a017c62d404d8062002c18783190bc208c42a6855709de096430f9042808b1a1c005830f008a21241c983850d6e0d4c33740458016212401880450bc208c42a6855709de19bc23d84790c310116005884907260e14022866f08f6247a022d04300a61824300804d088a111c0918045009a111c82180530c121804218812300c6166440081210142308c08d8c4a81430e4c1c582cb2086178c09188011bfe015c20288091cde002c81a8731185a3d642f8406397162e545c380630669014e026844500160c3c0188dd0809b002c1c285e110920e4c69584088063002c1878385071e1c140188443032d00c602680030062314a026c70500160c3c1c2838f08921d142f9403180061bdc62c85c70e0a000c61a904300160c3c4248123070a0e3c3508327093a139c62182590cde00c462b86050c0230941498c5a8063183c3328e788007002c1878385071e00c4001804d1d12139c3828326809b0284001804d00160c3c091838f027e07e411f8e4100a62b045618a9f146a406c131405380a6183c00580c72086180424f884909ba26442518988847f410c36c80c683f32ab455e83df156a128c563413fa0861b5c063c0a10006014c307800b1ba20c3a051c3ad1aea348a050c00300621784005854d0aae028433e408786e23742001c0530c1e002c42485e10e2a1c4c12c866f0006020670f8e78800719bc12c80530c1e002c4248e790cde17840188e05009a002c42480030cbe317a001c5e10062381482186010cde014c307804d001621240408003010e1dc41188708810319bc005884907260e141898abb121a12a456240038bc200c4291866f009a002c424812309ae0204050865f189230ec6158ef30005021e32f8be48103197c638405f8d1e3af43dd86ac80a700c4026800b0bc221242a6855700be11342258c6700a6028411884ef0cbe19ba029c03100be1134005844b18ba014c623849f20860c3c2f0884902461c543898c39010230a470f860909ba374433740819de619e4636860118d1017e6db8031001608fc4244053886e021a018c04d0bc2002c05181f904620c5402980c72086178c091800b1892) (q (ReplayFast.packedGroup 6 0x1c1402f805b085e04cc6328c270a16179c6308e7f0a31016e06480030e0600b403d8269000e2ac45598705035500b606480070e060e142a6802d0a160464035805b029a07d404c803d03a904661c9838b0596000c1c28b8704d22e541598687053a13a4538405b80d618fa016c0c9000e00b402d86f90e0a017c114903d0006010408c8c0b1846184c40188011b6204843388e35174e2f140a4847b1c7d0466020903d000615642a9854d0aae108c60a8613100620046d881210ce240cc6548baa8137000c60a828b2071016e1c2868708dd00b606480070e0640f42a985570df21bb4382805f0a36016c40081211bfe026c6188c65189e38d40168c8d03a22f4c153832f02322ffa04dc5570aa6146c09b85570aa6146c001805b100620046d88121035e302c61186711c6a2e9c04d8bc4835f37fc09087e7045e309c81981af17e908be00184f91d7a388c0278c010c7e19c45d14137800609a45c58b8f09f22ab2064c007093e000c37680c91d1e04dc5c28b99171607dc2e485e707b208a437c87051ca62e5c5c7880310021a3c27c8dff1dca3ba436786c9080e38041e1805d0cce116416142299716108c30541379d1e04cc09b8229000e0d9c0018393070a1a1c1b98375053a281c4f583bf03660f5c3d68d5504c6276a114c703000e1bb424f85530aae1c1428d8b6716ca2d3c1288b62826f1c14381800701923a3c09b813315662ac40d5c49f155e0944552413780060e4c1c28b8b0e0a1a1c5c7829d09d2108c53c4133885e109c3828c44825f01a41c9838b05c1032612b8cd68137019431f405f800617242e38c1c80b740c430b85e718610136373842d085e3142017c29918a62e442108c46800f1c0c361802f0082013432387291bb6119433d805f00b615642a9854d0aae001c5d78ba908521c145d5400787260e2c1658003025e001c03f8c1708521a5a003c0370512026c6298c29026a0acc68d82df000e1d2c3c8409b86ce026c33887791c2e1d343ba81210bca0a2401b82b301d22b5c11682dd000e0ee405180c8825f000c6348c1b185a172433885eb1a0d01b65d78ba9083e2e9a02fc04d0e2a1b0c2ec867b0e5200bc020870307261c4c2a9838b00b60b2c097813300d6019c0328e270c1a07a402f806d0d7a29a45698b1b162a0c241448491175104ce381804d0e521b0c33d802f0082016c097839307160b2c29985590aa615342ab8099013a0504059805f00da2b4c4618289005604cc0b98d8282672c2458d8b1906ce04cc5348a3d079215b4783406d856e01b45e0405f800601fc60b8c0100be2efa099c7050aa60e2c2a6855703d21be41ba8e5509dd04be0018c6918362ecc6078c2c80b7095c65f404d805e04cc02680410d8602640a3828f133d01360998703005e013436183930aa60e2c034806b00ce01940f482c90cfa022409b805b179a2f145dd828b0fd20b5c1848aec80b704bc02d413787260e2c1648bc1184a04be09788fc80b7314c61285c900b504ce381802f009a1b0c1c98553071604dc034806b00ce01940d581e9059204cc11482b1045e096c1458255189108be56a891301ee297a114c229179504ce026806b00d206ac1c9838b00ca0b242a980670d86155c04487050266147453883fb05622f1209bc703026e00ba114cbc7083e2f120d5cc291846107c61241379e56095c0208715072615641c5854d0132051c0a0848505920fcc2d886770d1504ce12d828b0452317a055cc250852309a04dcc2508521c14613406d8ab2154c2a68557056232d2026c0410d86000c2ac85530a9a155c03f8c17183217140268cc700d601b42148c150de6027460f82570bce3004309880102423a0443d8bea80db155c2ac80030aa6153460b804d198e01ac60c85c5013a095c229404d800601fc20f8c190b8a33644008dff091e2efc032804d051e04ec055809b0c363002026c0650006306403f85590a9a1a6c2428ba108d22ba2017c6c30e06000c01780770266013403f8c1718322e14605842d0b8a336453c868b100209a46ff848f00da2efa026c003009a0a642e48a7904d2166440188011b6237fc3f1800100662e345c581071c6e08bc5ca404d98a6319c5c88c47026e1734210804c826701dc36187150bb21ca4331867b0356314c5c88baf188e04cc63441ab858a000c3898299117a2bb453c8aeb18ee09a42f1823903562b4c401866b1b6219c45d942c580060b1203bc00300ee1ca433d8195058b01fc5c28c0b174204cc60d419585122ebc5d48b7d1a7e2e9a03bc00304b613a409b80771832319c2388c4880ef13a409b80030516305c605842d0b8a065466c406d8e2a18141628676805f1c0c001802f00ee13a40368c170516319a274c003170a0a2c5c9406d8e0600bc03b825b000610b42748c190b9200cc03685d489d3096c21680030b8a0a2c74784539802016c34580af177d096e2748c5480ef000c03b825b00fe2e342e480330fc636c440186130bce1aaa12dc02f04b602bc345425b80ee1b0c12d8e8f16fe000c1c9838b04d20b2468e8b8684b7000c2168a791d1e09a203bc453005e000c38a8c1718a6319c5c885cd026e00cc6fd87791022385c16f82a700ee1194787859d18d101de02386c307e616c403b8bcb027a38fa03bc2a7056230a403b825a88a700bc36185590a9a1214147845318a6) (ReplayFast.packedGroup 6 0xc410080030e2a1c4c1c28553071e155c2e480330bba10ec2e083230bc6182430b851b100636c40008a93166a2cc4107823d00722c9c3638be8800300242e48007005a00c43898715040200cc2ee85c10bc6185c4038da3100237fc4018db100060e3c1c2843b06461aec26885570aa6182428d86a1001e00dc0228ebd09f200045568b6716ca100429787e3047215848038b17107a3554163404598660c045ee403780b63102019c009000e00b4100860f0e2a1c4c01985d90b8218243844033800e00242e4802d001e00c430780331876312463885e91ca60c0c40188011b6237fc384820f03a200045fc840709e20142019c003071e0e14003832500121724016800f006200cc02a803b0bd2394c0258803100220246d88dff1cde08340e88037174a2fbc0ac831a806f08041818db3176a2ff45cb807302b200ac06580988067000c1c78385000e0c94018828b08de2b6a007c0310012001c00185590aa615342ab8c15186e17240198c451ca6200c6d88df517c210ec6318057001e082c01b8bab0e520a2c62f40339d1e00b2018c007001200b401886a10006171c0198c1500ae3a3c62285e91a0e311420f860f04c2000c60a809b041500ce01886a10006171c217842308523a3c60580651716310c6758c490d06312c2f2843d100636c480e4031840200c419d8679187d00c60198031040201142118429010601f41b685dd04be40ea041c4230402020c12f85dd0a1631ea041c7150e26313462585dd1c3d01f60228423000617947478c4d181610ec5ee843d1b7237d2026c03d19e101166318003182a172410087150e26177421d85c117c2178c6838df480670804217842718c619e4622403184022e3c5cb84230cf22e2a016c0090c1e001c0018393070a0e3c022826b00fa01340188033005a03245c28b970bba10ec34381cf06462e045c98b7d0546020a064c003072615641c285530a9a0e3c2ab842f182a318c2ee843b0d0e073c1918be118be0a8c5d5808386020a445394033986e10bc5c44031970e10bc613402d80060e3c1c286a1064a183c135838b00622e145c78303084600b45c587b906b62e0c19b8a8e8063000c1c783850d420c942178427182a31140198057001e00c43ba87b9024224ac5fa407d800e002430780031d52011600380030012183c1338083000e000c004860f04ce0e141c5838f06b6011454e8ab1156601f45578aa50d7a1b847f883a1064a214c54980c58e7a02ae1b48f6c808b001c00480030c1e099c66b800707160e3c1ad80030012183c133838501561b0c2f580c50d7a1b84192805f0c26200409080c901d2011454c8a9715222a541e185611b4a10a480b40e98006300c19b8bea819329d454d82d5045903163078003070a154c1c785570a3e1c2421d8323018a079c5478aa3154214ac60a8c3706022f82062cc650852316a041c0671e5501f6559838b071e0d6c54e85530aae147c08f8aac808b015c214804480cb015c211805480af30dc1818c6280ab31341818c3280630e3c1c5835d186e309c03e8c64805b2e645c4838b071e01545c34009801200b40184045986a0c0c62c4031800e174c38987150062000c1c98385071619fc02b8f430d0a0a74459804480af1c4c38a861d0b8100c67e080308077000c01d8c03183a0c145eb403b9c0e0c0c1838bda805b0024003802d0ab21534344877f0d0a1212018c625106500b62a9838b0aae00ec0a38e63013e0264011804f00d6019c03281e9005a147437481ed0716154c0f4838f06b6000c018805717de2fac1808bd480af000c02b805b04662f841808c1480b7000c60f830117d1015e1c9838b059231045e18c37184213f41588d048063000c1c7838506460e2c1ad8031188230dc6108bef09fa0cfc5944031806227144b3819313a100c65f68f4917fd00b638a838f0aae18ba004c00700060e141c78009005a099c034805700620c8c7608003182e0e4c1c28baf05360a244cc403180ae0024001802d04ce01a401e8003182e02640a08147029a2f2c5d78c53006200dc1448c6704121de43a68ce508ca079202bc057187100b60018c39070a0e3c02b900b0059015e0018c1706060c04635843b17c501561ae807c8013000c60b8c39070a0e3c1378009064a31ac181802d8006305c3618a7305160a2402d4009800609bc5c88c390012020c62980571d1e30a401682b918d90026001826f188e01540048c3918520ae43708c6c81072e441c5838f01063a3c016835c8107000c1378b9118723ce40168c2918da0ce404140559722311c21280548107000c13783930716089c341808280af10ac02ac6f718b900b66148003182e00cc61c87b917ee0cdc37080c518d500261008003182e30e438a8713070a0e3c21d85dd06462f8c2e086bb0602182437b84d118da002462e40078e06001c01680551722015c0a1883e80af01545c8814d00ae2f2c02a8b9107260e2c04f825718520b2415888de80af2f2c02a8b910aa60e2c0928129175e07cc01d902303d1015602a86ed18da3a3c62386cb00ae000c60b80331826342421287c3024a04c43a48baf1d9e3a9c5f1405598521be43768c6b18da1a3c2fa86830006305c2e78c2900aa01ec13481f707260e2c1658c69056603a445b87811b623ba41a5863900b72ebc3948c66805b032401686f90dda)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x52443e888310d20ee47b6857f0f5a1ebc03e8d5d032622640ab88950d02228a0abc57f0b76080401181ff0a6e22a421a831882930e6c1ce88ba828b15f43914137826e06f40f5813306ea0ed444f83670402080c10281ff0c6609a404a814d00020e5c1db83cf114616fc2dd8c750c8e19dc0a14137826e21520a1c6330d1504de44382db10e104ce0998f890c6a222a099cfc1003a008c20d809902823e24443887104020b5443b867f059903a607488828263355436882ad0e4504be08982c8825708041028da882430da468f8f6e823f21b4100801d004607fc08ccf2f1f11041e3d7859a820b0ef41df88b08207080410283cd034e1b6c1b240e990fa0da444340cb803a00a410281ff064a0c8c35b8180819315fc2c4858716e502f611a8dce8137320c6408c8702623282042c2cf19e60b22041c901094623fa03fc2cf1e8639c203ecd2103b101de1298ed680db15ac05e8f0680d7075c39340658af200c2030c4cd033e147a012c02500423f3202fc5631b7501762be855d0e6e1a0202dc3a11a5d015e1cf83530b3501563b38d5d1ef5014667d84ee809f191c016404d8ece357477f8d6f0e35011614a8297072d00ee2db837105d216e42d88df0807301c4209403782ae0cc4173875f033100ce608807e806315742c840119dfe05bc6c5400d801a334c2468d3c801b122c2488cce80170044356400980d61e22003c3711b9d000600086eb006600c400380090016183c0018267001a00dc66685eb00060a640578039085a30d403f8c5b0b9217da01cc0030c1e099c1c7838b06ba0abc5c44037984a10b46668b86801b001c001800b0012183c018803304ce0e4c1c5800d19ae05145c384270072308a006c001000e000c00580090c1e00c40198267071e0e2c1ae839319ae051401d800d17121b0c2138037186500ee0a280070006002c004860f04ce335c018839307162e642138c4f00731b0c01bc0af05961df2006c5eb0006183c13383390dee017c34185f7001900ce003800900160004293860f00060e4c1c2838b071e1bac37b835d064a099c164803700662f0c1588a8d15162a245408a83150a15841d3902c8067000c1c78385064a00cc4c1403787260e2c1648003071e0e141928527184230046178bc106062a4454b8a9915022a541df82b70ac2138a019c0030672307c63f8bd306060ac454040318016002430780070006099c4c3402d8ac215f4280400b806e002430780070006002c1378031006600b40ee867c806f002430780070006002c13780310066092c302802d15662a1c74785590aa615342ab8aab0cd6312c60d8b95179e04ac23840338012183c0038003001609bc01680310aa60e2c1c7800f00de07a433e400b80d200b401880091d1e15642a9838b0a9a155c01980391d82002c026814d1b0602640f780191f09002e001803b1896306c5d98c57006e002a01dc003007601fc1e98ba88077000c2ac85530a9a155c01d8cc71742122c1ea8135127605045df403b8b920f4c5d38b9f00c2041a01cc031008900ce02280691d1e00cc0a081dd1d4500ce00180331896306c2e48ec11ca62ecc01bc8031b6219c2019c0030b32200c0198db1181619c47608ba68067000c40188011b6237fc6608bbf0ce23b045cd402d80060e3c1c2800700021bdc19286eb1d1e154c2ab802d007200ea016c0330062002400080371d1e1bdc375860f0082017c03480031d823aec03680450d1600b429986130a6e200c0758db10512082a022c7150a0900de03485590aa615342ab8ec1009a05346c181f4806700c4003800900023a3c3078003070a0e3c13782990d861bdc192803315022a4416a8a7280671b0c01d84e71bd212dc3be40318062000437580071d1e0e2c1c78033020a00dc09787a306bd00de01b80088073139c6e6853d02b2149201bc60f00060e4c1c2867b0d060a7414c807714f100ce0188003070a0024747860f07260e2c167806f1d7600cc0a2813d05320a6c53c8195058900ce004800700023a3c37586f707260e2c167806f1d7600b4018803300060e141c984bb0d0e0a7423d828f12f900ce02f800305322aac30b8aaf1216200c2548db1186a2e340428c588063001c004860f00060e4c1c5823704de00c475d82ce806308d411b867b0cca00243078007000609bc00086f7070a3784341804100060e3c1c28007064a00042ac85530a9a155c7608485051e0fc4273803b1b062b6c5708ae315ba2b6456f8a4b094e11e2016c5e70bca31f2007c24d06be091a000c02d1d1e003c018802d04020024307800700061c542ac87130aa615342ab8001198e17a4019803705ee00e430485c11d16170c01d8e53009620046ff81d1080e2fac027805d06a20d640ac8bbf1ce2365a01cc5570ab2000c2a9854d198e00cc10087150e26146c5568b670e12177470f85c10d76306c11c84d1162e14c43358102806f00b400780010aae156400185530a9a331c0198007001200c43078385071e00dc35e851b166240243844037805a003c00085570ab2000c2a9854d198e00cc00485e907b2001c0188201044e1c543898385071e307c30485c11d16170c2ec83251ca6100460c88cd16662cd459888010b0a147436d818906a22c9c6f083c315b60d1c32582e50fe900ce00184f109f213ec60f805117d500060038009005a) (ReplayFast.packedGroup 6 0x1b4221ec6a10e110f76174836f0f310f6e2b68765107a1144691422d8ad60f241168dbd1fc90dee1c4818e80171d943f5883d1b163b4c2c9400591562224450857d06f6158c1ee83db180a1fb42c9870f036e1e5c421843d0ed61ebc2d685ab000a16942cf85a9073e0efc1eb85971fca04d445287dd0e3a3b4c41d830508a2002a21ec37b1142158c0db83dd07b61c3c2be854488771b5c3698290886709ec16b437b86f622821ecc58b053207a21bdc86506f622921eac3e705310dee1bd88aa872318c4128437b86f60e440f5843b07b10e461bd839107aa06e443543d58afa158438683dd07b61e2c425886b07920f521c8c3910afa158438683dd07b622b40dc83c90f4e1e2c3f5884b0ede164c391843d1a490e46278857d0ac21c341bd83dd0b4a16a41ed83d90866215c0f5886b111206e41e483a10f16212c3b783910e4634944168491195510ce254889287b3149c44482510c6621ba1bdc8651156228445284490ac20f741ed870f0afa0a341bd84e30cca16443f587c90866215c435888905b20b6c43c8873079e00a46c88893111e03d41ec44498ac21c3c0f5843310d510f624888d28877224c2548856886b0ee4013443387ba0f6c0dc857f0519109e266819f02e23992085c10f021600aa209c39503e5101e3ca84911a49100622e829087ab0f541fdc4fd1b390fc61748ed887b30f641ed84a509310f560dc83dd07b615143b981d887a70e846534391877a16ac2d2884b0ede1ebc6ce81d91e26329a1c5c0951bc90dfe2c5843286db07347d5818486ab0ae40f44353867e26ca1a8c4a914350d2e13a838105de0a746a28d76848f35646aa824681f30cfc2a080f8868f0ce4107cd87041d0d0e1088e3a86830f2c3f8433f878e12a419dc66b10550ce62af823e86370934736430782260b32181c6c706690a2634f8c0d0a921554242866e841b094c106401d803a0a22135c01d04d5099600e82648077007401d40d5803a03520bfc01d02fd0c0600e901285cf00747f542e5803a3ee2170c01d1ced0b7600e86ae85af007479842c5803a3e9a095c01d02550b0e00e8dee8573007473841ef803a07ba159c01d1b890ac600e872a83cf00740f342af803a377a154c01d1bcd0a6600e8c06852f007463b4295803a364a066c01d01990a4600e85c08057007401541338c8e3a5200ec86d02660a0400e428f8ac218f2145cd551ab216240ec850f1b390a26357826b8ae2364c6af42699e723342132c117022a00ac798858084c318cc136803f04cd097e02c80a50e59096e17787a484ab1b54178835e849b006c00b81b0841b00fc65f4205877e15f47c9413d873604f2095c37102550116001804484070e1c1aa40618b160182012c01b004904161c481048403196470d41ff875a3dea0f7cde31b5d02b60dd80ac83cf0f2c6f8413d86d20d0a09dc3a51acd04de1d8884082570f2c79e41219f6a23da08fc3871cb904661cd8340820b0e4c1c8410385e21a7a074cfad0f59032e2b08992805309d47d2402788921642011c0df1d6500760148871040607fc00e8fe3053e35441cc83b3110e21f405a886300460b641dd80cb01be009c45181b7016a08040ff870d1b161d943b588450fba0bf418186d105520aac09e8cba8197218c0ff886110be0484081885a8047218c0ff88c9118e048408188c0803b00a4438888701d20dfc1db820303fe0a6c05a864704020074011865f020a032c46488c5074215a438e8845116a1cf41eb83670231032e100801d004607fc16c886110ba21641d085690e3a032c422873d07ae0d9c04c8264820b080c0ff824b10c6168445140e98c8e197c074887703fe080c12588a30776218c1cf81b70c8e08040ff870d1a46028c41e884306ce1cec0f38eff10fa0bec18086d105520ab467c40e981d2231416c885c81d3337c101820501d20e5c1d981f481d3000410680cb11920e842b4871d116a211431a873d1af23e22065c2d910c221641d085690c6a1c747c4884506ce384a014c88710e2032c0148367023d032e06581c3005207d2065c2010406218c1d98fe3019619ec16540cb90c60ecc7f1820303fe0a6c0738647079e21a412683a1114500a610181ff0496218c0ff839f0052032c65387af1a3e228a065c39f03fe04dc4578d1f0f5e04141eb402990da0d9c0ff8203049604dc1008023005208147c48fc1012a000406580e902a204ac72481ef0276337c0d684c5053e145c6c0877e81970d9c1d780ca804f00740118029004e3c1c1168563119d04861cf8120849b080465381d70f5e234446a8d5d0ad23ea2125c3b30a25075e0eb8ca6848f3724692422f85c63ec2116c56b1e0d08a62be8838841f0e946c6420d877e0eec465420b87960d92104c6a70d4a16ba081c1f110fa07bc431839f079a040c104820b0d7a22a41df8f8d1fe1082e100820506ba0d9c2cd88a88413158c3d787b30ece35743d58d8b113215e46d685930a563b4c44583df111907de2958dac83df218c451887d1f1e22520f6c3cd1e2d079e1d781e6817b0dbc05e41e7840a07fc19280c70645079639e859a83af1eb46ac8d55032907461b481cf8742386438d41af8ac23b2a0d5cf0d07ad06566928f510f2905be2bd859082af127c0a741498ac21642099c133110d04de1008203079e04ba099c13306ea0dcc1b38137113e)) (q (ReplayFast.packedGroup 6 0x5dc1d981bb00e2102c7168e510b8e0ac41514121876620dc090431187660d4c00480b1062113962e085a4862319bc18843538b76149c29c8009043602c40f9858b084e05dc1aa84e516d60bdc1a98fd50a7e2dac2df45bb83e6162c10d80091dfa16ec0f185cd00e2148428e86d70aae06ec37685c9071a175674b8e4e8b930ecc0dd85c88b9b07cc004842702ee16ec0f183b3037638b42e4c29b0b8f000c77745ab8b5627e22ddc00902ee086c0f9858b03d20ecc0e980b107ed16962be8d9f0b99074e1c481d2843707cc0ad81dd0012109c1d9821b03e616ec29c815b03ba069479d85a48b830efc1b645bb876600240f9815b084e077c0ee8201043707542a5822304360c42272c5c113f10db61e38afa865f3bf4205832f0d6a0a4413c8f00865f086c1d9832b071a3c02188c29b071a3f3c30f4223834a0a6471680b284033bf421381a502b6069c1d981bb02ee0b8471680b30ab2118477a8397061a0c4415182c51e3e1c242728daa82b7034419740b19e3a00260f98009040202c44fc8e6101ce17041e7836d02b6088a2d7c9e906d2275a100c201016116b63408a24893b1524266849c89cb188c3168290844709d41d981bb09c902c605880090a6e088a2d5c58b0b820d561e783548163002405882238b5e15ec50e40b183e615c4262858b0766088c12e8faf06fe1b8427781cd1aee02c443f81e884bb37641d9819f034a0a6471680d10541088e2628c731bb2162c1d981bb0d0e1a141628e8d00c206940ef81dd053238b4068829b0136088c022825d0f3e1c22272c4e5072d0db613a8e6107660db2218c4cd1b9900262d680091cc210c40f985b7005216862d08fa10b5516de2c581e907123e922d6c431001239840f9819f030a14d602484e888630024100c537037607cc2c58573098a08040738dd91cc205cc0da833f867e3eba100cc0904010cfe1f4843a836b06940ee82991c5a33b2004c0090037157c2b08a108013006c6ec81f30b160ecc0dd833f034e067c0d281df03ba0a6471680d1016615640da839705ea16e426285350a3610540048431013514d629a8df90b4b12ec04d433f83e6162c2d281e9079e0edc00d84c50afa14dc28f86bd0e4221443d58339067d16960f9801b0b161694058811d8a6e0dfa058c571098a0ecc0dd8071023a02c42ad871300060004426840b05611696262858b022e045429b826b0dc2147a00dcb6b00350cbe0708298847f132c7ca851e803707cc278823f079e09d400d81a7034a1fec2d2832f1e4916960cf83b30532061406881d50a9602ca00dc4f1047e07cc1e785cd0fd635542c581e90b5a006c07080af84ea0ecc0dd836d1aee0a6c0ea80450a9202bc36d869c815f1494057851e865f09d42e4423f8b9a1fb46ae87eb1aaa15f42d285bb077e3fc411f85b70e4617b419783a10e3a06bc16c85cb0c721a3c45f85088b5b07cc0f1857d057216b413a85c70d7a1b6c36b8f6b0e3d171e266858b00c21494057c539015d16b60f981e3057213342be858b04ca16b42ea80af0a72171c28f45d58a4a171e35e8721078627622d6c4cd0b16171c7f880af0d7a16b22e6c3390c7a2822057ce8f015e35fa2e3c5250b9a14722d6c53900c116ae42381848b4b16b42d280f90b8e2d4a11fc23f0b55173e265869e8b9b149c35e83348b930ecc76d40ab873602aa0ccc0d10331171e3408b588b5f2dac5188a1313ae289425685ae8b8b35546ce8d590b2a06bc7d483d30d1e172c7ab80128b5b2dac5888af7161a16b458545c3895a28222e0c2d9138516fe3f68d5d0b560b644e083a10e361c743508647056a24122d5c2d9135d08fe5b585bf047e28442d589dc8b772dac2dd85bf85b226ea2ddc23f067f282419f89b6847f08fc3f682d91aba1a044e0435386a627ba2dbcb3b15f2116459c45af862a164a2d6c6811b0a08fa2d5c3690b531aa40e745a596562bdc24d8b2c8b43008400b81848417090c105415f82be0b220ccc0e1005500560cc8e5b002903161cd80c48b3f0f2c3b0459987423d9c65345878c8e16067498fa883cb1fb43f98f6703c915ae1d281c88a0b1414287454d8ac2164c6c287428a8b1d9c6a945418cda205c289452f8e26375228cc2111aa1142636787e10a11097e32988110a250016002825e841300141044011800a004200ac0050029145e0028734802700140094513800a1f42287c0050fbd142e0028ee88a1300143e94505800a1cca072c27705ad01fe1e781bd0cbe0ebc13a8de3195a394422680e5055e35a403f4501944e07cc47781f5145215844f983a105b226f450b857b09520a3c3f587f31aaa1cf428082db134d14061e782eb13a228ac1df882b07ae1c84332836706d21af44c787f113c513f6500852d143d0bae13a83b3079e06f46f18e511e020abc167807f02e235a4175855714cd13ee07183b105d20dc43088741004a0b8427cc2b91ea513a60738eb2894b18cc6e8449b89361f2c163448f8af6285a07cc4a901f104d600283ab079215842c9882b0fd61fb46ac8d551aba065c6ce90070e3a1a3c2f685cb0c961fda094c63b025204d47df441785d2105a246cd551d8911c6158834a82bf057c23844498ac21122245c561005a04cc271447180e606c2237c2af059d116625184538cd63fa2224c7431b0a111219ec3c90e1e06e46ac8d55067a) (ReplayFast.packedGroup 6 0x26e44e189c1036e15ec22b870f1fd2242422286670cd21fac3f687a70ece357434985971f523b2c0aa864d09aa0f5202dc3bb0abe0c1450e82ad143615f4323805a860b0eec2af857b08b21114518895f0fda1fcc1d087671aba1cf42cb8fe51f523b2c1eb8165016a191c3508305132a37ac4eb440f932e252411889c0867f0d9c19f440d932e31e44a4440b87e2157c22c83f985aa26b2156c955143a06dc1cf870f0afa3fa42c982ad0fd61fb43f986d113161d9c39e85971fca0f5c05a82fb1d7227321f8c2d513450f56388850e876f07ac004433b93de27b42af89b313f20f1c19d4387856a25821bfc92105aa24621b6c57b0a990d4e3768352838309d40e043638fda0cfe6ae833e83db07b40d38fd71e150d0e02083f6867f113c2a2433785ba1c22197c57b06c50706120832f03820e5a197c2f1048611c2188c66f1fed0c3625789fc85eb0a843458279208904e629f875702710a8e4b28d9d13850a6e265829a84b7068412d429b8dba040a12ec76f1ab21d9c6ae87eb204906fe0df8da68493084473a8d70847f26ec29689b484470a842ed829a835309040d48f34843b15f44bd421b8ac2157c58e4201874e0e94523417787f205da0efc3ad03bd078e080806e83bf212c813885083a70e8402441cd86ea12920dac4c50a3601d474641998c3a1a2a0bbc57b08ae128c24c41298ac604a2090c537067d03863f687f30e7a1662058c5cb0025002600481f4815f34b419b8d3280e30c2c384406f8afe3652022c4910b25002600488f5008a07ca024c3bf0fd63a1c3f940458242011400080b100120ecc0dd858b009213142b88dd90a6e31cc2ad80af0c421af40b98faf0a3606940ef8e2d082a0e5c2dc82f48093002447980e10242011400480b11f8a0ecc1d0806f02ee1b6c7858c73034e3c9c0308fe10a9201c401681990c8e127414f804903a905de00480b11f8a0484070804507420efc2be8fe1004e056c0bb406f87420efc2be83b30a4e0cd401680270d7a191c1b3815b02ee3c2c0d38ed906c201bc1c682ef03320a820bbc92d00ba24920adc36911c103860f98009024215f40588fc51266011449884ab0b261fb46ae81b5098a14dc2b88939124e0e9c38d86a109de1c7432383b318e607346bb80e0824301140588f1d024104761b883f0808b002447a81f3008a37642628539001202c47e2858b18e602bc35e8faf00c2146c0ad83d503ba077c205822308c218c412e82dd0c8e19ec6c8870906ce03841df8c75127a250422c892281c324cc49a836d123a128c19d40af8afa3f140578ff110a21eac0568592815f15f44998929126a0f0c6cf8444808b002447a804503e502b63a388e8808b162c29c83b301c2011436d8f0b079a31cc0d380611e4e01c40cc849d015e3dfa022c0e100122394479853901623f14056811d0c62094424f8045077e15f43d687af1aaa357439181331f510116128849f00c20efc2be858b074200240588fc5076606ec1eb83670e121a843cf8ecb107a355439186650d16197435d85b9047e056c0ef80450eb23c6446d411d81c2002447283bf0afa23cc0588fc50d7a1c8442588511aba1eac7d485930c8e127c374868b089a1b5c0bb8fb303be04720bbc58b076607a41c4866f053902b6070853902ee038400488e5077e15f447980b11f8a1af436b8721109621446ae87ab1f52164c323849f0dd21a2c226858b0766078c08e838d0d3a0a8426680ac823b0ecc0dd83971d3209d433b40e18012047478581d301c1047610086db02390806004811d03a71bb437482eb0686236a0dac93712721a0449340e18a7203840ef853901c2056c030858b076608040ea85490a96146c197822281c301842c583b303d2148441180e1071210340cc81d501660b820bbc0610b160ecc0dd81e303ba1484070851f00e2155c265819905ea07541cb82750b41047621385390766078c0ee852101c201c40cc817703a903862a4875a816307cc07380b11cc216dc0ac8535036902c60f9811d00e2398407080b103a600a420a85a10dae3e0a0e9ce6100520f7c2d0411d83e6398407080b101ce0ecc2c581d30092086c08e849d0dd6149210dc58b06fe127428e41d39cc2038405880e7076604742d0811d0b1609d415184310cc2196421d852481c307740f940b183e6078c0588e6102e20872058c1f303ba078c10d84e8801307cc2c580b101ce002421380e3036a382c73083b301c207a41c481d319da0b84124840d07e909260588e610012039c07081f30b16109c07181b503d20e2467682e107660d540e98f0b1c1615cc14d821104b214e4290851d049210ec2aa80790cb2111c24240e1801202c40f9842703c6038410ec0e31cc2039c1d981bb00e238b42e3865f054503860f98009084e02c407181e301ce06d4070821b9c1639841d981bb043a0c3474c843b0a4214e412c40e189d202c618880b101c214e43a940e18162002410d831103e6109c06880e100562dac2c58355070e01c42908f27081d0e1e05883b30012086c18881cd03e6109c06880e100562dac2c583551e1607a41c385a50422087469483b7081a1484207c6bd09ca16aa1dbc1f30b160d54785824903d20edc1c48b6b1dfa00ac7ea809f00f2103c71385bb09ca20ac35e8665104619122ddc5ab03e5169619586f906450d4e382852082ef))) (q (q (ReplayFast.packedGroup 6 0x164c253817793f6152c4c441558db60f2c0dd83b106e200ec1748efd0a3a06a43668291034204ac7908f4b00560c9413d831c81e709ec1c1857103aa14840888294817f1fac2da87f280b708a42728229017e016c0bb857b0a9a0b6c479405b817e016c1148009133626b41dc897d0c6626ac12885270a7212ec18240bf84520024160815480b708a402d855f006e069c05f80f302ee15ec22287f30e7a0de416d88f486f30e7448482db027e1af41b3880b11b505de16d88ea81e7069c00483cf0abe23744d689a306721c3c2be890908ae1fac3f986bd0f921cf40bb84bd0f4e0de409f8367101625f205fc229001223944fc89ef133a0ce405f87ed0f8e03ca114c2290946127c02d8037079e044c78881a5033e07ac785825b08b213344d1445984ea03341258f248453016c01b83cf02263c440d2819f03d63c2c0c4855f08d6149423c82290af616fa114c55f143a08a422c44798abe251c4cd89ad134606dc1cf83b908f21c3c2be8909088a19943f687f3059e1cf4138813f06660df2292c2751b22033479282c90cca35c41138fe913ae04644f4446b8abe27e44ec894f13de0b0423c84450cca1fb46c8876718f226720bbc58b03d2149407a817685bf12f43d342c5842e09ba160c57b0afa2d6a125c095029d016e02d896b0496002446c82db12c5092e02d803712f615f44bc82c112c6092c2a642c192d6092c14083a10afa0494433855f054e24247f485930bda1fb46ae871b0e3a1a3c32686490a161e4416f424b894625c2060c1790aae1482042c54d1325016e0f9803700b627e40608085146103062518a1c810b15fc2af85930a9a1fb43f989ad1aba1cf47d483d30c8e0d9c204895f0b323ff44eb405b8182128c50d808513461d0c1d5883d00b611ac74989de810b00dc06084a31436127c2af8275010a07c406d84090496191c16282c1107a3ea402d42c19ab235547c881950582053c129820d0a7216e2042c08503e111ae01b80c109460f247d6836700b6286c7cf89a281830f2401b857f0abe13c42c9882b1fe601bc3f587ed0fe61af46ac8d5d0e7a3d6c02c85b7018205542e289ab13ce0e7402440c189e2157c2bf8593079220ac7f9806f0fd635647ad805901821fcc39e87ed1aba1f1c20486470b8217142358a1a8b8311ac4f740c18fd635647ad87ed1aba1d9c2f6855f0b82253c44289f713b2062c06045c18fe61cf43f68d5d0fd617144f3895d073e01222dbcd591eb606242bf86b30a3a3eb40aa81b30b6d16fe2af85930a9a1fb46a0895c8b7719d479f45b99aaa35647ad819503123aaa2dbc367027d16ae1e58e20848b0914166424b84ea092a2d2c3cb03760ecc13a80db1aee088c29782b1055e3a6a2d0c1790aaf05cc2aac10d022200aa235c55f08d5152e1b98235012a3df2042c3cb076609d40428ecd049604342a4c0030381151641e87428a6b0e7457a4085879606ec1d9827501b610242978223010914861e582cd177a090414a451f8d1a0c7412540d5879615c46ac8d551f2206541c1827b04820a5406a81d48a3b0dc444d400b875a157c005450f8af62bba274c66b094e20aa272c4ad0159135625189b8899b25541188a1a89971d0c4d144a58d7a3ab224ece8f1fb912664bc874312c5122e6aa82c712e111c635c817d1e8d0f561c683d484b712ac12d4461940e14b4512445992aa31e44d14453935a2d3450e444f8af61112223c55f08b111162af8444865f128c197431d863a171a032c52900c908061cd820088630024280440f84ea054205ec3cb017900ee1e5803a80ab0eb402a41ab873e06aa03ec3bd00f90c662be831888170eb481440fd881e282201bc40b1412102c01b80fd081f129c4fd440b806e12ac07e825b894627f207ec0fd1412096c07e840a876f15841db440b936e17f4509425b81fa096c4b743b78742009a07ec0fd04b600dc251855f095a127c4dc8971143602b416a857f0742268c29c8631143a372c7d48ecb0c8e1a8434586650f2a3d14425836702461c244aa80db07660bd212dc25b08160edc01b440b84b603f401b8a090af614e424f89b71422006c50983a10c6219ac1638f4510960d9c6ae8ecb0d421c244c486db012a09b43c9845487ab02cc01543b7941212a4474437f87760efc58f425b806e128c25680fd04b600241bf425b806e03f40f5825a860b0e84245425b8a72128c24f89b9143625541f886310776048c50e884b0f5e15f47f887230b361af4332836700c21a2c4c5809504de37946b082130216053a10dc743133903f601b805b93da128c4f7403780b613c401b8305043627044e18965077e15f47f48fbf0b261fac3f687f31ab2357439e81d900b21712060c7dd0d1e02e66c58d23018202e4324864d0a09035612d80d4806f016c18280370abe0edc4b7403789e203f47df80370202286a07ec96f01fa25ea1dbca1306db17f450442ab8abe03f622c8970806f0ef42bf85930fd635640ec87f30e7a1fb46ae8fbf01fa06e438683a10e360f4c15587a90d220bf401b433b967e1d0c57243059366016c4f689ef12d6157c0f1c3c503c50ab616a89aa82ab27b44fb854d1339016e19d805b136e2824509801b08a5016e0aa805b132e26e41b689c080b7055419d805b05aa0b640f588dc82ab0cec1db805b80b6102c207405b89e2016c2af894910ea) (ReplayFast.packedGroup 6 0x10ec29c85f2863b00242be83af1412002c6aa8ff1063a03440e086b70fda406450a4587801228342238a168ae314a4295895707be2542287c0a703d6143c2b4c2d5128d143e28782d51342268c22389ac8a1f158c1dd82d50a1e26ac4d189ad058e19ac0ef882b134a129c2abc3df133d150627a87a68a6b1144132450f8afa143a292c6d51eed14861d0853482b71adc79440a7814e23cc4e08a3101f2286a053c15b014e26bc46f89c3023a140429087ed1aba06bc35080d11c7114862b083391b7601944db852b0a0b26ec1a5c3df1369029e16c88e106961fb46ae81af0d42029a1a5c11d0a02019447686b7014f0344053415b82b626c447189e901f2277a0adc15b11be270c1a587eb1aaa098c272c4311c710d2e46f85610c7a26e20e7c57d07720e842b08c751eda073c7a285cb0f5a1ecc31c8d550f563fc431e868f0d8a15020adc34b014e158421882631096214c6ae873d05b2056c46d430f861e008a266c9e5145e1b1c51344778ae2357c2d08f5304d5108e2b6870d07b6028c7c08f0688030f242c481b90e1a1c8c23b884b06fb0a141be437b9ba60fa4200435b992e32542118c8e85170244045802a81af035c715400f801e0d6a11dcd5906f60a2c692823b01ea05fc676802a897f04345de44bd982209ba24dc17f02d1123604a84b5029d05a624283eb08be00aa00ac169002911e61cb82bd06c911ae78d836481d303a41eb4433891a16e21bdc38d06f5105e3b68e0c83fb07ec0fe86d088230eb41d5894687fb15a423b437986e60d021aec9b10d8e26f218ec9df0d8e285a140c3cb046a0dcc1548f9c84e719ac22c82c684930de44fc424787fa27e2026c3ad0099056e1d0871d0e363db432386a1056a056a113ce8508063792063c2111ae20924063861e8413091c3b2413d863a1042053c2d505b22372036ca0f13ea0d7420b89e5086609d45168a2f014e25dc0de83cf1432161403689d31bc60ebc2208e5111e20abc2f7406d814e25dc1e783a10ad209d41dc8369015607443548f450f5a1a8451086651aaa17bc167826311e2045408b8a2700da09ac4ad40a7874215a4140889d1d263ea476586470c92029c4e98441195a23c405a80db045a256a053c3a1054e0da405581d70f5a089c6ac833d027a349405386c504e60822219c41713ca27d450789a908d611e44e9844111e228b4118843288f328b43a18d65015511ae4d4841713ca27d45078977145e28b4222c39d2005105e1ae8417017a264220bc35d145e25dc20b8f9b1321105e4bb835d145e283c4d48a2d0e8620f47d6837313210d764fa8a0f137e28b41d0841706ba279416a89a9145e11144e983af088223c40f5846b12b5111622280aa86bb06f44fa83cd05aa26a424d89d3075e0ba41b880d11d323a5c35882a9052211e41ae449b945e12f4478849b143112f64fa8a2f077607ac4ad8f8d1da1105e4bb89bf082e28ba23cc23d132111ae50c866b058e161422ccf45067e212a222ced50f5910ce0f5895a882f17f450c43ff86d225321fec9b306f317f44f7434b85b223d218ec03906390cce4a789f102da271a18ec6031d1e0b32160c9ad0462257a0a9c15300210a961df8f8d0f2a16643b78ffa852b28a4134ca310b06279a132c5611f5108a61fe83ff0a09084e6dd802d0fda1d9c22841e384f600aa0e0c371082d06a617081d480b70f341d981bd04ea016a068c3af037a0f341b882e90c223d741928e991d2e0c7415480d0834f3eec71240b98172125a0a8c4a303c5046606d836f042235c430f827705c2022411d864281730ffc1fe84bf017103961c68383064d034607282a4817b0dcc11a826104ca05442198f7880b7016c297865d05620abc771405b84ea0f341d981bb1aee0a7422680d103820e5c16481170695014e150829f071a09dc10982d706bd00de045814e80633944157400980b6284c02d89ed0012016c4f6801b142202f44ee83a10afa00dc08c8a0b00a6254c0f5896f00923a4c01885931f521a047fa849f0c8e272c4fd8efd0c621a2c33282af1e8a0d9c4c480951be5014e02d81191416014c4d08037017a27744f68a1107420efc2be870f036e102c0ef83db017e166c7f8872312de0ccc3328f63040d046602d8053134227b400d8a11017a27741d083bf0e1e04644a981eb1e3a25bc4e581b903433a4c05582e31f521eb414286d08233016c4f68a110a6e131402989a1006e02f44ee83bf0afa0f6c6aa8ff10e461af433280bf12de162c7d783070312089c1348119039a272a05fc3db07423a4c19e82851a45014e02d89ed0036284405e89dd074200dc0298a0b017e254c0f584090b0e25ba05fc03704ea016c7c789cb13123bf4742851904720ac2029c05b13da284405e89dd077e00dc02989531e3a10244e5864706d231d2029c05b13da284429b84c5006e09d414080bd00a625bc1e7858b0226081c78882c90cca067c0d28269040a03346b889ca80a7016c4f6801b1422282426880bd13ba0e842be84f100923a4c6dd85931a461c6c24f84a70c8e172c4fd85310c621f64345880f1c621994329820500a502f602d89ed017a002600488e905b6268205ec05b14221b6c01b80bf141602f44a98155139601742968176817b016c01b8f8f139602f44c440bf80b600dc4f6801b14220e842be84c50a6e31cc504896f017e)) (q (ReplayFast.packedGroup 6 0x279c1b88d0b12ba08242cb81650c220ebc156438789a60464294816f050f17f450a411985b215841dd8579076e1edc2d382d506ce064c47a8995135a0a1c4f4811912bd0c7603881530382013c4bd831d12e61adc4bc83870a5625b431882d512c60b6446c896106ea0e2a1c3c3a1005a0b543238961056a258a18ec55d00ca1fb46ae82d512c625e47d48ecb0c8e1a841c3415380e2013c4b583c5110a07042bc84f113ee158418e85270a5214ac30389eb0c6227e42c189d9010e342c35e894f0e42395c18483ad1e12054a18ec3c513ee158418e450b93b2160c4fc44138762104a279c63704dd132e4ee858314250c864f0858314490a8e4d382311451097630e829683830974038804f038225d42af8151142d070612e81c114190a7e1d6857f19c21edc2c88d8702a5097600481c180e2013c190829f13e614040e082a30996285c2bf85fd1052295412e8b7489970a8c2b080dd099613cc32f8eb90c2913ce16a89a689970f146708101142d0a8e5b785fd16ed08362bf83ad0ac2164410682a30fd909761d6825c853f103414f84cb064201c41f885fd07f1134e50d85fd14610a7e78e829f0861132e0388249064112462b0856312b90f462b0855d14450c86038804f07a2013c1908f1d03e111664b6852d12e50c86027832100e1103602781f0864307c44b581f306d60a7e06e83b1072a197c1898e4d01ae0a7c13c8e1d0a7218c4190843b0e110f462808a6b05aa296c2c38a6286d70b544b14363880a07c218ecce1020227ba151c76700290a1e1d78363029108b61de83a10afe06e42b0870d0a5201941db87b70fd61fb40c9818d1aba0dac0d782650f3a1a8c14285fa80270ef41d0857f0ac2052440987b7005a0cd427187ed009201643278d5d00261a8c0d7420d8afe158401685910fd61fb419e8767050e362a0c5c0c30459054e02c8153038d02de2bf8d591aaa3d5c2ca81db0f2a3c1c02b818b0922083200ac3a9200a02dc0e38035002901c603889ae847719541484071809e01c40f8420d806a0012038c04f12ca26cc4e082a3138610344e189b313820a8c2938561076225941de80e3080a134c11f8631137240ac46f8395063a05c44cb807106e21b6c38486a1035e3edc11d883c80e326cc4e082a3080a134c11f89c312ca0ef42b089b92056237c18e83b1072a037425986310ae6149c1d081bb07a226c47498265035e191c350848507c21174106843b00e10a8e1d085610e1a25942bf81b9077a21d40a488130f6e1fac3f680591aaa357413281af0b96270c15184e300921a3c2f686390026142c27f8815051a124c652440d801226f426985831a1626c2202c40503e508ee1e4823a838310140f8404f8382013c4d9433b8fda019213fce9d1e81086610c8fc684bf1fac3f68d551aba098c19d8b3c8383013c0e0827f04bd0d762658a0884ff07ac4a7425f809e097a139c1dd0ea1097e4fc88e501f227ba0e0c1c10af6158c02789f90cd60b1c425884f10a21ce43d5825f001227b44f984a308ae163c60284f3092d097e02781c113ee27e416388510f5615ec29184a713d60f7c0ef89f0841b156413f41c384c627620e0c04f13dd034635b80d082df14a451241698a560f7c50340a78b96097a027c0a7009e26ba099c3df139d029e099804f014e07ac4a54133809e04cc4eb89cb088e2732099c04f026627344eb85630cd63fa425383df139104ce4e689d70af60b1c4ea81df139d035e12c802280bf1d9c6ae8534809f09cc053804f00be07ac4a4405f801226dc4e189bd0ac6070c02f84d31b5a0cd43f6835d0ece10341d781c11381017e35b89c10af208c400589971aaa034413189b0809f029c0f58273129209cc05380d7096e0e7c2b18133009e134c02f87ed0ece270c4e083bf005a11642288996809f0dc41cf85630ade1adc2db805f0fda1d9c6ae81c90b2e02d40b283df065210f40b7810f02d2270c02789c082df10f42b783cd02de099432385470936068c0f4416f8ac62c9419a86bd000e08340a74133a01e05bc269813282df403c2db813380be05bc09987ea8b6f26f41ef852b136916663a8817502c23d32269c9bb0a5226f20b7c5630fda05bc4dc40d7814e035c08e80a704e612dc2b181b7201e16dc02f89b90af616642c9816502b6265c4e189c113761c3c1ed84d303be1e9c24481448b6f403c3f587ed026735546ae813280bf158c02f85910af62c822dac7670b37129c7fc4599a01e165c3b2876b1aaa2114099c9c1138625fc13281450c6604ca2c3c2110045143e5b884a716cd123e2bc848e887b06743a84273814e09cc21e81eb12bd10f6139850f014e28c44ca83750c66031c0a38de48713042c0a78eed03d109ce28780a704e607ac1c48953088e25521c4c95d07760c7606f83a10ac215f41d783131c9a0e3413c85990cca19dc0a284e31e8a18042fc884b0a4e0d9c6ae843d035d09ce2be850f075e029c1cf83890b36161c139831c8b37029c2878389077611620ffc56f03fd116606f839f0afa0ebc1898e4d071a09e42cc866508b205122ccc0df096e197c01184dd0c3a1ba437a828905210e261c48a11088e286a1c4c5630776035c5148a1b0cd6138c18bcfd10a5609de1ef8a0481af037c1d7865f00460c4c75c80d71c9a0e341c4827904ee0a641ec810b0ea21e9412c83170ee2) (q (ReplayFast.packedGroup 6 0x2144c4400d85ee04640128113001a02f431983750b760b141ec803f0a7a01ec384832107e901ee35a86b1020a0abc103403f86ea18cc16284b7091a02540678df304da01ec11b8c9d005611542f1868b0dd60bcc157400d804a07ac17b8119022601fc1e78093001a02041b886f91dba0e341c1803f013a3d8472c4081808202747b08f551e050036049802503d63f0c25b82f70232044c03f83cf037a18c4048808b07b202341b383710df23b740f1838d07060e4c3828097059a1a2c1278d6d0c8e049c195847f08e605947f6846d0ab615dc00686071fa2179463a83bf02dd00362c887eb1aaa02040068a1713be098c50e409785ee046437c867507c2041437682f2811b0bdc08c8025012618c4089807f079e112c04b808d0e12081c76e867307c20aa204bc2f702320094049809107b2022c31881eb096e044c03f83cf0d421ad43588221055e081c25f868b0706187c323853902ca07a42bb809701323f442948e7b12ad02667e181090b2227dc3f68a3b0ece1f540e384d914a5025e04b8fd11cf6256204bc1091591024e04b870305ee046401284b70226053c06c8093013214cc345409985ee046433a8665012e0d9c01284b70226053c06c83d9012604f429e81eb00fe0f3c37680990f1a07a42bb80af0b92027c4c38c95085a034e2108d3a815f14f450080af0c0e28ac51d8f44815f3254253850f16aa17c4527409985ee046401284b7012e1be41b38113029e03641ec8093027a14f405a81eb1f8601fc1e782c9071a0e0c424832b02ca11b40f48577013217242c889870fda32543b384a7038a28d204cc53d1402179c64a84a71579025e17b8119004a024c25b8113029e036427582f7023200941e7807f022612dc0f58097011a081c33282c9029e03641ec80930a7a000405a8fc30e121af43ed81e90aee21241948165030206fc1cc86150b221fac3f68d550ece121c0e58a38812f0bdc08c8025096e044c0a780d90f6a024e25b8113029e03641ec81eb00fe0f3c318807b01260dc438284551092120c79c868b059236d41c683830bed024e089807b0c6212dc0a780d907b207ac03f83cf011a081c16486750ce635b442482e706520bb47f68f9508a902364248e7480f718c425b86b50d620abc37b82cd0d163f6422a402585ee046404b863306ea01ec00081f501c6009404c823704b2099a012c0e306ea0f3c0de8df304de09b411c8237004a1ac418f85c480f70bdc08c809706ea18cc05e84b301a601ec046809303ea0cfc28080250d421ad435882af0d16191c14b85bb047203d408a8dd705ca02d408f843f015d047e3038fd10a5209946c28208815f15e40848153027233a4057892e8213158439b8e02804b009427c8fcc81a70dd431983cf037a3df46f9852304de08dc001821703ea0ec42138f531d3a3f343588108813f326c64585031921025e0fa83b105ee046403f80970c521874381867f0dea047c734409785ee04640fa84fb067e038c09b87050df21bb404b82f702320cfc280857909f6032c30a859101a614d204bc3cf013e3bac04b8f1503d201a4166854f07c239ac15740d385ee04640718573076201fc0ea80d308f623ec08b85c70602196c00182bf0d1507561d881d5190a05c415c413785ee04640fa84fb026e038c03f827f067e14042bc83cf019618542c885f90a6b14d43f5413781c601fc13f8573067e0f3c04f8eeb1dba16dc25981e9071a0b342a881370cf612122fccf5301c617e404d8137071a0bb474e82cf048a19cc1578ebf05ce1ad429e87088bf312cc341853d059e32141c68136857f0f3c0de8115022e0afc53044fb85d20f3c0de83b109f61b3409545f79ec20caa01fc03f1ccd10fe372843f0c190f6608983cf1e2206940cf83d906a305fc1a842c5811e0b122fac3211cd20e341768ebf059d17ce16682c90bf2041213fc3b1022a045c170827e8ba30e341c185d08bd70e341c18f5c8bd332bc19445d18ba239a2040cce9010234dc6a18503134d179e30385e5945625642b180568bc7120c24645dd92a227ac2f88a068b9b266c13189ac8387070c4fc45c98a5214ac4ff45c7822a045c7e6830106ea08822e2cda1021100c61e781bd04ea378c1d780310bdd0d761ae8a1a858716ec1d8821905920b3c3398e1f0d720b0a2e1c5910b831fb42c3c7670b0d16e64a98eff1421078e0f18f24815b02b42dc85c28b7f09f416742458cea09122dcc4a9015914d66aa853484330e3410c81048b6f01a43aa8f251e66187a2c7c3e1055d161e4a2898918f225f21d4c3a90ac6071a2acc0e303e914e674e8f5e8a6b241c13189108a4708e4313826c82bf0e340af446988be0f62213c117022a0f3c0de826f04da0aec10b8a60871736d418342a3941a0a8c4ac43878082053a1a8c27b19d90cfe1e7842701c60ae47a983d8864316cc2d886de863b05a450942ad940e160c4ed420991da288c1478a1483b31fac3f68d59031e1d9c0ec8e11114e257c5188191031a00420e0c32112e5054e1a888f28233054c0e08071009e0c741c381191a1607c208cc1c100e2054c18e804f070e0ab408c852b0a4e15842bc838b034e0cfc4f489db129a372c104863107be3ea47f2825108d2132a19fc3af0742160c706819312be1dbc19f807c871701c40e08153063a0fe42c182d513350ab635b8a310b06) (ReplayFast.packedGroup 6 0x7ca057c99f13b602fc4a840a981323bf400a852705ee0464006896308b225cc4bd896b075618c4259857d077e09444b884a911b200dc4a1840b03be04fc7f8814506ce1af433289611d061a2c3d8823a81330f4400a82f7023200344bc89f7144614b45028a1b2056033c4794015801a0d8c17b800d002a29bc1e88465013203b40548a2513f228ac11689ac81531c342c887ed1aba1fac6ac82f702320f246d28f5b0d7a062428e808b074209940d780490b96278c04fc1b90b221fac6ac87ed0792138c6d28d251eb607e431c85ed0d7e13fc289828d092602a422d409987a20bdc08c800d002a29bc2c887eb12f228c404c80d8802b0f4417b8119001a13c400a815501b21c3407681b90afe01ec2c887b70fda357404f89f9135a27a429080af076d027e2bf85910fda357403d87eb03721c3427880ef074209940d7804903f2027a077c99d13b20eac19e82850e3903b64b1897b12d60eac01683bf05b6191c27188d912c2199425b814281b325e44d589f71462279c1ce80491b7500561e880d9082203b42bf85910fda1d9c6ae871d002a257c22889ac802b0f442bf85910fd635643f681b908221c341e480151eb634940fc899d13e2253c02c820c81db10444b1897b0426250a06cc97913ee005451840cf83e200de03c841301ba0b840888036819726ac1d4895c816b124451889f9114e257c1de829e815f0994198837c802b0f442bf85910fd635647ad8d2500b20f243f687671476009c02483671f5a25344f08881002a266a04fc5cb066a138c2f6868f0c72142204cc3cb05d2177a04bc00909962832045c50b13e5021600681f0810327744cd874313cd01fe24c896e80f70ef41e089d8806f12d401b407984f6043422f80cf0165010e781809c807f03641c3402585d216ac0018324801b003417b811900620202006c04306ea0dc4006803f0036002417b81190d6e0f3c012811303d6024c2bc811f013209ec24f80790ea207a42a7809f00f603c40f1814f0116096c07e407b82fa087c47c407984f607ac089837506e21adc1e7824d03c203c41c4814f09920c6c1f2809e8087003401f82f702321adc02181131fbe38940fa4043801a00fc00d800905ee046435b83cf008607ac049857900f60ba401d843d0e8201e428e825503d2106435e855100fe00ac13d84bf0166199415780ef028e04dc09386291a4e164412d852b13f501fe23885eb08dd01e603d82e905ee04643a080bd001a10f401f804303d6024c2bc801b0d6e0f3c0de8079005609ec25f82c906b219fc3418dd10a4e14ec73685910002053c3f685ab016a1d9c1cc81c912a601fc4a3407988e217ac16482cf06b201e203dc03f001a010c0f5809300121adc03d832d0c6602140e6832107e612e404a8f7d1ada1152042c57900361adc293853b0b223f2c3f587ed02ca35543b385cd038616e42cb807f84b60d344ae407b807e003402181eb012615e400d82f702321adc1e7811f0706174404b4043801a06fc01f80090a0215e400d80ad03ea02342c9804304bd009600485010af202b40124079996e0aba01fc2f7023200342b786b7079e06f401f837106ea01e408983eb00f61d440f481e30a9e154c122870509de0fa41858ef5020a1bb47ba407b837a0f3c35b837506e2044c04284b710923cb41c988f91a9a053c0f084751b1101e601f800d05ee046435b80790ab20ae4382859880f300fc00682f702320f3c03c81e903ea153c3828d4a80f30bdc08c800d0d6e00fc1b88375079e3cb40fa817b109223e201fc2f70232003435b80cb065a01ec03f8113007e000409e80ed0ea202bc044823700f103b608985bb0c6602f435b83cf02be03b41648073036213240ba84b7037a0ca4129814f03c23bda076c6b7070608641938f751a9a03b203fc2f70232003435b80cb065a01fc06582f7023200341e781bd03ea0ec472082c3071a3942076c48104d9032e17b8119001a1adc1e781990226021425b83eb01da07141f4884907be39d409e82cf1dba0abc1768f750196261c253898a81971af4374898701963254553852b12122b2a0e2c00d0d6e139c76141bf9a1607d20ccc6b703ea05ec76141578ac6157c4a941099ed21fb2076c11305d210f43a080af86a200aa042c3eb07b1010e0068e2501da0024280857900361adc17b8119079e3f7c0218fcd177a11f4046407f84e60ae203dc6b7079e06f42c5853707be166400082b908d236fa006c2f7023201fc018800d0012123c08482070cca19d403d80af00360dd404286bd026e07ac09c8092810b18cc384853d012a021209bc009091e04dc0934139949200242c880651fa2282c4ab8231134904de3f587ed1aaa3574243835d0946284a093c5930fd63554243808d811a26b208fcf251dba026400f81568213003417b811900fe02bc1ba81130b7601ec3378e74815f01fc0f5800d05ee0464004807f0062006c24786150b85027e13e86630dda39ac1578199020902662e08592812f006c004848f05ee04641e785f50e12149c2e1409380120a8a048c077029d01fe17b8119079e06f403f809104ea146432b81ee8123003400482f7023214042bc807f017a02b400d85930fd635540e185cd011a098c16d88e2811b284c2a68a30810b19bc137407f85ee046403f808185d607d203fc8db12fa0b6c4c2402592fa))))) (q (q (q (ReplayFast.packedGroup 6 0x19943f6894d05a2161a052c0090bde123c3328201006a27b444281c1129e27e44f789f70946113c22b800b0fda30143e487671aba130405c403582ae074c01a80a50946284c1028a10814b28741028a1a806b002424785931fd21fac3f68a131456229c5188a1d0f921d9c6ae8457065e07240e3871d0fba125c052803502ce192432686a50451074e0ab895f03b63fa2083c10703b107364f6899d129e08c44fb4123937a26cc4e180af1361041e0ab8009091e02fc2c981db03be041c50989ed06fe28240e68a10820f113c4f78a1d1436048c0ea8106817f1fac3f687f31aaa1cf40f180bf13f2257c0e98a30817f0804163895513de02fc50d41e38fe61cf43f68201136625244e180bf138106660048a17094606620efc4d5136d076e4a984a312a9076608c804f12cd07561cf81b703aa04c43b2883d1eca165a0eac2fb05fa39ea0e9c3bb01f507367c682c68397199410240fb874a1fb47c587f2800b001424980ff01f61e9c28b84ff0d26130a098c3c70e1e04c207bc3a101ed07161d085808327197c011819301be32b20bdc57902f5070600489f2837f15bc24d41a787961efa0ccc0091419064e1878848832316cc14040ad815a01b20a8c3bd02a1006e00d806c82330bdc08c41358b1204d20c7cd7705e906361df830483170eec2d34145894e0512084c3a50aba05b4084417d81da20f2084c57f021216420bdc4ab0a560d32013c57d004d05d62548a6c82b708b40aac31500c9009e1df802682a30f241e28b1280bf158c02f40cf895a033a071c84b0ede1fb4071859081c3038422740b5877202d20a2c3c90e1e158c0db882b0b2601bc3f587ed09260b7c02641438eca1d9c0948ff8816f158c0db85930fda1fcc3b3873d0b2e02dc7f241398ca200b641e80ed005904de02a87ec82570f1c27441299ab2355420341278e1e14ac049411f9f7e0adc7f441018abe054207ec4070b25021605583690f5a02140eb40f78092164a077c3c50202129c03740ed9ab23554071c3fb1eb5021e1cf80ab010e1eb205ac39f05c602d201dc369007501661de857f0b2a076c02c84b10f9a1d3c3ae837681b30b8c1b48344819f083c2c940bf9ece04fa05bc3a30e1e0efc141813e816b0da421140af84c61da405540a98a5627ca04fc4630ae902663f587ed1aaa35741318080812700b4327809e8117129c2c940878afe158c024859302520ef405b81fb06790216747831880ff36747ad81950d7a127203ec2db14f501ee25480f700dd00ee0c9807c802315fc10e400d80220bdc08c8037001a00ec0f883cb04ea06ec28f403b806e00441d782f7023209d400683130012006c5378085034e1024323803b00f6022c14a8c7507421c7441e88431ab235543d585950b2208cc6ce80ee807700244ba896b015225ec1818968806f00340f94025843627b200ac009007628a2008c025002a01fc685801114260b045184011802a009403f8d0b012600dc2958527001a02640dc837105d20bdc08c83cb0036002453784d10e1e0f240c781d90eca20f42c980af08221c741158631010e1af472b8d9d0612064427b818d109621443cb81f908ce00444a940af942226ac63c895c806f003400a802500fe342c04c801b05ee134401b80b4813325bc4bc89630462250a03fc015001200340578527013214ac03f8295012e022c15680bf135a27a420b8742817f18c412885830946277a03fc07f12f63bc44b44099801225d45068a2b145202644f940af802a006c004800d14de00dc2c8897b1456110c4f4403b8012123c50689a70892285a012c0150012003417b802512f627e451589ad144a08b4518402585ee046400a8009001a2dac01b8607007606ec1d88fd1015e0f2c17483710d9a04ac3088311004902be00480a9012e036404cc9a7088a278a01dc00d002a00245b5803701520bdc08c860714de00ec1e582e906e2063c04987eb027100ee00480a9012e03644ac89a70316278a01bc2f702320054004800d14de16443f587ed1aaa357403f83c90f6e36740c486bd0a3a022c04081d30529005600a8465006e026401d831d145500ee00a80370d6e003417b8119080a026405f83df019602bc17483e900761b547ba40af811602bc29580ce819725d4295896c817f149c17b8119001a25e451482950a560dc40768a048133003417b8119006e1014248856f002a149c77e815b07be05941f4803b013225ec518895f143a281c2bf80e281331314248857d0132032c05f80fc80770abc17483710076079c14b810d820a330a05fc4110afa02bc0868593094e25544ef80bf134504363f6804900aa253207ec94f13d627bc071c0550b35032e2488a1b140a16d40654099892225e44b6894312e201342cd4037802a0bdc08c800d013203bc07180fd006e172427e40fd802a026430385010a52269416d88ec81df05bc51540e385ee046400a80990c0e00340548fd101c60f7430a40ed8c6212cc38486d50566163c34540e38152033c06cc5290381033e4ac89a7017e278a054c9730a5225d204cc015001a0bdc08c8085019e118404c82f7023200540068085019e40441d0841302e2055407180a90afe0f4406c852d13c201242c984a7142903661d0857f133e276c74980490e3a164c323849f05b6239c03c80dd00560fd42e981110d16351c2ff40cf806e) (ReplayFast.packedGroup 6 0x2524071856f1372008c4de83df136a14dc0a240658ac215fc08c80151366008c4de89b900e20f7c29b89b5094e03dc12889b10c6601947db899680e301c44dd868100ba20f4293823f01db04a41c840eb81b62702071c56300e215fc4dd8567028626e2070c9c301b707cc26980db01c217f408c8015139a3e3c50a856f0046285c02a87af054a0922070c0db09a607cc2fe8561023200544aa89cd01ba15cc1d382491b96062c38d871d0d02149c25b80230d42191c50a8a171abe374c2a3817307d211740df843b0369036e0f984d30232158400a89d7143a20a4077876f140e35741ef85ac819715fc07140b985b62662052cdbf0a6e11742ce8f1e8107020c256817481231d9c19d408193562d3450d4037806e238201dc23d0db20d82019c14101d500966d0829c8047003401189d7001a008c4e380150af211940128033005226641ce81eb12ce27542b0812702b604cc4e44033801a076403885fd139900960068023138e00544a58563073e00944ea803312ce160c4e2803b01b60f6c4cc40338046003400a89c7129600944ea8579022600d44cc83db1aaa1bf413186bd138a066c4c04025881a008e01189f702aa27c4012896b13f2160c4ec83a70ac215e400a8465006600ec4ce8127005900ee7cd81928067008c012824712d5008e012800d0af200541cd803300460204048897b0076025e4f4805f132902462b0839b001a005425b857908ca02bc0488097024e024c07687ad107a0f4c7d481af0c8e0bf420080990cca168a04cc9db00be261a049c5610e1a15e40494097815e0054014800d1336017c4be4091802a0034043c96900be2582040c015004600344bc82691326017e0148633046a0dcc608826680470e6c0068579002a017c0aa802312f628944e1803b13d20fe4032c0dd096e197c1878e61076618cc1b984e709da0522011c15509e2019401182871375008e0578561002a008c040818b05aa0f7c295899e810315841cd8579002a11944cb81270695008e00a80dd001a12dc32f8023061e39841d98fa507be08546cd863309da0e3413c84dd031a063c1448e1f0a563dc44ed406592ca25cc1b5800d002a12dc18783df0c66032c0c6405f92f2134c4e0403383e2009600a8025006a07ac25b85790922017c4a789f713de05544f880330a5600b2019c00d002a16443f687671aba3d9c09d83df0bba129c019405f802a124401a857900ca020451889ad02aa28940b4859100be1fb2040c1b7002a00d4089857909e21c3c1df80af010e149c29580810a5227fc7e889a5142a18c41ed82051f1a094424485411fe102062bc8113002a02bc043852b077e1c3c0db8035010202dc04883db040a3e341ef8ff113fa13d424487a68123279c05e8992810f0efc2c884e301f619944c982d113cd020600a89ab01f607dc2ab406592be02bc4a680bd128900d608983cf096e17bc13a80df0046064c207867501220b22012c1eb002a00944a789f702aa27c405f81f7005900960f58025006a15a41fc82d51356081433589a2806b00544a481e300ca07dc2824025801a005425b84f1061e18cc24884dd0cca00944d989f9078e138c2958fd3005b0f7c4f54025892200542bc8025077600b44af8a3102aa03ec51281690b2100b6248801509e2138c295802d040a09dc7e8402d8ae20052012c9c3129208144e04015817200544fc80350afe0024515800d13ae0e6c01d89e9142600944d68a3102f6281c2a58994804b00d42bf8009145600344eb839b007627a450985a51462257c0708a1c802b003400a89c7038227b401a89f7074e009400a89f7006a07042c189d913da02e42bf86b30b4a002c4a740158172003401a857f0012006c00a89cb141a025c1cd80db0fd616442958176802b006c05c800d006a002400a89d113aa160c1d089c5005a036c2a28998802b006c05c8009010228a400a80350012021c4ac85a50812278c32381c4810f0a9c01a857f0012021c080800a81030e6c00d80b9006a15fc2c1802d014a0264040817d0b21036e0768fad06ce009a052c39b006a036c12d84a30a96262a016c01b017200d405285a5081209a4323802d1f51040635989e281b7160c2af83c90e1e15fc0dc85931fe61fac6ac80ed0b2a009c27f8367051a3eb422b89de817300d408080350172091a012c99d0272009205cc035017200d40a88009020e17f450b803502a2041c2fe800d139a006c01a8151020e0b54006839b023e062c25580ed0f5a20f4653836701b6267c4be8631012a12f206dc5270036029401a80db0766127c269825b0e3a1c6c31886470d4205260c78708820f006c01a8009137a1c3c2bf81b903be26e42c98ff308ae1fac3d38d5909fe1652080ca131386040450e40b986da26da052ccff006b02944bd80a501722594006896712d600244ba896f006a02bc4b485a512c625e40bd896d0a96258205cc0a512f602944b782ab12d502960f58034811b27c40aa89f6806b07c40ab800d020e00d44e3894b139602344cc823113a9023600685ef139a19944eb84a31fd100d605281130402073400482a30af2055c05c8035036e02340cc8a1314122684508870f077e12241ed8f8d01f61c843d384f5029102360468593016e0efc07d89aa833306642518a1d015e277c05e898a817300244a9895912aa257c0e9844f015e)) (q (ReplayFast.packedGroup 6 0x268a00dc7eb1aaa070c00cc0370026002c00c801b0092158402284a900d625c405e807c808b0efc0058ff31056011435e866506f1012600982db1355006e009801b005b12a44f7401b803226744428013024a006c28089f7074e158401b857d00160a9c2c981350fda25ac6ae8f0b0e361a0408b81150d4209ac4f8401b8026006c25684af13da00b4032401b803227dc01b801300160a9c442899d026a25ac05e89848033002c1e580370afa004c09282750052016c00d80ad0b261fac7c8801912d5011616d897c806f004c005803713f200a4022403793f2284c2af80130012123c25685930fe61cf401b897b001a275c00580ab13d2016c022c2db135900de035801280330efc0058275076604940dd83cb010620ac3328f991afe00dc7178241048600643ac8223086d00de13a83cb0a5e35fc121854905620a72009c037002601142b081eb12f101160058037009e004c00a806f0ae6003406e84b703d6259c4ba8979008a1a8435489731abe11dc2d0814f01122582022c1eb12ce0744043401380de013c0308037001a0054005801300520f7c0d980450ac227545148537010a0232022c037001a01bc0058015005206cc00983df00c215f402c805d009201142c984a71391017602c8037001a01bc0058015005206cc00983df037201841df804f0afa1c3c02e8099094e3fcc7f48fbf0b26124c07f87eb0fda1e9c6ac8d5d0d263d6c38e80b10e3501760058037002a00340464059801600dc00a800d00c201bc01481b303720efc3878a1b134627344c5805f0342277a009c06100de0efc027857d006e005400680dd001600a40d9805913aa26644e780130a5a26044e4848d012a03d47de8c1106ce13ca02cc037002a1194030804f00de002c00683d1005206cc02c84b7008a023402e805f0c6627840c686810a4e024c41e405d931a01743408527201a03b441e409382520942046c99300be279a022c3bf0afa0da40248f45008a3ef202cc3d10afa003400582a7143628544e6805d0d0214b441e88431d2635643d580590b2501be02780610afa00dc00a80dd001627dc4f9856103d625ac1e4808d07be14dc4f589ef094e01bc2c9882b096e03d43f58665092a053c06a8433059a095c4ec8e8f1eae34c2046c561001a271c2be89f10d0220f44218d591aaa1eac07e89ee80e302240a74065801a02344e34061806e003400a80dd001601e44eb804f145628c425b80610d421aa4512826b0222053c044899480c300dc518856113f2002c00689d7002a074404b404f804600de47a88e511e6013c477800911d600dc29b83df11ce129c128863311b500de2b088f5006e002c476805d0d021aa42938fe1107a07443188d591aaa238c128840700c1013e47a88e5006e002c05788e3009e018646c80bd11b5013e47988e50ac223d403088dd009e23b427880370736032c6ae874311d203ac049406191ca23d401b80af11c6002c030805b11b1018647a8037015e238c0058f9b11b5013e47a8037015e238c1df839b001615742948027066a138c1b386bd0cca0d0446d400b80e2002c4de8009138615f44dc8065009e26cc05f894900c2265c05b84a7136a02941ef89ba814b002c05f894900ca03840274061801601c44de800900c202fc4d989c301c602944e040e38016019402780bf129226ec070cf8f138102fe03281eb00c3002c03889b309ca0182038c0650046002c0278071129226e446f8563017e18f2038c065004613c4005804f00e2270c4dc88df1366048c254839b079a27042b0828f12123fa43f68e39120a1af43328d5d076618cc1b9871d04a2191c29d80530d16039c25d4071801626ec032804f001605544e040618016237a02bc11912b9002e03880f701c601c4032804f00ae002c07c806101c202942b482050cd60fc2052c065009e008c2b0857d017e164c24f82f7037a037c32f830f0a8e374c226845d0c661a2c3328677040a1804052895881c323ac08088d680c303e42b080710afa038c032804f00ae02fc2c9849f1b76149c00582f70306038407780d701be197c1878635012a3e1c24681dd0d161154087810b1b6a01843d28381031d03e6032804f00e2038c00580f912ba158c1ef8a1b0256281207cc0f900e20194027810710961d9c08cc5671445041e1638a1a81f3038c4ae40e181c6019402780e111ae0244476400b801603e2080c66b0409015e17b89ef11ca253c16380150ac6212c095876713d63e5c1ef833280170e9c2b083c70afa005447488d711ca002c0db81d50262015c17f81aa81f3005447940e380e2038c07bc0f905b227ba071c06503d6038a077c3f1058e0b5442582931349038e071856100e2019402780e102aa03bc47588ed07be04ac47340ef80e22394475844711d103ae1ef8fda81c7019407181eb01c310c407040e3804623ca070c8dd05aa239206dc43108a501c64fc80db00ca013c518807112be3e3c512856f077603ec0708a2b02d236b2070c065009e0e9c17b84c500aa14dc3d78c730b5e0f5a06dc07100ca033c02740918122159a067c0db002a00244af8a1311ea123c06740db8ac6157c526407180ca27e416c81eb11e90196032896503e60194038811901b625e42b0801512e204ac1ef896c81b7259c4b989790d02122c41e407192f601960f980db01c203ac2bf801500ca) (q (ReplayFast.packedGroup 6 0x2b604b806101623e3c05640fd877e022a07dc1eb010d03e607b841f193103de07780d30852107464940d3885a10ac06940f58a8e0052077c35b192a10bc2128d3881db0efc75740eb801a0132071c0190ab503861c780030645036e16a80be81af0ec41ca4013802601ec16a806e81ab05fc00a4005800a1332067c0051695032e0028976818b00144d440bf800a26fa05cc005168d02de0028b68816b001451040b1800a2d72057c00513e902b60028b5e815300145a840a5800a2cda04cc00513a5025e0028b2e8127001444e4091800a289a046c00513c9022e0028a2e810f00144ad4085800a28b2041c005140502060028ae680ff0014578407d800a264203dc005151101be0028a7e80db001452e4065800a2b32030c0051489017e0028a5680bb001451f405b800a294202cc005159d015e0028a3680ab001455b4051800a2d5a027c005157d013600288f0809700145874049800a2862022c00516c100de0028b6c805b00145914027800a2bca011c65d1f45006e1578105059d0066389871505210056002806c8027001455440118daa040a006c0050881002e36d8eb0800b00340024009852e0a44314868a800b00dc005801b0226005425b8023000a274401f83d8800b00440048019000a004c013857d002a149c1ef856f0016158c01684c5009a212c3b787af0fda164c03f8045094e25b426b89db015627aa022c00b12e2135c4ef80ab13dd00b62be801507be008c1d285631402285c25385930fda1fcc7b3873d027e02a2013c009000a005400c801307be00542b780230ac6281c5158055143a1fb42bd808a8027002400a8019000a3e3c5128a150afa004c06b89ff134a129c05b89f08027002400c80051f1e28942be800b002a004450a80230e1a158c0db8013083627c41df82051f1a3fc407d85310cd2164c01387d70912269477283db016a1b3c34987a6800b00640048011002a008c1d28563036e049400582a7146228a42be8a1b005a1344022856b1f2e05ac0b383df07d628141ec84a712f2164c00287ea808b28c42be856300161d9c0a187af12f2135c4f380ab13ed00b60058015004628a450d8a310afa004c51180570a5a050c502897907c60f62013c03503e100660088009009e0e9c2b080150a4e004c005895f0afa008c4ac895500321c6c34086a112ae0f7c2b784c512a2357c02884a70096164c1ec87eb128635646aa8195094a367200cc01312be15f4005883d108621143d5873d0b2604a44a1894f09ae0162004c011003215f400480270ac600b402280490a02016c2b783df00aa1fb4147830d0b25016e02484311f1e016a024cf8f0a56012402d83df133e2d344fe405b934a2d3450a40498a5601241ef805b051e27f202dc3a50fda1fcc7b3873d027e27aa024c4f10b9218c473c81cb0c0d01160138011003200240168f8f0afa0114280856311da15bc1ef805511ce166c475404589e23f6c1ef88ec805b23cc0168431010100b62788316804f002400c8011009e0e9c024802d0862140401380010ac215f4293801312a214b425789570b2601142b784c50fda250c6ae81bd0b161c6c6df86a108ba014409040278a4e18c400989550952009a016c0130ae1002600c80110a4e0024280852b005a016c02e834713f618c44f680ad04a1017600c80110a4e0024280852b005a016c7ed8631015a0944472405b94220d1c479402d8026235c4ae895312a212b4318802784a2253a00cc011003200b447a80db02d205ba008c0370022009c02e857d0ac616443f687670ace357400a805b1ece008c2f889f103fe27ca02ec011004e15f402f83c30026257402e894e80bf15f40098a4314820efc02ec3ff076d009e008802d074a158c4f48a1d0af627e42d78434802300dc008857d004e158c2c8800b054e04942be81b70ac60e943f587ed0ece15ac2b38f9702d6059c002805d0046135c4f981e5145101764b581e512f100166aa8d590e1e0f246928f5b0f2a36740fe8004804f00440098491004d006e00981f0802300dc016801b002a15bc2b1800b1462008c51584d7002204dc2c8401b805a00dc005801b144a28ac08484d712f5016e4fb89e706d217c202cc01307fe04fa027c01312b9009e013894e8093004c46b4027877e0e6c009800b066a009c27186bd06ce25143328340806f004c0fa402d8026257a00dc0911449006606780138016004c0068019138e006c01480b8803700dc006801913aa15844e38013024a002c00489cb0a0212b416d8fe91212266433286c713023e644e24019806e004c0058019003600b42b080490052013c254800b054e277c4488369039d013e2be859305b61fcc062899a809300dc00d802d0ac20e6c00c8013024a002428080af02aa27844ee84ad06723fa43f686651aba260c38e86330c8e0944752868a805b004c0928153003600dc2be801913ce02ac3d68d550dfa1af40098125015e0e6c1b48f450cca1ecc3d58d590a02002417183bf0e1e002c2c9853f0a860f4429386d1098a0f7c1388a1b032e25e41e7858b1f5e146c74782d28037004c01689f7074e158401b857d0026049400585930fda357438d86810d42006c2188501001201142b981bb13e225ac1ef8d5f0b1600040b981791b7e0d5422f8298808b15842be85930fd61c3c00582a703720f2403d81fd026a) (ReplayFast.packedGroup 6 0x18cc03d86eb058a00d43708141012a094c0f4807300bd01ee0a581470dd600d203bc05306de0ba4283806f033a18cc162810b06de18cc16281811d6e01dc0bf83f680ef3adc1b78633058a030c1fa40738a66151c6f4406f83d6014a034c3d70f5a01866aa808b00920b1c05f405381d602640578085016a01347c78015010e0b6c0628029809a02bc014805280bf0dbc194404f80da013c02c85fd00f501763158df280b7028406340579f1e0262029c2d9017d011e2c283bf0f5a1ebc6aa87671aba1bf439186c10bda199c3ee8d230176029a022c65f00290086150827906e60aa4010403f855e167a002c09b000900de2598014806702e4022400b8796002a018c5bd0321009e1c280e0804b0f240744021879a014a00fc0191c9d006e2b2856d00b500160a7804c8007144428a8d8080030f3c08980011e2206940cf8015096e05fc1c383d8800303bc1e78113000207a42bb81eb0006006c1b387050e0600940a380351ada04f4183812f008e36d41c6838304ea0014010801f06ea04241ef8180804b006c3818367000602141e78113000207a42bb81eb029e00940188375012e00fc18386650cf601a42a3856d039a033c7a28f07006e009a012c367079e044c0f4857703d6001200dc003004a006c017c0af011a0da404c401b879e044c00081e9000601f40178237004a153c6b68057028e023c2dd807700660254041805d0c66017c00d86b11cea081c33d80f480bf0c8473e405d8dee0174069806f004619ec2a3805f0092031465984a10149017637586f70aa2153c7ca82f307a9015e31985bb029e09bc01a80470bc21bdc375801b05e639ac0668224804b00bc03e82370c6600046b68003010a0f3c08981e90aee15442a781eb00ae199433982bd0cf6009400282c500ba017c2d98f9500c200d622a803480c3051c04a854707e5017e31985bb0dbe034c3848eb71be6025470a405d858a3a7417680b301a6051c6f9400580ba02bc045800501d9009631981130b7602141e781e90aee154c0f581bd0d420b7402f8397004a1a6404b80d300d21ad407f8e7a80bf1a841cc80691cf6059407f810f063e09ba02bc6330b76153c6c882cf0d160e3413e805f05ba175c00d86630d62015c0c1816280bf18cc3458647059e0e346c880970b7615dc2a7806f19fa1a7c02b86bd030e059408d806101da017a037c2cf04fa16ec004801480d301847a2805e807f02141e78113000207a42a78ed700d23b7433a838d04ea1a2c3238ce700ae058c0b2811b01f500be1e78113000207a4183867f0cf600bc0a380f4805f09b403e40038002044c1e78003025e02a41c686ed1c91000e05e83cf0226000412082431ada000c01786d50dd6006c00a803f07c2020c04e806e805f0f3c0898001048207a42a781eb0a3a00bc0c18e5f002a015e03c803f005500be000851d079e044c1218d6d048202f40f485530a9e07ac0de802f076a005403c803f00560bbc7ba86cd08f20022017c0031b2209d4339867b05ba004400d802f06be1c141f28043006b01bc041402f87020bbc0668d76800718a438182550035000608983cf00060004101802f025a02c416b80f9006a0d647ba83ed003500d60ce81a3060e19ec0df8014805f00040018113079e00bc25f827b0ce619d4164834f06b218c429d8336805f000400183e705ad0006481800303c2044c1e7805700e635b40d88161000200bc7968ee71e4609d430e868b07be339a017c113079e06f42dd80950c6a115427083df07ca03dc071400180ae01cc0d881611ada093400181e102260f3c0de8001059e0e4c01786330d1636046ed402f810601cc7738e6d0b6218740a780d507e50006041805700e606c40b081591ada044c00181e1037a19cc33a82bd1e460b74319802f04a6095c1948073036205840ac824d079e044c0af890300021c247a6832107e500060f084e1000207ac08983cf037a0e5c2ad83b5006a03da017c14f00de00bc2708e4b0ab5015e12683cf0226240c00181e103d606f4183812f072609d402b8083025a027c736814f01e2035431485f3098e3be206ac06f09b63bda04fc6750ce60b7413a8633013e09b41338d4d01ca304204fc18906ea0362033c2970029015e1e7812f04ea0934481800303d6044c02b80c307be03c202bc003079e04bc13a81eb07be015a001c1e103d6044c1e781bd00ce14f406a815f022a051c001807d0e0a3df2001c9030a7a18c403981b102c2391434587051f2a19cc33a8f2309e60b9c001809e81ab019c089819d034614f422580d5029d019e0338075817a01f2033c075031207ac08983cf049a11b408c8067013a03641ba810e823301d4096808300de045e319807c80eb18c408a814708aa35b403a838a822b044c061807c81b30264057808b011a0364048410f8b763adc00d86b10652039476341098df23962083c2db0189040e163804882030ec40d44025889a00941cb40ff810e02640b680b481f3187436c86750486183207bc4630c8216fa077c4b70029034e2dd801a818712e4125409787420eac040405d8402025c1cf805c81730b1c028406f81de03dc06980f91921010e0208042806f030c01b40658b9e0bcc0d6405780ca01bc02b823100a902c603c801481530f2c235402d805a012c1e38044805b0efc1dd802c814b02a405283690171)))) (q (q (ReplayFast.packedGroup 5 0x2e00586d90cea069a005c3cb0022002c16580138bb20412008c6d51f39002e33280850c8e001c00082b1052e025c036805907fa0152003c00d009a18cc008800506e6001c2a58031046a002c09e826701f2176c00940078022011400380ae80171b6c1b9800b046a066c17782610aa90046006804d01de18cc345800f8cca02bc00e808b05f2022c00080cb001e02fc2fe8048801f02140078005003a007c1e580fd07420f5c3d68f9101920e84006804d004a0dc40eb82431e8a199400a86f9001309f41c180dd072a00240a780f3007a06140ae8010803f00141b3807d03363de41ab8798803b000406540178c52187412e82af021a0022002c0af001e022c00e800d009a03bc02480010196005406e8573090a11742fe80bf00fa18cc0028016803b000400e81f0800b01e42b980dd01ae04041ba81710112001200ec045001a01340778015018a0b5432a80dd0ae602fc03e8079002e04040888070802f0234042802f0132005c05a85650b51005e017808d011600040658099045e0244006804d002a01e404283a103ae08e411b801c801f00040f8400584da0b14007400180fa005c00f8001000a1bdc15a8020800b003402680850002007c1ba81eb010e191c02d802080030034026863303d6021c077808500021a2c323901b004d0006006804d0c66007c1ba80050002008c11380808047009c006804d010a07ac0118086804f003402680010066012a00bc01700fa0dd400f4017801a01340778005010a000408b80270f2600d4201868b0c8e07ac00b8086804f01f408b801f04ce0844045800d009a021400081eb010e0084025808100a20b1c011cd5507b50086006804d0002001a00fc00d009a07ac0438085000200b405780bf011602647c681028027041401f400d815e041c03580cb000a021404580af024a023400a8465012600a400680870132012402380aa801f08dc015400580ea02bc002800781b60312002c005000e013400a80d10a4a12dc2b7865f01be0c3c1f5850d06f60dcc16b803a800f049400a81f50cbe01f41d980e700460082002c00500de021c0428057016900160298001005a02140378087075a00141b38069015d0016029800100ba0ba4042806f010e0f340de800f0346077400280070db21b540098e97003d001666a8d17000a05343458647002f348c030883c800b001401b84b707dd001621c8004801f0174029800100be0ba403783cd037a3bec64f800f04aa35b43048ee1002e3d8401385d500e61b8c2f440738dd603bc01a405f879a07b202ec11d00a60dbc31982c500be053425b805d07ed017e02983cd00ee0dbc64f8efb1ada) (ReplayFast.packedGroup 3 0xb3c331800903e1002e00182430bb20064005800d009a0f2c33d84bf0e0a0d3c66f800701de000415d801106a600d42c6804306860a2c14b84cf1b01004600182430df235b414d80668017003402683cb0cf612fc3828003069e0d2412082430c8e03bc00584df005601041f384150069002e006804d010a0594060811b010d000e33d800b0dda000c1e582cb071a002c1b280110df20a6c0094011801a01341668111059600040d68161071a1be434f80128007003402682cd02220f2c165839307060e346bf800b06e20d9c042864700021b6407c8ce70416000c01c8e4707be0e54056808701fa028a001ccdf0005)) (q (ReplayFast.packedGroup 2 0x243238019003600447d4401b801a013404285650036169403f4019810a02bc04580090006090412183cb0c8e00040088fa90e321d0c2b286a1016e0acc14b801385e2019412a4011800220f47d680ca80131c0c004400b8a4a019a004c6f90cf60dc40018243001a01341e580ef000217640058d9100c6) (q (ReplayFast.packedGroup 1 0x3bc0078005001a013407780030d161ba438181a7048200241e58001002a004c00b4009801a013407786f50d15000e00280030486002c04280af0116) (ReplayFast.packedGroup 0 0x180070002013a001c00d009a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32594 : (runProg 6 (evenMask 217) (s32594,get4 s32594 0) p32594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z537 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1471 := (m.upC 28 0 [29, 12] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1488 := (m.upC 28 1 [29, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1492 := (m.upC 28 1 [30, 60] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2504 := (m.upC 48 0 [32, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2907 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3034 := (m.upC 58 1 [59, 50, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4053 := (m.poolC true [11, 14] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4065 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4429 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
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
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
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
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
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
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [12, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [12, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [12] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [60] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  intro h12 h20 h24 h64 h76 h80 h88 h98 h103 h120 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u29 := Z1466
  have u93 := Z1467
  have u34 := (R u98 Z1712 98)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have u96 := (R u128 (R u124 (R u120 Z3308 120) 124) 128)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have good : Claims4 f s32594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3793,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5015 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1786,Z6352,Z1786,Z1786⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z164 u20 20),(R (R Z4073 u12 12) u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1095,(R Z5327 u20 20),Z1095,Z1095⟩,⟨(R u98 Z1968 98),Z6713,(R u98 Z1968 98),(R u98 Z1968 98)⟩,(R u120 Z2872 120)⟩,⟨⟨Z320,(R Z4776 u103 103),Z320,Z320⟩,⟨Z1321,Z5526,Z1321,Z1321⟩,⟨Z2206,Z7515,Z2206,Z2206⟩,(R u128 (R u124 Z3095 124) 128)⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4939 u12 12) u20 20) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u93 Z1485 93),Z5964,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u45 Z2394 45),Z3500⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3842,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R (R Z5037 u12 12) u76 76) u112 112),Z932,Z932⟩,⟨Z1825,Z6408,Z1825,Z1825⟩,(R u120 Z2661 120)⟩,⟨⟨(R Z193 u76 76),(R (R (R Z4103 u12 12) u76 76) u112 112),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R Z1145 u88 88),(R Z5357 u20 20),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2031,Z6893,Z2031,Z2031⟩,Z2946⟩,⟨⟨(R Z351 u103 103),(R Z4818 u103 103),(R Z351 u103 103),(R Z351 u103 103)⟩,⟨Z1353,(R (R Z5565 u103 103) u127 127),Z1353,Z1353⟩,⟨Z2239,Z7548,Z2239,Z2239⟩,(R Z3234 u64 64)⟩,⟨⟨Z554,(R (R Z4957 u12 12) u76 76),Z554,Z554⟩,⟨(R u29 Z1504 29),Z6048,(R u29 Z1504 29),(R u29 Z1504 29)⟩,(R u49 Z2495 49),Z3586⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3875,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z979,(R Z5127 u96 96),Z979,Z979⟩,⟨Z1854,Z6528,Z1854,Z1854⟩,(R u113 Z2719 113)⟩,⟨⟨Z265,Z4374,Z265,Z265⟩,⟨Z1191,(R (R (R Z5395 u20 20) u103 103) u126 126),Z1191,Z1191⟩,⟨(R u45 Z2096 45),Z7087,(R u45 Z2096 45),(R u45 Z2096 45)⟩,Z3012⟩,⟨⟨(R u80 Z384 80),(R (R Z4881 u103 103) u126 126),(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1381,(R Z5664 u103 103),Z1381,Z1381⟩,⟨(R u45 Z2299 45),Z7797,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3352⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R (R Z4977 u12 12) u76 76) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1565 29),Z6120,(R u29 Z1565 29),(R u29 Z1565 29)⟩,(R u113 (R Z2521 u97 97) 113),Z3649⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4042 u126 126),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1031,(R Z5211 u96 96),Z1031,Z1031⟩,⟨(R u109 Z1917 109),Z6640,(R u109 Z1917 109),(R u109 Z1917 109)⟩,Z2779⟩,⟨⟨Z290,(R (R Z4738 u12 12) u76 76),Z290,Z290⟩,⟨(R (R u24 (R Z1226 u20 20) 24) u56 56),(R Z5441 u126 126),(R (R u24 (R Z1226 u20 20) 24) u56 56),(R (R u24 (R Z1226 u20 20) 24) u56 56)⟩,⟨(R u98 Z2173 98),Z7311,(R u98 Z2173 98),(R u98 Z2173 98)⟩,(R u128 (R u124 Z3079 124) 128)⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4921 u12 12) u20 20) u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R (R Z5746 u96 96) u112 112) u127 127),Z1410,Z1410⟩,(R u45 Z2332 45),Z3427⟩,⟨⟨(R u80 Z757 80),(R (R Z4995 u12 12) u76 76),(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u98 Z1750 98),Z6208,(R u98 Z1750 98),(R u98 Z1750 98)⟩,(R u113 (R u98 Z2558 98) 113),Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z904 u20 20),(R (R (R Z5021 u12 12) u76 76) u103 103),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1791,Z6367,Z1791,Z1791⟩,(R u113 Z2616 113)⟩,⟨⟨Z173,(R (R (R Z4079 u12 12) u76 76) u96 96),Z173,Z173⟩,⟨(R u24 Z1107 24),(R (R Z5335 u20 20) u112 112),(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1980,Z6741,Z1980,Z1980⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z325,(R (R Z4788 u20 20) u96 96),Z325,Z325⟩,⟨Z1335,(R Z5532 u96 96),Z1335,Z1335⟩,⟨Z2223,Z7533,Z2223,Z2223⟩,(R u124 Z3102 124)⟩,⟨⟨Z512,(R (R (R Z4943 u12 12) u20 20) u76 76),Z512,Z512⟩,⟨(R u93 Z1490 93),Z5988,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u45 Z2398 45),Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3850,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z953,(R (R (R Z5045 u12 12) u76 76) u126 126),Z953,Z953⟩,⟨Z1835,Z6428,Z1835,Z1835⟩,(R u124 (R u120 Z2665 120) 124)⟩,⟨⟨(R u1 Z207 1),(R (R (R Z4118 u12 12) u76 76) u127 127),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u24 Z1149 24),(R (R (R Z5368 u20 20) u96 96) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z2039,Z6950,Z2039,Z2039⟩,Z2965⟩,⟨⟨(R u24 Z356 24),(R Z4838 u96 96),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1357,Z5592,Z1357,Z1357⟩,⟨Z2243,Z7555,Z2243,Z2243⟩,Z3319⟩,⟨⟨Z558,(R (R (R Z4961 u12 12) u76 76) u112 112),Z558,Z558⟩,⟨(R u29 Z1508 29),Z6072,(R u29 Z1508 29),(R u29 Z1508 29)⟩,(R u49 Z2500 49),Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3881,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z984,Z5158,Z984,Z984⟩,⟨(R u98 Z1858 98),Z6584,(R u98 Z1858 98),(R u98 Z1858 98)⟩,Z2742⟩,⟨⟨Z272,(R Z4414 u126 126),Z272,Z272⟩,⟨(R Z1195 u88 88),(R (R Z5406 u20 20) u126 126),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R u109 Z2116 109),Z7091,(R u109 Z2116 109),(R u109 Z2116 109)⟩,(R Z3020 u60 60)⟩,⟨⟨Z392,(R (R Z4907 u12 12) u76 76),Z392,Z392⟩,⟨Z1388,(R Z5696 u126 126),Z1388,Z1388⟩,⟨(R u109 Z2314 109),Z7835,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3359⟩,⟨⟨(R Z695 u16 16),(R (R Z4981 u12 12) u76 76),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1569 29),Z6144,(R u29 Z1569 29),(R u29 Z1569 29)⟩,(R u49 Z2526 49),Z3680⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4054 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1038 u88 88),Z5225,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1940,Z6660,Z1940,Z1940⟩,Z2804⟩,⟨⟨Z294,(R (R Z4742 u12 12) u76 76),Z294,Z294⟩,⟨(R u93 Z1281 93),Z5464,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2178,Z7370,Z2178,Z2178⟩,(R u128 (R u124 Z3083 124) 128)⟩,⟨⟨Z466,(R (R Z4925 u12 12) u76 76),Z466,Z466⟩,⟨Z1414,(R Z5797 u112 112),Z1414,Z1414⟩,(R u45 Z2337 45),Z3456⟩,⟨⟨Z776,(R (R (R Z5001 u12 12) u76 76) u127 127),Z776,Z776⟩,⟨(R u98 Z1755 98),Z6228,(R u98 Z1755 98),(R u98 Z1755 98)⟩,(R u49 Z2578 49),Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3813,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z920,(R (R (R Z5027 u12 12) u76 76) u126 126),Z920,Z920⟩,⟨(R (R Z1812 u97 97) u103 103),Z6371,(R (R Z1812 u97 97) u103 103),(R (R Z1812 u97 97) u103 103)⟩,(R (R Z2649 u56 56) u60 60)⟩,⟨⟨Z180,(R (R (R Z4089 u12 12) u76 76) u103 103),Z180,Z180⟩,⟨Z1114,(R (R Z5341 u20 20) u96 96),Z1114,Z1114⟩,⟨Z1987,Z6849,Z1987,Z1987⟩,(R u49 Z2902 49)⟩,⟨⟨Z332,(R (R Z4798 u20 20) u127 127),Z332,Z332⟩,⟨Z1343,(R (R Z5540 u96 96) u126 126),Z1343,Z1343⟩,⟨Z2230,Z7537,Z2230,Z2230⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z530,(R (R (R (R Z4947 u12 12) u20 20) u76 76) u112 112),Z530,Z530⟩,⟨(R u93 Z1496 93),Z6008,(R u93 Z1496 93),(R u93 Z1496 93)⟩,(R (R Z2458 u16 16) u64 64),Z3546⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3855,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z960 u20 20),(R (R (R (R Z5056 u12 12) u76 76) u126 126) u127 127),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R u98 Z1845 98),Z6444,(R u98 Z1845 98),(R u98 Z1845 98)⟩,(R u124 (R u120 Z2671 120) 124)⟩,⟨⟨(R u65 Z233 65),(R Z4250 u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1154 24),(R (R Z5380 u20 20) u126 126),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R Z2053 u56 56),Z7009,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u124 Z2976 124)⟩,⟨⟨(R u24 Z365 24),(R Z4849 u96 96),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1363,Z5611,Z1363,Z1363⟩,⟨(R (R Z2266 u12 12) u60 60),Z7697,(R (R Z2266 u12 12) u60 60),(R (R Z2266 u12 12) u60 60)⟩,Z3324⟩,⟨⟨(R Z562 u76 76),(R (R Z4967 u12 12) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u93 Z1532 93),Z6084,(R u93 Z1532 93),(R u93 Z1532 93)⟩,(R u113 Z2506 113),Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3885,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1017,(R Z5173 u112 112),Z1017,Z1017⟩,⟨Z1862,Z6604,Z1862,Z1862⟩,Z2754⟩,⟨⟨Z281,(R Z4618 u127 127),Z281,Z281⟩,⟨(R Z1199 u88 88),(R (R (R Z5417 u20 20) u126 126) u127 127),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2136,Z7145,Z2136,Z2136⟩,(R Z3024 u60 60)⟩,⟨⟨Z406,(R (R Z4911 u12 12) u76 76),Z406,Z406⟩,⟨Z1395,(R (R Z5720 u96 96) u112 112),Z1395,Z1395⟩,(R u109 Z2319 109),Z3384⟩,⟨⟨(R u80 Z711 80),(R (R Z4985 u12 12) u76 76),(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R (R Z1604 u96 96) u127 127),Z6156,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u113 Z2550 113),Z3704⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4062 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,(R Z5313 u20 20),Z1042,Z1042⟩,⟨Z1954,Z6680,Z1954,Z1954⟩,(R Z2812 u56 56)⟩,⟨⟨Z298,(R (R (R Z4746 u12 12) u76 76) u112 112),Z298,Z298⟩,⟨(R u93 Z1293 93),(R Z5489 u112 112),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2189,Z7493,Z2189,Z2189⟩,(R u124 Z3087 124)⟩,⟨⟨Z491,(R (R (R Z4929 u12 12) u76 76) u103 103),Z491,Z491⟩,⟨(R u124 Z1443 124),(R (R Z5827 u103 103) u127 127),(R u124 Z1443 124),(R u124 Z1443 124)⟩,(R u109 Z2362 109),Z3465⟩,⟨⟨(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112),(R (R (R Z5005 u12 12) u76 76) u96 96),(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z826 u76 76) 80) u96 96) u112 112)⟩,⟨(R u98 (R Z1760 u97 97) 98),Z6260,(R u98 (R Z1760 u97 97) 98),(R u98 (R Z1760 u97 97) 98)⟩,(R u49 Z2588 49),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3823,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z924,(R (R (R (R Z5031 u12 12) u76 76) u103 103) u112 112),Z924,Z924⟩,⟨(R (R Z1817 u97 97) u103 103),Z6384,(R (R Z1817 u97 97) u103 103),(R (R Z1817 u97 97) u103 103)⟩,(R (R (R Z2653 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z189 u76 76),(R (R Z4098 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1140,(R (R Z5351 u20 20) u127 127),Z1140,Z1140⟩,⟨Z1999,Z6863,Z1999,Z1999⟩,(R u113 Z2928 113)⟩,⟨⟨Z347,(R Z4805 u103 103),Z347,Z347⟩,⟨Z1348,(R Z5549 u126 126),Z1348,Z1348⟩,⟨Z2235,Z7542,Z2235,Z2235⟩,(R Z3180 u64 64)⟩,⟨⟨(R Z536 u12 12),(R (R Z4953 u12 12) u76 76),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1500,Z6024,Z1500,Z1500⟩,(R u49 Z2490 49),Z3575⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z969,(R (R Z5087 u20 20) u127 127),Z969,Z969⟩,⟨Z1849,Z6512,Z1849,Z1849⟩,(R u49 Z2682 49)⟩,⟨⟨Z256,(R (R Z4270 u20 20) u96 96),Z256,Z256⟩,⟨Z1167,(R (R Z5389 u20 20) u127 127),Z1167,Z1167⟩,⟨(R u120 Z2075 120),Z7054,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z2992⟩,⟨⟨(R Z375 u16 16),(R (R Z4857 u96 96) u126 126),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1369,(R Z5623 u126 126),Z1369,Z1369⟩,⟨(R u124 Z2276 124),Z7770,(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3335⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R (R Z4971 u12 12) u76 76) u103 103),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u29 Z1554 29),Z6104,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u113 Z2512 113),Z3642⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z3986 u20 20),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1024,(R Z5198 u20 20),Z1024,Z1024⟩,⟨(R u45 Z1885 45),Z6620,(R u45 Z1885 45),(R u45 Z1885 45)⟩,Z2770⟩,⟨⟨Z286,(R (R Z4734 u12 12) u76 76),Z286,Z286⟩,⟨(R u24 Z1209 24),Z5431,(R u24 Z1209 24),(R u24 Z1209 24)⟩,⟨(R Z2162 u34 34),Z7207,(R Z2162 u34 34),(R Z2162 u34 34)⟩,(R u124 Z3034 124)⟩,⟨⟨(R u65 Z434 65),(R (R Z4915 u12 12) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1406,(R (R (R Z5730 u96 96) u103 103) u126 126),Z1406,Z1406⟩,(R u109 Z2325 109),Z3413⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4991 u12 12) u76 76) u96 96),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6184,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 (R u98 Z2554 98) 113),Z3726⟩⟩,⟨⟨⟨Z139,(R (R Z4067 u12 12) u76 76),Z139,Z139⟩,⟨(R u93 Z1077 93),(R Z5317 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R u98 Z1962 98),Z6684,(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R u120 Z2867 120)⟩,⟨⟨Z310,Z4770,Z310,Z310⟩,⟨Z1309,(R Z5519 u126 126),Z1309,Z1309⟩,⟨Z2197,Z7497,Z2197,Z2197⟩,(R u128 (R u124 Z3091 124) 128)⟩,⟨⟨Z503,(R (R (R Z4935 u12 12) u76 76) u126 126),Z503,Z503⟩,⟨(R u29 Z1471 29),Z5874,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u45 Z2383 45),Z3491⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R (R Z5011 u12 12) u76 76) u96 96) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1765,Z6276,Z1765,Z1765⟩,(R u113 Z2602 113),Z3769⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3794,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5016 u12 12) u76 76) u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1787,Z6360,Z1787,Z1787⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z4074 u12 12) u76 76),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u24 Z1098 24),(R Z5328 u20 20),(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨(R u98 Z1969 98),Z6723,(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨Z321,(R Z4784 u20 20),Z321,Z321⟩,⟨Z1322,(R Z5527 u112 112),Z1322,Z1322⟩,⟨Z2209,Z7516,Z2209,Z2209⟩,(R u128 (R u124 Z3096 124) 128)⟩,⟨⟨(R Z508 u76 76),(R (R (R Z4940 u12 12) u20 20) u76 76),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨(R u93 Z1486 93),Z5968,(R u93 Z1486 93),(R u93 Z1486 93)⟩,(R u45 Z2395 45),Z3501⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3843,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R (R Z5040 u12 12) u76 76) u126 126),Z933,Z933⟩,⟨Z1826,Z6416,Z1826,Z1826⟩,(R u124 Z2662 124)⟩,⟨⟨Z194,(R (R (R Z4114 u12 12) u76 76) u126 126),Z194,Z194⟩,⟨Z1146,(R (R Z5358 u20 20) u112 112),Z1146,Z1146⟩,⟨Z2032,Z6894,Z2032,Z2032⟩,Z2952⟩,⟨⟨(R Z352 u103 103),(R Z4824 u126 126),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1354,(R (R Z5580 u112 112) u127 127),Z1354,Z1354⟩,⟨Z2240,Z7550,Z2240,Z2240⟩,(R Z3235 u64 64)⟩,⟨⟨Z555,(R (R (R Z4958 u12 12) u76 76) u103 103),Z555,Z555⟩,⟨(R u29 Z1505 29),Z6052,(R u29 Z1505 29),(R u29 Z1505 29)⟩,(R u49 Z2496 49),Z3587⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z980,(R Z5136 u126 126),Z980,Z980⟩,⟨(R u98 Z1855 98),Z6572,(R u98 Z1855 98),(R u98 Z1855 98)⟩,(R u113 Z2720 113)⟩,⟨⟨Z267,Z4382,Z267,Z267⟩,⟨Z1192,(R (R (R Z5396 u20 20) u103 103) u127 127),Z1192,Z1192⟩,⟨Z2107,Z7088,Z2107,Z2107⟩,Z3015⟩,⟨⟨Z386,(R (R Z4904 u12 12) u76 76),Z386,Z386⟩,⟨Z1382,(R Z5670 u126 126),Z1382,Z1382⟩,⟨(R u45 Z2301 45),Z7801,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3353⟩,⟨⟨Z671,(R (R (R Z4978 u12 12) u76 76) u127 127),Z671,Z671⟩,⟨(R u29 Z1566 29),Z6128,(R u29 Z1566 29),(R u29 Z1566 29)⟩,Z2522,Z3651⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4050 u12 12) u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1035,Z5216,Z1035,Z1035⟩,⟨(R (R Z1920 u97 97) u103 103),Z6644,(R (R Z1920 u97 97) u103 103),(R (R Z1920 u97 97) u103 103)⟩,(R Z2785 u126 126)⟩,⟨⟨Z291,(R (R Z4739 u12 12) u76 76),Z291,Z291⟩,⟨(R u29 Z1255 29),(R Z5442 u127 127),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2175,Z7312,Z2175,Z2175⟩,(R u124 Z3080 124)⟩,⟨⟨Z455,(R (R Z4922 u12 12) u76 76),Z455,Z455⟩,⟨Z1411,(R Z5774 u112 112),Z1411,Z1411⟩,(R u45 Z2333 45),Z3430⟩,⟨⟨(R u80 Z758 80),(R (R Z4996 u12 12) u76 76),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u98 Z1751 98),Z6212,(R u98 Z1751 98),(R u98 Z1751 98)⟩,Z2575,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3800,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z905 u20 20),(R (R Z5022 u12 12) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1799,Z6368,Z1799,Z1799⟩,(R u113 Z2617 113)⟩,⟨⟨Z174,(R (R Z4082 u12 12) u76 76),Z174,Z174⟩,⟨(R u24 Z1108 24),(R (R Z5338 u20 20) u126 126),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1983,Z6772,Z1983,Z1983⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z328,(R Z4789 u20 20),Z328,Z328⟩,⟨Z1336,(R Z5533 u96 96),Z1336,Z1336⟩,⟨Z2224,Z7534,Z2224,Z2224⟩,Z3105⟩,⟨⟨Z524,(R (R (R (R Z4944 u12 12) u20 20) u76 76) u103 103),Z524,Z524⟩,⟨(R u93 Z1492 93),Z5996,(R u93 Z1492 93),(R u93 Z1492 93)⟩,(R u109 Z2421 109),Z3525⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u97 97),Z3852,(R (R u65 Z34 65) u97 97),(R (R u65 Z34 65) u97 97)⟩,⟨(R Z957 u20 20),(R (R (R Z5046 u12 12) u76 76) u127 127),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨Z1836,Z6432,Z1836,Z1836⟩,(R u120 Z2667 120)⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4119 u12 12) u76 76) u127 127),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1151 24),(R (R Z5374 u20 20) u103 103),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z2041,Z6951,Z2041,Z2041⟩,(R Z2968 u60 60)⟩,⟨⟨(R u24 Z359 24),Z4839,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1358,(R Z5599 u96 96),Z1358,Z1358⟩,⟨Z2247,Z7559,Z2247,Z2247⟩,Z3320⟩,⟨⟨(R Z559 u76 76),(R (R (R Z4964 u12 12) u76 76) u126 126),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1509 29),Z6074,(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u49 Z2502 49),Z3613⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3882,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z985,(R Z5160 u112 112),Z985,Z985⟩,⟨(R u98 Z1859 98),Z6588,(R u98 Z1859 98),(R u98 Z1859 98)⟩,Z2743⟩,⟨⟨Z275,(R Z4418 u127 127),Z275,Z275⟩,⟨(R Z1196 u88 88),(R (R Z5407 u20 20) u127 127),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R u109 Z2121 109),Z7092,(R u109 Z2121 109),(R u109 Z2121 109)⟩,(R Z3021 u60 60)⟩,⟨⟨(R u80 Z394 80),(R (R Z4908 u12 12) u76 76),(R u80 Z394 80),(R u80 Z394 80)⟩,⟨Z1391,(R (R Z5701 u112 112) u127 127),Z1391,Z1391⟩,⟨(R u109 Z2315 109),Z7844,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3373⟩,⟨⟨Z696,(R (R Z4982 u12 12) u76 76),Z696,Z696⟩,⟨(R u93 Z1590 93),Z6148,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u49 Z2527 49),Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4055 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1039,(R Z5262 u96 96),Z1039,Z1039⟩,⟨(R Z1945 u34 34),Z6664,(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z2807⟩,⟨⟨Z295,(R (R (R Z4743 u12 12) u76 76) u103 103),Z295,Z295⟩,⟨(R u93 Z1286 93),(R Z5465 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u98 Z2180 98),Z7390,(R u98 Z2180 98),(R u98 Z2180 98)⟩,(R u128 (R u124 Z3084 124) 128)⟩,⟨⟨Z476,(R (R (R Z4926 u12 12) u76 76) u96 96),Z476,Z476⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R Z5800 u126 126),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,(R u45 Z2338 45),Z3458⟩,⟨⟨(R u80 Z805 80),(R (R (R Z5002 u12 12) u76 76) u96 96),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u98 Z1756 98),Z6240,(R u98 Z1756 98),(R u98 Z1756 98)⟩,(R u49 Z2579 49),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z921,(R (R (R Z5028 u12 12) u76 76) u127 127),Z921,Z921⟩,⟨(R (R Z1813 u97 97) u103 103),Z6372,(R (R Z1813 u97 97) u103 103),(R (R Z1813 u97 97) u103 103)⟩,(R (R (R Z2650 u20 20) u56 56) u60 60)⟩,⟨⟨Z183,(R (R (R Z4091 u12 12) u76 76) u103 103),Z183,Z183⟩,⟨Z1120,(R Z5342 u20 20),Z1120,Z1120⟩,⟨Z1993,Z6850,Z1993,Z1993⟩,(R u49 Z2907 49)⟩,⟨⟨Z334,Z4799,Z334,Z334⟩,⟨Z1344,(R (R Z5541 u96 96) u127 127),Z1344,Z1344⟩,⟨Z2232,Z7539,Z2232,Z2232⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨Z531,(R (R (R (R Z4950 u12 12) u20 20) u76 76) u126 126),Z531,Z531⟩,⟨(R u93 Z1497 93),Z6012,(R u93 Z1497 93),(R u93 Z1497 93)⟩,(R (R Z2459 u16 16) u64 64),Z3547⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3856,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z962,(R Z5078 u20 20),Z962,Z962⟩,⟨(R u98 Z1846 98),Z6500,(R u98 Z1846 98),(R u98 Z1846 98)⟩,(R u124 (R u120 Z2672 120) 124)⟩,⟨⟨Z244,(R Z4254 u20 20),Z244,Z244⟩,⟨(R u24 Z1155 24),(R (R Z5381 u20 20) u127 127),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u120 Z2068 120),Z7011,(R u120 Z2068 120),(R u120 Z2068 120)⟩,(R u124 Z2986 124)⟩,⟨⟨Z366,(R Z4850 u96 96),Z366,Z366⟩,⟨Z1364,(R Z5615 u126 126),Z1364,Z1364⟩,⟨(R (R Z2267 u12 12) u60 60),Z7705,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,Z3325⟩,⟨⟨(R Z563 u76 76),(R (R (R Z4968 u12 12) u76 76) u96 96),(R Z563 u76 76),(R Z563 u76 76)⟩,⟨(R u93 Z1534 93),Z6088,(R u93 Z1534 93),(R u93 Z1534 93)⟩,(R u113 Z2508 113),Z3618⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3886,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R Z5176 u126 126),Z1018,Z1018⟩,⟨Z1864,Z6608,Z1864,Z1864⟩,(R Z2757 u56 56)⟩,⟨⟨Z282,(R Z4627 u103 103),Z282,Z282⟩,⟨Z1200,Z5421,Z1200,Z1200⟩,⟨Z2140,Z7154,Z2140,Z2140⟩,(R u124 Z3028 124)⟩,⟨⟨(R u1 Z408 1),(R (R Z4912 u12 12) u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1396,(R (R Z5725 u96 96) u103 103),Z1396,Z1396⟩,(R u109 Z2320 109),Z3385⟩,⟨⟨(R u80 Z712 80),(R (R (R Z4986 u12 12) u76 76) u112 112),(R u80 Z712 80),(R u80 Z712 80)⟩,⟨(R u24 Z1611 24),Z6164,(R u24 Z1611 24),(R u24 Z1611 24)⟩,(R u113 (R u98 Z2551 98) 113),Z3706⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4063 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1065,(R Z5314 u20 20),Z1065,Z1065⟩,⟨(R u98 Z1956 98),Z6681,(R u98 Z1956 98),(R u98 Z1956 98)⟩,(R u120 Z2817 120)⟩,⟨⟨Z299,(R (R (R Z4749 u12 12) u76 76) u126 126),Z299,Z299⟩,⟨(R u93 Z1299 93),(R (R Z5502 u112 112) u127 127),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2191,Z7494,Z2191,Z2191⟩,(R u124 Z3088 124)⟩,⟨⟨Z492,(R (R Z4930 u12 12) u76 76),Z492,Z492⟩,⟨(R u124 Z1448 124),(R (R (R Z5831 u103 103) u112 112) u127 127),(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u109 Z2364 109),Z3467⟩,⟨⟨(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112),(R (R (R Z5006 u12 12) u76 76) u96 96),(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z828 u76 76) 80) u96 96) u112 112)⟩,⟨(R u98 (R Z1761 u97 97) 98),Z6264,(R u98 (R Z1761 u97 97) 98),(R u98 (R Z1761 u97 97) 98)⟩,(R u49 Z2589 49),Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3824,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R (R (R Z5034 u12 12) u76 76) u103 103) u126 126),Z926,Z926⟩,⟨Z1818,Z6388,Z1818,Z1818⟩,(R (R (R Z2654 u20 20) u56 56) u60 60)⟩,⟨⟨Z190,(R (R Z4099 u12 12) u76 76),Z190,Z190⟩,⟨(R Z1142 u88 88),(R (R Z5352 u20 20) u96 96),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2001,Z6867,Z2001,Z2001⟩,(R u113 Z2933 113)⟩,⟨⟨(R Z348 u103 103),Z4814,(R Z348 u103 103),(R Z348 u103 103)⟩,⟨Z1349,(R Z5550 u127 127),Z1349,Z1349⟩,⟨Z2236,Z7543,Z2236,Z2236⟩,(R Z3181 u64 64)⟩,⟨⟨(R Z537 u12 12),(R (R Z4954 u12 12) u76 76),(R Z537 u12 12),(R Z537 u12 12)⟩,⟨(R u29 Z1501 29),Z6032,(R u29 Z1501 29),(R u29 Z1501 29)⟩,(R u49 Z2491 49),Z3581⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3868,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z970,(R Z5100 u126 126),Z970,Z970⟩,⟨Z1850,Z6516,Z1850,Z1850⟩,Z2705⟩,⟨⟨Z261,Z4318,Z261,Z261⟩,⟨Z1186,(R (R Z5390 u20 20) u103 103),Z1186,Z1186⟩,⟨(R (R Z2078 u103 103) u112 112),Z7082,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,(R Z2997 u126 126)⟩,⟨⟨Z380,(R Z4860 u103 103),Z380,Z380⟩,⟨Z1370,(R (R Z5630 u103 103) u126 126),Z1370,Z1370⟩,⟨(R u124 Z2282 124),Z7776,(R u124 Z2282 124),(R u124 Z2282 124)⟩,Z3337⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R (R Z4972 u12 12) u76 76),(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u29 Z1555 29),Z6108,(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u113 Z2514 113),Z3644⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4002,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1025,(R Z5202 u20 20),Z1025,Z1025⟩,⟨Z1894,Z6624,Z1894,Z1894⟩,(R u120 Z2772 120)⟩,⟨⟨Z287,(R (R (R Z4735 u12 12) u20 20) u76 76),Z287,Z287⟩,⟨(R u24 Z1215 24),Z5433,(R u24 Z1215 24),(R u24 Z1215 24)⟩,⟨(R u98 Z2164 98),Z7209,(R u98 Z2164 98),(R u98 Z2164 98)⟩,(R u124 Z3035 124)⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4916 u12 12) u76 76) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1407,(R (R (R Z5731 u96 96) u103 103) u127 127),Z1407,Z1407⟩,(R u109 Z2328 109),Z3417⟩,⟨⟨(R Z748 u16 16),(R (R Z4992 u12 12) u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6192,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2555 113),Z3729⟩⟩,⟨⟨⟨Z141,(R (R Z4069 u12 12) u76 76),Z141,Z141⟩,⟨(R u93 Z1082 93),(R (R Z5319 u20 20) u103 103),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨(R u98 Z1963 98),Z6692,(R u98 Z1963 98),(R u98 Z1963 98)⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z315,(R Z4773 u96 96),Z315,Z315⟩,⟨Z1310,(R Z5521 u96 96),Z1310,Z1310⟩,⟨Z2198,Z7499,Z2198,Z2198⟩,(R u124 Z3092 124)⟩,⟨⟨Z504,(R (R (R Z4936 u12 12) u76 76) u127 127),Z504,Z504⟩,⟨(R u29 Z1475 29),Z5938,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u45 Z2384 45),Z3493⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5012 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1770,Z6280,Z1770,Z1770⟩,(R u113 Z2603 113),Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3795,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5019 u12 12) u76 76) u126 126),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1788,Z6365,Z1788,Z1788⟩,(R u113 Z2614 113)⟩,⟨⟨(R (R Z166 u12 12) u20 20),(R (R (R Z4077 u12 12) u76 76) u96 96),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u24 Z1099 24),(R (R Z5329 u20 20) u96 96),(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1974,Z6724,Z1974,Z1974⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨Z323,(R Z4785 u20 20),Z323,Z323⟩,⟨Z1323,(R Z5530 u126 126),Z1323,Z1323⟩,⟨Z2217,Z7531,Z2217,Z2217⟩,(R u128 (R u124 Z3097 124) 128)⟩,⟨⟨(R Z509 u76 76),(R (R (R (R Z4941 u12 12) u20 20) u76 76) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R u93 Z1488 93),Z5976,(R u93 Z1488 93),(R u93 Z1488 93)⟩,(R u45 Z2396 45),Z3503⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3845,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z934,(R (R (R Z5041 u12 12) u76 76) u127 127),Z934,Z934⟩,⟨Z1827,Z6420,Z1827,Z1827⟩,(R u124 Z2663 124)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4115 u12 12) u76 76) u126 126),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1147 u88 88),(R (R Z5363 u20 20) u96 96),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2034,Z6946,Z2034,Z2034⟩,Z2953⟩,⟨⟨Z353,Z4826,Z353,Z353⟩,⟨Z1355,(R (R Z5586 u126 126) u127 127),Z1355,Z1355⟩,⟨Z2241,Z7553,Z2241,Z2241⟩,Z3317⟩,⟨⟨Z556,(R (R Z4959 u12 12) u76 76),Z556,Z556⟩,⟨(R u29 Z1506 29),Z6060,(R u29 Z1506 29),(R u29 Z1506 29)⟩,(R u49 Z2497 49),Z3589⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3879,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z981,(R (R Z5143 u96 96) u112 112),Z981,Z981⟩,⟨(R u98 Z1856 98),Z6576,(R u98 Z1856 98),(R u98 Z1856 98)⟩,Z2731⟩,⟨⟨Z269,Z4386,Z269,Z269⟩,⟨Z1193,(R (R Z5398 u20 20) u112 112),Z1193,Z1193⟩,⟨(R u109 Z2110 109),Z7089,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3017⟩,⟨⟨(R u80 Z388 80),(R (R (R Z4905 u12 12) u20 20) u76 76),(R u80 Z388 80),(R u80 Z388 80)⟩,⟨Z1383,(R Z5671 u127 127),Z1383,Z1383⟩,⟨(R u45 Z2312 45),Z7810,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3355⟩,⟨⟨(R Z693 u16 16),(R (R Z4979 u12 12) u76 76),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1567 29),Z6136,(R u29 Z1567 29),(R u29 Z1567 29)⟩,(R u49 Z2523 49),Z3665⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4051 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1036 u88 88),Z5223,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1924,Z6648,Z1924,Z1924⟩,Z2787⟩,⟨⟨Z292,(R (R (R Z4740 u12 12) u76 76) u96 96),Z292,Z292⟩,⟨(R u29 Z1267 29),(R Z5443 u96 96),(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u98 Z2176 98),Z7313,(R u98 Z2176 98),(R u98 Z2176 98)⟩,(R u124 Z3081 124)⟩,⟨⟨Z459,(R (R Z4923 u12 12) u76 76),Z459,Z459⟩,⟨Z1412,(R Z5777 u126 126),Z1412,Z1412⟩,(R u45 Z2335 45),Z3451⟩,⟨⟨(R u80 Z759 80),(R (R (R Z4997 u12 12) u76 76) u112 112),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u98 Z1752 98),Z6216,(R u98 Z1752 98),(R u98 Z1752 98)⟩,(R u49 Z2576 49),Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3806,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z906 u20 20),(R (R Z5023 u12 12) u76 76),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1800,Z6369,Z1800,Z1800⟩,Z2626⟩,⟨⟨Z177,(R (R Z4086 u12 12) u76 76),Z177,Z177⟩,⟨(R u24 Z1109 24),(R (R Z5339 u20 20) u127 127),(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z1984,Z6798,Z1984,Z1984⟩,Z2893⟩,⟨⟨Z329,(R Z4792 u20 20),Z329,Z329⟩,⟨Z1341,(R Z5535 u96 96),Z1341,Z1341⟩,⟨Z2225,Z7535,Z2225,Z2225⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z525,(R (R (R Z4945 u12 12) u20 20) u76 76),Z525,Z525⟩,⟨(R u93 Z1493 93),Z6000,(R u93 Z1493 93),(R u93 Z1493 93)⟩,(R (R (R Z2433 u103 103) u112 112) u127 127),Z3528⟩⟩,⟨⟨⟨Z35,Z3853,Z35,Z35⟩,⟨(R Z958 u20 20),(R (R (R (R Z5049 u12 12) u76 76) u112 112) u126 126),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1837,Z6436,Z1837,Z1837⟩,(R u124 Z2668 124)⟩,⟨⟨(R u65 Z227 65),Z4231,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1152 24),(R Z5376 u20 20),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z2045,Z6952,Z2045,Z2045⟩,(R Z2970 u60 60)⟩,⟨⟨Z360,Z4842,Z360,Z360⟩,⟨Z1359,(R (R Z5600 u96 96) u103 103),Z1359,Z1359⟩,⟨Z2253,Z7605,Z2253,Z2253⟩,Z3321⟩,⟨⟨(R Z560 u76 76),(R (R (R Z4965 u12 12) u76 76) u127 127),(R Z560 u76 76),(R Z560 u76 76)⟩,⟨(R u29 Z1510 29),Z6076,(R u29 Z1510 29),(R u29 Z1510 29)⟩,(R u49 Z2504 49),Z3614⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3883,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z986,(R Z5164 u127 127),Z986,Z986⟩,⟨(R u98 Z1860 98),Z6592,(R u98 Z1860 98),(R u98 Z1860 98)⟩,Z2751⟩,⟨⟨Z276,Z4429,Z276,Z276⟩,⟨(R Z1197 u88 88),(R (R (R Z5410 u20 20) u112 112) u126 126),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R u109 Z2122 109),Z7093,(R u109 Z2122 109),(R u109 Z2122 109)⟩,(R Z3022 u60 60)⟩,⟨⟨(R u80 Z397 80),(R (R Z4909 u12 12) u76 76),(R u80 Z397 80),(R u80 Z397 80)⟩,⟨Z1392,(R (R Z5709 u96 96) u103 103),Z1392,Z1392⟩,⟨(R u109 Z2316 109),Z7846,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3375⟩,⟨⟨(R u80 Z708 80),(R (R (R Z4983 u12 12) u76 76) u103 103),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u93 Z1591 93),Z6152,(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u49 Z2529 49),Z3689⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R Z4058 u12 12) u20 20) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z1040 u88 88),(R Z5277 u103 103),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R Z1946 u34 34),Z6668,(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R Z2810 u56 56)⟩,⟨⟨Z296,(R (R Z4744 u12 12) u76 76),Z296,Z296⟩,⟨(R u93 Z1287 93),(R Z5472 u127 127),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u98 Z2182 98),Z7490,(R u98 Z2182 98),(R u98 Z2182 98)⟩,(R u128 (R u124 Z3085 124) 128)⟩,⟨⟨Z478,(R (R Z4927 u12 12) u76 76),Z478,Z478⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z5810 u112 112) u127 127),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,(R u45 Z2339 45),Z3460⟩,⟨⟨(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R (R Z5003 u12 12) u76 76) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96),(R (R u80 (R Z824 u76 76) 80) u96 96)⟩,⟨(R u98 Z1758 98),Z6244,(R u98 Z1758 98),(R u98 Z1758 98)⟩,(R u49 Z2586 49),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3820,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R (R Z5029 u12 12) u76 76) u103 103),Z922,Z922⟩,⟨(R (R Z1814 u97 97) u103 103),Z6376,(R (R Z1814 u97 97) u103 103),(R (R Z1814 u97 97) u103 103)⟩,(R (R Z2651 u20 20) u56 56)⟩,⟨⟨Z186,(R (R Z4094 u12 12) u76 76),Z186,Z186⟩,⟨Z1128,(R (R Z5347 u20 20) u112 112),Z1128,Z1128⟩,⟨Z1996,Z6856,Z1996,Z1996⟩,(R u49 Z2908 49)⟩,⟨⟨Z340,Z4803,Z340,Z340⟩,⟨Z1345,(R Z5543 u103 103),Z1345,Z1345⟩,⟨Z2233,Z7540,Z2233,Z2233⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R Z533 u12 12),(R (R (R (R Z4951 u12 12) u20 20) u76 76) u127 127),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u93 Z1498 93),Z6016,(R u93 Z1498 93),(R u93 Z1498 93)⟩,(R (R Z2460 u16 16) u64 64),Z3550⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3857,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z967,(R (R Z5080 u20 20) u103 103),Z967,Z967⟩,⟨(R u98 Z1847 98),Z6504,(R u98 Z1847 98),(R u98 Z1847 98)⟩,(R u120 Z2673 120)⟩,⟨⟨Z247,(R Z4258 u20 20),Z247,Z247⟩,⟨(R u24 Z1156 24),(R Z5384 u20 20),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z2069,Z7029,Z2069,Z2069⟩,(R u124 Z2987 124)⟩,⟨⟨(R u24 Z369 24),(R (R Z4851 u96 96) u103 103),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1367,(R Z5616 u127 127),Z1367,Z1367⟩,⟨Z2270,Z7725,Z2270,Z2270⟩,Z3327⟩,⟨⟨Z564,(R (R Z4969 u12 12) u76 76),Z564,Z564⟩,⟨(R (R Z1552 u96 96) u126 126),Z6092,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩,(R u113 Z2510 113),Z3619⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z3974 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1019,(R Z5182 u127 127),Z1019,Z1019⟩,⟨Z1869,Z6612,Z1869,Z1869⟩,(R u120 Z2763 120)⟩,⟨⟨Z284,(R (R Z4730 u126 126) u127 127),Z284,Z284⟩,⟨(R u24 Z1203 24),(R Z5423 u103 103),(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2146,Z7165,Z2146,Z2146⟩,(R u124 Z3029 124)⟩,⟨⟨(R u1 Z415 1),(R (R (R Z4913 u12 12) u76 76) u103 103),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,(R (R Z5726 u96 96) u103 103),Z1400,Z1400⟩,(R u109 Z2322 109),Z3386⟩,⟨⟨Z722,(R (R (R Z4989 u12 12) u76 76) u126 126),Z722,Z722⟩,⟨(R u24 Z1617 24),Z6172,(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R u113 Z2552 113),Z3708⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4065 u12 12) u76 76),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u93 Z1070 93),(R Z5315 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨(R u98 Z1957 98),Z6682,(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R u120 Z2820 120)⟩,⟨⟨Z300,(R (R (R Z4750 u12 12) u76 76) u127 127),Z300,Z300⟩,⟨Z1304,(R (R Z5508 u126 126) u127 127),Z1304,Z1304⟩,⟨Z2192,Z7495,Z2192,Z2192⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z495,(R (R Z4931 u12 12) u76 76),Z495,Z495⟩,⟨(R u124 Z1454 124),(R Z5842 u127 127),(R u124 Z1454 124),(R u124 Z1454 124)⟩,(R (R Z2381 u112 112) u126 126),Z3488⟩,⟨⟨(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112),(R (R (R (R Z5007 u12 12) u76 76) u96 96) u112 112),(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112),(R (R (R u80 (R Z829 u76 76) 80) u96 96) u112 112)⟩,⟨(R u98 (R Z1762 u97 97) 98),Z6268,(R u98 (R Z1762 u97 97) 98),(R u98 (R Z1762 u97 97) 98)⟩,(R u49 Z2590 49),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3825,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z927,(R (R (R (R Z5035 u12 12) u76 76) u103 103) u127 127),Z927,Z927⟩,⟨Z1823,Z6392,Z1823,Z1823⟩,(R u124 (R u120 Z2659 120) 124)⟩,⟨⟨(R Z191 u76 76),(R (R (R Z4101 u12 12) u76 76) u112 112),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1143 u88 88),(R Z5353 u20 20),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2003,Z6876,Z2003,Z2003⟩,(R u113 Z2934 113)⟩,⟨⟨(R Z349 u103 103),(R Z4815 u96 96),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1350,(R Z5557 u126 126),Z1350,Z1350⟩,⟨Z2237,Z7544,Z2237,Z2237⟩,(R Z3182 u64 64)⟩,⟨⟨Z550,(R (R (R Z4955 u12 12) u76 76) u96 96),Z550,Z550⟩,⟨(R u29 Z1502 29),Z6036,(R u29 Z1502 29),(R u29 Z1502 29)⟩,(R u49 Z2492 49),Z3582⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3873,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,Z5105,Z971,Z971⟩,⟨Z1851,Z6520,Z1851,Z1851⟩,(R u113 Z2708 113)⟩,⟨⟨Z262,Z4330,Z262,Z262⟩,⟨Z1187,(R (R Z5391 u20 20) u103 103),Z1187,Z1187⟩,⟨Z2083,Z7084,Z2083,Z2083⟩,Z2999⟩,⟨⟨(R u80 Z381 80),(R Z4874 u126 126),(R u80 Z381 80),(R u80 Z381 80)⟩,⟨Z1376,(R Z5654 u96 96),Z1376,Z1376⟩,⟨(R (R Z2290 u76 76) u112 112),Z7778,(R (R Z2290 u76 76) u112 112),(R (R Z2290 u76 76) u112 112)⟩,Z3339⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z4973 u12 12) u76 76),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1556 29),Z6114,(R u29 Z1556 29),(R u29 Z1556 29)⟩,(R u113 Z2515 113),Z3645⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4014,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1029,(R (R Z5203 u20 20) u112 112),Z1029,Z1029⟩,⟨(R u109 Z1905 109),Z6632,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u120 Z2773 120)⟩,⟨⟨Z288,(R (R Z4736 u12 12) u76 76),Z288,Z288⟩,⟨(R (R u24 (R Z1223 u20 20) 24) u56 56),(R Z5435 u103 103),(R (R u24 (R Z1223 u20 20) 24) u56 56),(R (R u24 (R Z1223 u20 20) 24) u56 56)⟩,⟨Z2166,Z7285,Z2166,Z2166⟩,Z3041⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4919 u12 12) u76 76) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1408,(R (R Z5733 u96 96) u112 112),Z1408,Z1408⟩,(R u45 Z2330 45),Z3422⟩,⟨⟨(R u80 Z755 80),(R (R Z4993 u12 12) u76 76),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6200,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 (R u98 Z2556 98) 113),Z3732⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4070 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u93 Z1083 93),(R Z5321 u20 20),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1965,Z6696,Z1965,Z1965⟩,(R u120 Z2869 120)⟩,⟨⟨Z317,Z4774,Z317,Z317⟩,⟨Z1311,Z5522,Z1311,Z1311⟩,⟨Z2199,Z7513,Z2199,Z2199⟩,(R u124 Z3093 124)⟩,⟨⟨Z505,(R (R (R Z4937 u12 12) u20 20) u76 76),Z505,Z505⟩,⟨(R u29 Z1483 29),Z5956,(R u29 Z1483 29),(R u29 Z1483 29)⟩,(R u45 Z2385 45),Z3495⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z5013 u12 12) u76 76) u103 103),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1782,Z6284,Z1782,Z1782⟩,(R u113 Z2604 113),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3797,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z883,(R (R (R Z5020 u12 12) u76 76) u127 127),Z883,Z883⟩,⟨Z1789,Z6366,Z1789,Z1789⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z167 u12 12) u20 20),(R (R (R Z4078 u12 12) u76 76) u96 96),(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,⟨Z1105,(R Z5330 u20 20),Z1105,Z1105⟩,⟨Z1978,Z6740,Z1978,Z1978⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨Z324,(R Z4787 u20 20),Z324,Z324⟩,⟨Z1327,(R Z5531 u127 127),Z1327,Z1327⟩,⟨Z2220,Z7532,Z2220,Z2220⟩,(R u124 Z3098 124)⟩,⟨⟨(R Z511 u76 76),(R (R (R Z4942 u12 12) u20 20) u76 76),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨(R u93 Z1489 93),Z5980,(R u93 Z1489 93),(R u93 Z1489 93)⟩,(R u45 Z2397 45),Z3505⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3849,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z936,(R (R (R Z5042 u12 12) u76 76) u112 112),Z936,Z936⟩,⟨Z1828,Z6424,Z1828,Z1828⟩,Z2664⟩,⟨⟨(R u1 Z206 1),(R (R (R Z4117 u12 12) u76 76) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1148,(R (R Z5367 u20 20) u96 96),Z1148,Z1148⟩,⟨Z2035,Z6948,Z2035,Z2035⟩,Z2964⟩,⟨⟨Z354,(R Z4827 u96 96),Z354,Z354⟩,⟨Z1356,Z5588,Z1356,Z1356⟩,⟨Z2242,Z7554,Z2242,Z2242⟩,Z3318⟩,⟨⟨Z557,(R (R Z4960 u12 12) u76 76),Z557,Z557⟩,⟨(R u29 Z1507 29),Z6068,(R u29 Z1507 29),(R u29 Z1507 29)⟩,(R u49 Z2499 49),Z3591⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3880,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z983,(R (R Z5146 u96 96) u126 126),Z983,Z983⟩,⟨(R u98 Z1857 98),Z6580,(R u98 Z1857 98),(R u98 Z1857 98)⟩,Z2734⟩,⟨⟨Z270,(R Z4402 u112 112),Z270,Z270⟩,⟨Z1194,(R (R Z5403 u20 20) u112 112),Z1194,Z1194⟩,⟨(R u109 Z2115 109),Z7090,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3018⟩,⟨⟨(R u80 Z390 80),(R (R Z4906 u12 12) u76 76),(R u80 Z390 80),(R u80 Z390 80)⟩,⟨Z1386,(R Z5675 u112 112),Z1386,Z1386⟩,⟨(R u109 Z2313 109),Z7825,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3357⟩,⟨⟨(R Z694 u16 16),(R (R (R Z4980 u12 12) u76 76) u96 96),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1568 29),Z6140,(R u29 Z1568 29),(R u29 Z1568 29)⟩,(R u49 Z2524 49),Z3672⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4053 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1037 u88 88),(R Z5224 u96 96),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1927,Z6656,Z1927,Z1927⟩,Z2801⟩,⟨⟨Z293,(R (R Z4741 u12 12) u76 76),Z293,Z293⟩,⟨Z1278,(R (R Z5459 u96 96) u112 112),Z1278,Z1278⟩,⟨(R u98 Z2177 98),Z7314,(R u98 Z2177 98),(R u98 Z2177 98)⟩,(R u124 Z3082 124)⟩,⟨⟨Z465,(R (R Z4924 u12 12) u76 76),Z465,Z465⟩,⟨Z1413,(R Z5778 u127 127),Z1413,Z1413⟩,(R u45 Z2336 45),Z3452⟩,⟨⟨Z767,(R (R (R Z5000 u12 12) u76 76) u126 126),Z767,Z767⟩,⟨(R u98 Z1753 98),Z6224,(R u98 Z1753 98),(R u98 Z1753 98)⟩,(R u49 Z2577 49),Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3811,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z907 u20 20),(R (R (R Z5024 u12 12) u76 76) u112 112),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1811,Z6370,Z1811,Z1811⟩,Z2628⟩,⟨⟨Z179,(R (R Z4087 u12 12) u76 76),Z179,Z179⟩,⟨(R u24 Z1111 24),(R Z5340 u20 20),(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1986,Z6848,Z1986,Z1986⟩,(R u49 Z2895 49)⟩,⟨⟨Z331,(R Z4793 u20 20),Z331,Z331⟩,⟨Z1342,(R (R Z5537 u96 96) u112 112),Z1342,Z1342⟩,⟨Z2229,Z7536,Z2229,Z2229⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z528,(R (R (R Z4946 u12 12) u20 20) u76 76),Z528,Z528⟩,⟨(R u93 Z1495 93),Z6004,(R u93 Z1495 93),(R u93 Z1495 93)⟩,(R Z2456 u64 64),Z3545⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3854,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z959 u20 20),(R (R (R (R Z5050 u12 12) u76 76) u112 112) u127 127),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1838,Z6440,Z1838,Z1838⟩,(R u124 Z2669 124)⟩,⟨⟨(R u65 Z232 65),(R Z4246 u126 126),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1153 24),(R (R Z5377 u20 20) u112 112),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z2048,Z6953,Z2048,Z2048⟩,(R u124 Z2975 124)⟩,⟨⟨(R u24 Z363 24),(R Z4847 u126 126),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨Z1360,(R (R Z5603 u96 96) u112 112),Z1360,Z1360⟩,⟨(R Z2263 u60 60),Z7625,(R Z2263 u60 60),(R Z2263 u60 60)⟩,Z3323⟩,⟨⟨(R Z561 u76 76),(R (R Z4966 u12 12) u76 76),(R Z561 u76 76),(R Z561 u76 76)⟩,⟨(R u93 Z1531 93),Z6080,(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u49 Z2505 49),Z3615⟩⟩,⟨⟨⟨Z88,Z3884,Z88,Z88⟩,⟨Z988,(R Z5166 u103 103),Z988,Z988⟩,⟨Z1861,Z6596,Z1861,Z1861⟩,Z2752⟩,⟨⟨Z277,(R Z4602 u112 112),Z277,Z277⟩,⟨(R Z1198 u88 88),(R (R (R Z5411 u20 20) u112 112) u127 127),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R u109 Z2128 109),Z7138,(R u109 Z2128 109),(R u109 Z2128 109)⟩,(R Z3023 u60 60)⟩,⟨⟨(R Z402 u88 88),(R (R (R Z4910 u12 12) u76 76) u96 96),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,(R Z5711 u96 96),Z1394,Z1394⟩,(R u109 Z2318 109),Z3382⟩,⟨⟨(R u80 Z709 80),(R (R Z4984 u12 12) u76 76),(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u93 Z1593 93),Z6154,(R u93 Z1593 93),(R u93 Z1593 93)⟩,(R u49 Z2531 49),Z3691⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4059 u12 12) u20 20) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1041 u88 88),(R Z5302 u127 127),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u98 Z1951 98),Z6676,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R Z2811 u56 56)⟩,⟨⟨Z297,(R (R Z4745 u12 12) u76 76),Z297,Z297⟩,⟨(R u93 Z1292 93),(R (R Z5487 u103 103) u127 127),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2185,Z7492,Z2185,Z2185⟩,(R u124 Z3086 124)⟩,⟨⟨(R Z483 u12 12),(R (R Z4928 u12 12) u76 76),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1441,(R (R Z5826 u103 103) u126 126),Z1441,Z1441⟩,(R u109 Z2360 109),Z3462⟩,⟨⟨(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R (R (R Z5004 u12 12) u76 76) u96 96) u103 103),(R (R u80 (R Z825 u76 76) 80) u112 112),(R (R u80 (R Z825 u76 76) 80) u112 112)⟩,⟨(R u98 (R Z1759 u97 97) 98),Z6252,(R u98 (R Z1759 u97 97) 98),(R u98 (R Z1759 u97 97) 98)⟩,(R u49 Z2587 49),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3821,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z923,(R (R (R Z5030 u12 12) u76 76) u103 103),Z923,Z923⟩,⟨(R Z1815 u97 97),Z6380,(R Z1815 u97 97),(R Z1815 u97 97)⟩,(R (R Z2652 u20 20) u60 60)⟩,⟨⟨(R Z188 u76 76),(R (R Z4097 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1139,(R (R Z5350 u20 20) u126 126),Z1139,Z1139⟩,⟨Z1998,Z6857,Z1998,Z1998⟩,(R u113 Z2921 113)⟩,⟨⟨Z343,Z4804,Z343,Z343⟩,⟨Z1347,Z5545,Z1347,Z1347⟩,⟨Z2234,Z7541,Z2234,Z2234⟩,(R Z3179 u64 64)⟩,⟨⟨(R Z534 u12 12),(R (R Z4952 u12 12) u76 76),(R Z534 u12 12),(R Z534 u12 12)⟩,⟨(R u93 Z1499 93),Z6020,(R u93 Z1499 93),(R u93 Z1499 93)⟩,(R (R Z2461 u16 16) u64 64),Z3555⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z968,(R (R Z5083 u20 20) u112 112),Z968,Z968⟩,⟨(R u98 Z1848 98),Z6508,(R u98 Z1848 98),(R u98 Z1848 98)⟩,(R u124 Z2674 124)⟩,⟨⟨Z255,(R Z4259 u20 20),Z255,Z255⟩,⟨(R u24 Z1158 24),(R (R Z5385 u20 20) u112 112),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u120 Z2072 120),Z7039,(R u120 Z2072 120),(R u120 Z2072 120)⟩,(R u124 Z2988 124)⟩,⟨⟨(R u24 Z372 24),(R Z4852 u96 96),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1368,(R Z5620 u112 112),Z1368,Z1368⟩,⟨(R u124 Z2271 124),Z7769,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3331⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4970 u12 12) u76 76),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨Z1553,Z6096,Z1553,Z1553⟩,(R u113 Z2511 113),Z3620⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z3975 u12 12) u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1023,(R (R Z5186 u112 112) u127 127),Z1023,Z1023⟩,⟨(R u45 Z1873 45),Z6616,(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u120 Z2764 120)⟩,⟨⟨Z285,(R (R Z4733 u12 12) u76 76),Z285,Z285⟩,⟨(R u24 Z1204 24),(R Z5429 u126 126),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨Z2152,Z7206,Z2152,Z2152⟩,(R u124 Z3033 124)⟩,⟨⟨(R u1 Z420 1),(R (R Z4914 u12 12) u76 76),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1402,(R (R (R Z5727 u96 96) u103 103) u112 112),Z1402,Z1402⟩,(R u109 Z2323 109),Z3399⟩,⟨⟨Z724,(R (R (R Z4990 u12 12) u76 76) u127 127),Z724,Z724⟩,⟨(R (R Z1629 u16 16) u64 64),Z6180,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,(R u113 Z2553 113),Z3725⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4066 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u93 Z1076 93),(R (R Z5316 u20 20) u96 96),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u98 Z1961 98),Z6683,(R u98 Z1961 98),(R u98 Z1961 98)⟩,(R (R Z2839 u103 103) u127 127)⟩,⟨⟨Z309,Z4769,Z309,Z309⟩,⟨Z1307,(R Z5510 u96 96),Z1307,Z1307⟩,⟨Z2193,Z7496,Z2193,Z2193⟩,(R u128 (R u124 Z3090 124) 128)⟩,⟨⟨Z502,(R (R (R Z4932 u12 12) u76 76) u112 112),Z502,Z502⟩,⟨(R (R Z1460 u76 76) u96 96),(R (R Z5862 u126 126) u127 127),(R (R Z1460 u76 76) u96 96),(R (R Z1460 u76 76) u96 96)⟩,Z2382,Z3489⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R (R Z5010 u12 12) u76 76) u96 96) u126 126),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u98 (R Z1763 u97 97) 98),Z6272,(R u98 (R Z1763 u97 97) 98),(R u98 (R Z1763 u97 97) 98)⟩,(R u49 Z2591 49),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3830,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z929,(R (R Z5036 u12 12) u76 76),Z929,Z929⟩,⟨Z1824,Z6396,Z1824,Z1824⟩,(R u120 Z2660 120)⟩,⟨⟨(R Z192 u76 76),(R (R (R Z4102 u12 12) u76 76) u112 112),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R Z1144 u88 88),(R (R Z5355 u20 20) u103 103),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2030,Z6887,Z2030,Z2030⟩,Z2942⟩,⟨⟨(R Z350 u103 103),Z4816,(R Z350 u103 103),(R Z350 u103 103)⟩,⟨Z1351,(R Z5558 u127 127),Z1351,Z1351⟩,⟨Z2238,Z7546,Z2238,Z2238⟩,(R Z3232 u64 64)⟩,⟨⟨Z551,(R (R Z4956 u12 12) u76 76),Z551,Z551⟩,⟨(R u29 Z1503 29),Z6040,(R u29 Z1503 29),(R u29 Z1503 29)⟩,(R u49 Z2493 49),Z3585⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3874,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z972,(R Z5122 u112 112),Z972,Z972⟩,⟨Z1853,Z6524,Z1853,Z1853⟩,(R u113 Z2714 113)⟩,⟨⟨Z263,Z4369,Z263,Z263⟩,⟨Z1190,(R (R (R Z5392 u20 20) u103 103) u112 112),Z1190,Z1190⟩,⟨(R u45 Z2095 45),Z7086,(R u45 Z2095 45),(R u45 Z2095 45)⟩,Z3011⟩,⟨⟨Z383,(R Z4877 u103 103),Z383,Z383⟩,⟨Z1380,(R (R Z5661 u96 96) u126 126),Z1380,Z1380⟩,⟨(R u45 Z2297 45),Z7789,(R u45 Z2297 45),(R u45 Z2297 45)⟩,Z3351⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R (R Z4974 u12 12) u76 76) u112 112),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1557 29),Z6116,(R u29 Z1557 29),(R u29 Z1557 29)⟩,(R u113 Z2517 113),Z3647⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4030 u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1030,Z5208,Z1030,Z1030⟩,⟨(R u109 Z1906 109),Z6636,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u120 Z2776 120)⟩,⟨⟨Z289,(R (R Z4737 u12 12) u76 76),Z289,Z289⟩,⟨(R (R u24 (R Z1224 u20 20) 24) u56 56),(R Z5438 u112 112),(R (R u24 (R Z1224 u20 20) 24) u56 56),(R (R u24 (R Z1224 u20 20) 24) u56 56)⟩,⟨(R u98 Z2171 98),Z7307,(R u98 Z2171 98),(R u98 Z2171 98)⟩,(R Z3051 u127 127)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z4920 u12 12) u76 76) u127 127),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1409,(R (R (R Z5745 u96 96) u112 112) u126 126),Z1409,Z1409⟩,(R u45 Z2331 45),Z3424⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4994 u12 12) u76 76) u103 103),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R u98 Z1749 98),Z6204,(R u98 Z1749 98),(R u98 Z1749 98)⟩,(R u113 Z2557 113),Z3733⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4071 u12 12) u76 76),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1091,(R (R Z5322 u20 20) u112 112),Z1091,Z1091⟩,⟨(R u98 Z1967 98),Z6704,(R u98 Z1967 98),(R u98 Z1967 98)⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z318,Z4775,Z318,Z318⟩,⟨Z1317,(R Z5524 u103 103),Z1317,Z1317⟩,⟨Z2205,Z7514,Z2205,Z2205⟩,(R u124 Z3094 124)⟩,⟨⟨(R Z506 u76 76),(R (R (R Z4938 u12 12) u20 20) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u93 Z1484 93),Z5960,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u45 Z2386 45),Z3498⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5014 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1783,Z6288,Z1783,Z1783⟩,(R u113 Z2605 113),Z3774⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32594 ok32594)
