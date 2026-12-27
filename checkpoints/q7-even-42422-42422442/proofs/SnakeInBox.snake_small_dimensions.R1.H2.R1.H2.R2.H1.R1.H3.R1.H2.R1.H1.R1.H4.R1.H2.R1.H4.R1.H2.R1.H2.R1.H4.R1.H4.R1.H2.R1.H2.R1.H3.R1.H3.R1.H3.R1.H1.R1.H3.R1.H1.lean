import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s32661 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3359031) (lf 9002839867066505691184) (lf 155653)) (node (lf 3288637449) (lf 15033172035) (lf 3288637449) (lf 3288637449)) (node (lf 8412670172896167502018) (lf 1135007169977516086) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443613413) (lf 16845832248) (lf 16443613413) (lf 16443613413))) (node (node (lf 13490004103) (lf 3309929) (lf 13490004103) (lf 13490004103)) (node (lf 97318524477583) (lf 1117004865827602448) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344237589254090412032012) (lf 9371900864724097204300) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1135037413527748780) (lf 6051162634893771505672) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 10035389073414974177288) (lf 89620667170844) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 9002839869819446395028) (lf 8264925058224903012382) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134704470319253) (lf 1130538755527983112) (lf 134704470319253) (lf 134704470319253)) (node (lf 140204310421719) (lf 8560081960708442816524) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 10478020865789331144716) (lf 100060793167926) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1400987) (lf 138550008840236) (lf 1400987) (lf 1400987)) (node (lf 14832804045) (lf 1130512368188047382) (lf 14832804045) (lf 14832804045)) (node (lf 8523817025) (lf 6789149499130388987926) (lf 8523817025) (lf 8523817025)))) (node (node (node (lf 1335443) (lf 3195205) (lf 129754720993336) (lf 1335443)) (node (lf 15772016811) (lf 1144052852273938499) (lf 15772016811) (lf 15772016811)) (node (lf 127008023044231) (lf 138550679928886) (lf 127008023044231) (lf 127008023044231)) (node (lf 15638257863) (lf 1130531062973005892) (lf 15638257863) (lf 15638257863))) (node (node (lf 42334217707533) (lf 3187075) (lf 42334217707533) (lf 42334217707533)) (node (lf 8781505959233624260750) (lf 774704902110019612) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8117504253868195217548) (lf 117661971955796) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16577880243) (lf 7674512142180183867400) (lf 16577880243) (lf 16577880243))) (node (node (lf 46731190509587) (lf 783715955963707422) (lf 46731190509587) (lf 46731190509587)) (node (lf 135801968418983) (lf 7822320294045380313118) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038389123694614) (lf 1044920335097200652) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121147497) (lf 6125057700878335901710) (lf 8121147497) (lf 8121147497))) (node (node (lf 14966579343) (lf 117653516083264) (lf 14966579343) (lf 14966579343)) (node (lf 12685058205) (lf 1135002771931004974) (lf 12685058205) (lf 12685058205)) (node (lf 8523603999) (lf 1044925283906158628) (lf 8523603999) (lf 8523603999)) (node (lf 3514795) (lf 7231871364596804927524) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221568645) (lf 3457359) (lf 127557308317776) (lf 13221568645)) (node (lf 97318390292621) (lf 1116987273641295888) (lf 97318390292621) (lf 97318390292621)) (node (lf 57729796874249) (lf 1008922871206674496) (lf 57729796874249) (lf 57729796874249)) (node (lf 136355080093924) (lf 1107994370387132486) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1171471) (lf 107213926793232) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 85767141982236) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 9372081019704308629600) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104933028053) (lf 8560081958509419560968) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 47832447049751) (lf 918841537910636588) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120639543) (lf 783720897457799212) (lf 8120639543) (lf 8120639543)) (node (lf 1007699) (lf 1130504671069667342) (lf 1007699) (lf 1007699)) (node (lf 136905574121656) (lf 8781442890692871716878) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 55528894341157) (lf 112155421147203) (lf 55528894341157) (lf 55528894341157)) (node (lf 8523341855) (lf 123156980039726) (lf 8523341855) (lf 8523341855)) (node (lf 942181) (lf 16845684774) (lf 942181) (lf 942181)) (node (lf 3277077) (lf 114360215797796) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4764917767) (lf 3440987) (lf 4764917767) (lf 4764917767)) (node (lf 8707709974640019669132) (lf 12080021520) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1044949476249731208) (lf 1144024264971239496) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 13429788191944845590604) (lf 16846323828) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86871016292486) (lf 117653516083216) (lf 86871016292486) (lf 86871016292486)) (node (lf 93091568025198314593337364) (lf 8265096193911231774748) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7718232147) (lf 1130504670667014152) (lf 7718232147) (lf 7718232147)) (node (lf 69827109511255) (lf 6789041407241773760524) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1237129) (lf 107214061289518) (lf 1237129) (lf 1237129)) (node (lf 516139) (lf 1008900880973955116) (lf 516139) (lf 516139)) (node (lf 9224371956932425629850) (lf 792718756500865044) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9335178535360133824700) (lf 90169885884436) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 819750800901554310) (lf 138546787237955) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1663171) (lf 9150503893848021368884) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 936845489918836784) (lf 1925283) (lf 1925283)) (node (lf 3522847) (lf 107763280150566) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 114361021104176) (lf 1106053)) (node (lf 7046733833) (lf 1144037463741677664) (lf 7046733833) (lf 7046733833)) (node (lf 8412670172895966150788) (lf 8265060179407863906358) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547813) (lf 1071957876786708536) (lf 16443547813) (lf 16443547813))) (node (node (lf 1006739467) (lf 3309933) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 14227767312) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912724082829) (lf 136353133035596) (lf 114912724082829) (lf 114912724082829)) (node (lf 140203773485231) (lf 7674476113383164837896) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1543675923) (lf 918841536836894748) (lf 1543675923) (lf 1543675923)) (node (lf 31339772698647) (lf 9371729702649489375262) (lf 31339772698647) (lf 31339772698647)) (node (lf 1098999269653364932) (lf 747682759690207244) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 140204310323383) (lf 9002839847275296391180) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 85837127663780156267462668) (lf 12214362166) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1548349) (lf 98967723868206) (lf 1548349) (lf 1548349)) (node (lf 14832738461) (lf 1044920335768289302) (lf 14832738461) (lf 14832738461)) (node (lf 8389402689) (lf 9076590800270807924758) (lf 8389402689) (lf 8389402689)))) (node (node (node (lf 872488965) (lf 3162439) (lf 108864805060676) (lf 872488965)) (node (lf 26941055131685) (lf 819741997224149008) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466154191170060422) (lf 112155421147200) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911015) (lf 1130537660042870852) (lf 16040911015) (lf 16040911015))) (node (node (lf 112710479093899) (lf 3416479) (lf 112710479093899) (lf 112710479093899)) (node (lf 26941189365777) (lf 94568469331996) (lf 26941189365777) (lf 26941189365777)) (node (lf 8707854109071898083468) (lf 136353669906516) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 68727329415253) (lf 6789140484234552836104) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10537312403) (lf 89620801503262) (lf 10537312403) (lf 10537312403)) (node (lf 7010591510958326464662) (lf 1008893184392675358) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553951430) (lf 1071941932861472780) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131065) (lf 8560027918612425900046) (lf 8121131065) (lf 8121131065))) (node (node (lf 1843359) (lf 1335360) (lf 1843359) (lf 1843359)) (node (lf 16980091037) (lf 109962840309806) (lf 16980091037) (lf 16980091037)) (node (lf 17114587351) (lf 1107975678689460260) (lf 17114587351) (lf 17114587351)) (node (lf 3227913) (lf 6789194542823244169252) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11074183301) (lf 3244369) (lf 129757942218856) (lf 11074183301)) (node (lf 103915728511141) (lf 918829986595848208) (lf 103915728511141) (lf 103915728511141)) (node (lf 128107132035271) (lf 1135024762163740736) (lf 128107132035271) (lf 128107132035271)) (node (lf 136355080077512) (lf 16846028880) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 17043571204103) (lf 98960543219728) (lf 17043571204103) (lf 17043571204103)) (node (lf 16308936883) (lf 10469507100) (lf 16308936883) (lf 16308936883)) (node (lf 53331750412305) (lf 698134917183275016) (lf 53331750412305) (lf 53331750412305)) (node (lf 136905641074869) (lf 8560117987306438590472) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 12282159251) (lf 954857689941966892) (lf 12282159251) (lf 12282159251)) (node (lf 8120705081) (lf 9371729710346070769708) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 936833944174329870) (lf 1810635) (lf 1810635)) (node (lf 1007723) (lf 9076626824669780443150) (lf 1007723) (lf 1007723))) (node (node (lf 125905692565637) (lf 13690830915) (lf 125905692565637) (lf 125905692565637)) (node (lf 12819226783) (lf 136351119769646) (lf 12819226783) (lf 12819226783)) (node (lf 106994141370981130044981282) (lf 1130533259983028262) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293463) (lf 134151425392676) (lf 3293463) (lf 3293463)))) (node (node (node (lf 11208302727) (lf 3375457) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 100060793061392) (lf 26941189316623) (lf 26941189316623)) (node (lf 13758980235) (lf 9150593976835685220424) (lf 13758980235) (lf 13758980235)) (node (lf 139104127639757) (lf 1130534363923857512) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 783713206178758790) (lf 1335312) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 99517816152213) (lf 9298167905236374257692) (lf 99517816152213) (lf 99517816152213)) (node (lf 14295916691) (lf 1130512367248523272) (lf 14295916691) (lf 14295916691)) (node (lf 69826975031351) (lf 81373255860236) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1515669) (lf 1135014320159031342) (lf 1515669) (lf 1515669)) (node (lf 1564861) (lf 918828887218683948) (lf 1564861) (lf 1564861)) (node (lf 8389402717) (lf 10403086356) (lf 8389402717) (lf 8389402717)) (node (lf 140204310388959) (lf 7674674278363839266836) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 8486322024707295297670) (lf 14228414548) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 97926681115943860034904130) (lf 117659824472116) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 8929278100447367282850) (lf 1130531061630828592) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3211559) (lf 8781541983078813581350) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 134152230699056) (lf 1597573)) (node (lf 7046897673) (lf 16644595832) (lf 7046897673) (lf 7046897673)) (node (lf 47833655336967) (lf 8265096208204882935862) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449944167) (lf 1130512371275055172) (lf 7449944167) (lf 7449944167))) (node (node (lf 13624270987) (lf 3309935) (lf 13624270987) (lf 13624270987)) (node (lf 131404458746023) (lf 15033171984) (lf 131404458746023) (lf 131404458746023)) (node (lf 130306155323589) (lf 14227767374) (lf 130306155323589) (lf 130306155323589)) (node (lf 139654017663150) (lf 6051171642093026263048) (lf 139654017663150) (lf 139654017663150))) (node (node (lf 12013707411) (lf 10940022812) (lf 12013707411) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 8264961087021922041886) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 9003002017000365523092) (lf 828747552983023628) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 9372063017957968363702) (lf 8560226075896518934540) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 8117414155484147122316) (lf 1144014371850010678) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8389140541) (lf 8264961095818015064110) (lf 8389140541) (lf 8389140541)) (node (lf 6510338127) (lf 1130500274499485732) (lf 6510338127) (lf 6510338127)) (node (lf 3195139) (lf 114359276273686) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1409392645) (lf 3293511) (lf 130855037943876) (lf 1409392645)) (node (lf 59926672416781) (lf 1144001175226662928) (lf 59926672416781) (lf 59926672416781)) (node (lf 57729259987013) (lf 13690830912) (lf 57729259987013) (lf 57729259987013)) (node (lf 9076870068535266164902) (lf 13288562758) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552835717) (lf 3383707) (lf 112711552835717) (lf 112711552835717)) (node (lf 4362477613) (lf 7527082315773431414812) (lf 4362477613) (lf 4362477613)) (node (lf 61028197523471) (lf 9298167937122211463254) (lf 61028197523471) (lf 61028197523471)) (node (lf 68727329169461) (lf 6789149491433807593480) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12147990677) (lf 10603749406) (lf 12147990677) (lf 12147990677)) (node (lf 9076653869361651826838) (lf 1144001175227056158) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568553853078) (lf 698140415144149006) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 136905775554745) (lf 7674593210272011567118) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 319523) (lf 138546787147840) (lf 319523) (lf 319523)) (node (lf 4362592303) (lf 963865983540903982) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 1130504672680280102) (lf 1843297) (lf 1843297)) (node (lf 3211535) (lf 101166076067876) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1006706695) (lf 3539285) (lf 134156257230956) (lf 1006706695)) (node (lf 130304812916909) (lf 1135002771930857488) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912455598217) (lf 16912449600) (lf 114912455598217) (lf 114912455598217)) (node (lf 16040960235) (lf 1107999867945271376) (lf 16040960235) (lf 16040960235))) (node (node (lf 43433863553039) (lf 4496818192) (lf 43433863553039) (lf 43433863553039)) (node (lf 1482805) (lf 7527172387765978988572) (lf 1482805) (lf 1482805)) (node (lf 12396576851988690042896) (lf 1130484879457419272) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 134705544077493) (lf 8560226073697495678984) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 14429708439) (lf 13087637548) (lf 14429708439) (lf 14429708439)) (node (lf 16711622839) (lf 9150395803058917769260) (lf 16711622839) (lf 16711622839)) (node (lf 1827019) (lf 1130531059349127182) (lf 1827019) (lf 1827019)) (node (lf 2056427) (lf 114358739402766) (lf 2056427) (lf 2056427))) (node (node (lf 1026919682161262724) (lf 1144026466477916236) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 4362543153) (lf 100067638165556) (lf 4362543153) (lf 4362543153)) (node (lf 1876163) (lf 1130537658029604902) (lf 1876163) (lf 1876163)) (node (lf 3473693) (lf 96768163708966) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 13355835527) (lf 13355835527)) (node (lf 91276186993368266130636814) (lf 5235015696) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388921925) (lf 9298276015816687157320) (lf 44535388921925) (lf 44535388921925)) (node (lf 139104127590573) (lf 1071986464089030764) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854089) (lf 138546787147792) (lf 26939175854089) (lf 26939175854089)) (node (lf 101716973625493) (lf 139648446742556) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 16845438984) (lf 1744981) (lf 1744981)) (node (lf 136905775538391) (lf 7305649320498383061004) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 237595) (lf 12080930868) (lf 237595) (lf 237595)) (node (lf 2056381) (lf 9150503889449974857772) (lf 2056381) (lf 2056381)) (node (lf 6241820701) (lf 738675561106538518) (lf 6241820701) (lf 6241820701)) (node (lf 1148555360443678910) (lf 9002947938064399990804) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 7046750245) (lf 1135023662652096579) (lf 7046750245) (lf 7046750245)) (node (lf 97926681115943859833552900) (lf 136351522422836) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1130534360165761072) (lf 7047258181) (lf 7047258181)) (node (lf 3457325) (lf 127554489745446) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597575) (lf 3506497) (lf 114361557975096) (lf 1597575)) (node (lf 11745468587) (lf 17046986878) (lf 11745468587) (lf 11745468587)) (node (lf 98531217821732469624815622) (lf 9150593966940080570422) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7986798663) (lf 13154607172) (lf 7986798663) (lf 7986798663))) (node (node (lf 42332338626571) (lf 3309941) (lf 42332338626571) (lf 42332338626571)) (node (lf 8781505959783715651750) (lf 1135043453861691408) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306960629957) (lf 16643981390) (lf 130306960629957) (lf 130306960629957)) (node (lf 16577896691) (lf 7674485120582419595272) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161436819) (lf 1134992876326379548) (lf 14161436819) (lf 14161436819)) (node (lf 135802505339063) (lf 963857187447767070) (lf 135802505339063) (lf 135802505339063)) (node (lf 65426780905495) (lf 1130512367516958732) (lf 65426780905495) (lf 65426780905495)) (node (lf 9372058511608756486326) (lf 6493920524759159963662) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 10551960982613777399830) (lf 5235040320) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094009373) (lf 95662746632238) (lf 4094009373) (lf 4094009373)) (node (lf 8523604055) (lf 891802896575283236) (lf 8523604055) (lf 8523604055)) (node (lf 3318163) (lf 134150485868566) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 3457357) (lf 127556637229126) (lf 4630814725)) (node (lf 90673421184014633310388236) (lf 900814488306286608) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 57729259986953) (lf 117653516173376) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282196222757368004680) (lf 1130533262130511942) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 918828891447050372) (lf 89620666875920) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879694508) (lf 819740899323330588) (lf 11879694508) (lf 11879694508)) (node (lf 100949364644900102929465358) (lf 136354475212896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 136905641320629) (lf 8560036922513145774088) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 14295670933) (lf 878297596391964716) (lf 14295670933) (lf 14295670933)) (node (lf 3825655861) (lf 9298167906335885885470) (lf 3825655861) (lf 3825655861)) (node (lf 761931) (lf 792718756098211854) (lf 761931) (lf 761931)) (node (lf 1121531563521933496) (lf 6789194530728616263694) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1466531) (lf 918844288233209928) (lf 1466531) (lf 1466531)) (node (lf 4228309023) (lf 1135002771931119662) (lf 4228309023) (lf 4228309023)) (node (lf 15101305041) (lf 1130512369261789222) (lf 15101305041) (lf 15101305041)) (node (lf 3457297) (lf 108862657576996) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1543626759) (lf 3473751) (lf 1543626759) (lf 1543626759)) (node (lf 6936768500368374268044) (lf 918833285130780688) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 936859236700815496) (lf 918844280381472840) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16040943787) (lf 16846258284) (lf 16040943787) (lf 16040943787))) (node (node (lf 81605370723237347941498886) (lf 5235040272) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64325255864341) (lf 8265060165114212745244) (lf 64325255864341) (lf 64325255864341)) (node (lf 15034097868) (lf 1130494775062216712) (lf 15034097868) (lf 15034097868)) (node (lf 9150688575524852891828) (lf 134149546344456) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 118209782145171) (lf 918829992434565166) (lf 118209782145171) (lf 118209782145171)) (node (lf 499763) (lf 918828887084367916) (lf 499763) (lf 499763)) (node (lf 2056403) (lf 1098963530759962638) (lf 2056403) (lf 2056403)) (node (lf 1139548161054703836) (lf 134149948997646) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 56628540203047) (lf 1335374) (lf 56628540203047) (lf 56628540203047)) (node (lf 614467) (lf 12080119860) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 882802294390292528) (lf 1892547) (lf 1892547)) (node (lf 3408159) (lf 7674674288259443916838) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 91277957943850287122137102) (lf 954873077803057168) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 44535388872717) (lf 8265096220299510841420) (lf 44535388872717) (lf 44535388872717)) (node (lf 1135037413930598572) (lf 1108016360619688046) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 44531361882121) (lf 774708756574732316) (lf 44531361882121) (lf 44531361882121)) (node (lf 134702322458773) (lf 6715398556030482104350) (lf 134702322458773) (lf 134702322458773)) (node (lf 12544308438262509879316) (lf 1071941932593037320) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 140204444672183) (lf 7674593209172499939340) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 1302683) (lf 100066497396790) (lf 1302683) (lf 1302683)) (node (lf 2056383) (lf 117659287601196) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 1130500273559961622) (lf 15101305045) (lf 15101305045)) (node (lf 8523849849) (lf 134150351650836) (lf 8523849849) (lf 8523849849))) (node (node (lf 3825524745) (lf 14362894422) (lf 3825524745) (lf 3825524745)) (node (lf 125908377215173) (lf 9372062981116543303732) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 891813891691561016) (lf 15906709733) (lf 15906709733)) (node (lf 3506479) (lf 7674674293757002055728) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 286725) (lf 3424567) (lf 9076626843361478115376) (lf 286725)) (node (lf 7046832165) (lf 15033983072) (lf 7046832165) (lf 7046832165)) (node (lf 7822338331541218279556) (lf 8265042165009354391606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676933) (lf 1044936279022436408) (lf 15906676933) (lf 15906676933))) (node (node (lf 13490004101) (lf 3195245) (lf 13490004101) (lf 13490004101)) (node (lf 131403519221927) (lf 1135019264605519888) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344827939109294114947084) (lf 117661435084876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1957999) (lf 6124949611188743929864) (lf 1957999) (lf 1957999))) (node (node (lf 10035389090457605750796) (lf 85766403784732) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 9002857885867424645268) (lf 95668115193886) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134705007206597) (lf 698136016963354636) (lf 134705007206597) (lf 134705007206597)) (node (lf 140204310421687) (lf 7674674273965792755724) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 10478164980977407000588) (lf 107214598160438) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 2056363) (lf 139649520484396) (lf 2056363) (lf 2056363)) (node (lf 16980353237) (lf 936833944711200790) (lf 16980353237) (lf 16980353237)) (node (lf 8523620417) (lf 91269531746326) (lf 8523620417) (lf 8523620417)))) (node (node (node (lf 1597587) (lf 3227973) (lf 130854232637496) (lf 1597587)) (node (lf 15771984011) (lf 810733698323546128) (lf 15771984011) (lf 15771984011)) (node (lf 1035945575462789314) (lf 139650191573046) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 15638257831) (lf 1130533261996294212) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3219847) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450033) (lf 7527046286976412385308) (lf 1450033) (lf 1450033)) (node (lf 8707800064226900869260) (lf 9150548947436481200212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9224480056519836713138) (lf 9002677715489687502856) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190509573) (lf 89620801388574) (lf 46731190509573) (lf 46731190509573)) (node (lf 135801968418967) (lf 109961766567966) (lf 135801968418967) (lf 135801968418967)) (node (lf 135804116164807) (lf 1130531059214909452) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147449) (lf 6493992582353198022670) (lf 8121147449) (lf 8121147449))) (node (node (lf 8191210140077751713934) (lf 123156241842240) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16980091061) (lf 1144009971319963694) (lf 16980091061) (lf 16980091061)) (node (lf 15101321431) (lf 1062939682415673380) (lf 15101321431) (lf 15101321431)) (node (lf 3547567) (lf 7305658340891777351716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10000375941) (lf 3539279) (lf 129756331606096) (lf 10000375941)) (node (lf 95119232770189) (lf 819750793317302288) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912455614661) (lf 14227767360) (lf 114912455614661) (lf 114912455614661)) (node (lf 128108541542600) (lf 1130538759688732742) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 17043571204107) (lf 95668450738192) (lf 17043571204107) (lf 17043571204107)) (node (lf 3691421747) (lf 954848888547180572) (lf 3691421747) (lf 3691421747)) (node (lf 44535523155985) (lf 138555109113976) (lf 44535523155985) (lf 44535523155985)) (node (lf 139104933028021) (lf 9002803816279254106120) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10256632915856606773254) (lf 94568939372588) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362543157) (lf 7527055302971760164908) (lf 4362543157) (lf 4362543157)) (node (lf 104576584825608356753915930) (lf 882790748645785614) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1024123) (lf 9002803819577788989454) (lf 1024123) (lf 1024123))) (node (node (lf 88255274414894044026257412) (lf 954875276826345507) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12819292335) (lf 9150593962542034059310) (lf 12819292335) (lf 12819292335)) (node (lf 827459) (lf 1044926383417786406) (lf 827459) (lf 827459)) (node (lf 3162391) (lf 127554355527716) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4765048839) (lf 3473755) (lf 4765048839) (lf 4765048839)) (node (lf 8707709976289488437388) (lf 1116991671687872528) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1663051) (lf 116561655005256) (lf 1663051) (lf 1663051)) (node (lf 13429720636300764741676) (lf 16846340214) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 95667109314694) (lf 123156241842192) (lf 95667109314694) (lf 95667109314694)) (node (lf 93091568025196665124454420) (lf 116558702215196) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 5839151123) (lf 882790748243132424) (lf 5839151123) (lf 5839151123)) (node (lf 69827109511223) (lf 7674485122781442850828) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 1515671) (lf 11678277678) (lf 1515671) (lf 1515671)) (node (lf 1007679) (lf 11543248940) (lf 1007679) (lf 1007679)) (node (lf 1810525) (lf 891797948303196180) (lf 1810525) (lf 1810525)) (node (lf 2089087) (lf 91269397528596) (lf 2089087) (lf 2089087))) (node (node (lf 1035927981531652258) (lf 138551552344142) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1728707) (lf 12080234548) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 11812429872) (lf 1990851) (lf 1990851)) (node (lf 3178789) (lf 7674737338654227218470) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8560226095687728234544) (lf 1138821)) (node (lf 3825606665) (lf 16643981347) (lf 3825606665) (lf 3825606665)) (node (lf 1630279) (lf 112162400469046) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1130534360702631992) (lf 15369543845) (lf 15369543845))) (node (node (lf 9597722763) (lf 3162479) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 1117009263874179088) (lf 96218744414351) (lf 96218744414351)) (node (lf 130305886871749) (lf 138552156323916) (lf 130305886871749) (lf 130305886871749)) (node (lf 140203773452463) (lf 76974940848136) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3422740499) (lf 89620667285532) (lf 3422740499) (lf 3422740499)) (node (lf 65424767508519) (lf 98966650126366) (lf 65424767508519) (lf 65424767508519)) (node (lf 990909030104334484) (lf 1130494775330652172) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 140204310192311) (lf 107761535320076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 10537312397) (lf 13087719478) (lf 10537312397) (lf 10537312397)) (node (lf 4362575925) (lf 7379517380278345973806) (lf 4362575925) (lf 4362575925)) (node (lf 16980353181) (lf 747687708499165220) (lf 16980353181) (lf 16980353181)) (node (lf 8120967233) (lf 101165136543766) (lf 8120967233) (lf 8120967233)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 114362363281476) (lf 1409359877)) (node (lf 24741897609229) (lf 900806791724777488) (lf 24741897609229) (lf 24741897609229)) (node (lf 1035945575395639430) (lf 954875276826345536) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781959) (lf 1130538759554515012) (lf 16577781959) (lf 16577781959))) (node (node (lf 112711552835723) (lf 3441021) (lf 112711552835723) (lf 112711552835723)) (node (lf 4362477615) (lf 9150359765465805717532) (lf 4362477615) (lf 4362477615)) (node (lf 61028331806791) (lf 138552693194836) (lf 61028331806791) (lf 61028331806791)) (node (lf 68727597867093) (lf 90169080578056) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12147925139) (lf 954849988058832926) (lf 12147925139) (lf 12147925139)) (node (lf 9076653869361651925158) (lf 10603839518) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999917328870719638) (lf 1107970729880502284) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528306077753) (lf 8781388847497343172622) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1843357) (lf 548928) (lf 1843357) (lf 1843357)) (node (lf 1135011022027194524) (lf 9298059828740921819182) (lf 1135011022027194524) (lf 1135011022027194524)) (node (lf 14967038111) (lf 792724804284579878) (lf 14967038111) (lf 14967038111)) (node (lf 3326217) (lf 96768029491236) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221666949) (lf 3375445) (lf 134155988795496) (lf 13221666949)) (node (lf 97318390243469) (lf 95662746484752) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912455614601) (lf 15033172032) (lf 114912455614601) (lf 114912455614601)) (node (lf 1925227) (lf 1044949473161969744) (lf 1925227) (lf 1925227))) (node (node (lf 25839664226311) (lf 100066497314832) (lf 25839664226311) (lf 25839664226311)) (node (lf 12282388627) (lf 1116978477548437532) (lf 12282388627) (lf 12282388627)) (node (lf 44535388905489) (lf 1130480481410842632) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104664461525) (lf 107761266884616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 14429642899) (lf 1008900880973979692) (lf 14429642899) (lf 14429642899)) (node (lf 11511308769138242404404) (lf 810742495222071340) (lf 11511308769138242404404) (lf 11511308769138242404404)) (node (lf 2056413) (lf 10403037198) (lf 2056413) (lf 2056413)) (node (lf 2072827) (lf 107761669537806) (lf 2072827) (lf 2072827))) (node (node (lf 810742502000967812) (lf 13691805772) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 17114325167) (lf 138550143057966) (lf 17114325167) (lf 17114325167)) (node (lf 1892581) (lf 1071947981182058534) (lf 1892581) (lf 1892581)) (node (lf 3375389) (lf 135250937036836) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3408225) (lf 13355786375) (lf 13355786375)) (node (lf 61026184060967) (lf 12214255632) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 136352864600136) (lf 15772246155) (lf 15772246155)) (node (lf 139104127639725) (lf 1130537662458789992) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9346855575561) (lf 548880) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702322573477) (lf 9371954881531346681884) (lf 134702322573477) (lf 134702322573477)) (node (lf 16309215443) (lf 936833943771676680) (lf 16309215443) (lf 16309215443)) (node (lf 113038991888536552793096246) (lf 82472767504396) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 12416360585) (lf 98960543318068) (lf 12416360585) (lf 12416360585)) (node (lf 1548467) (lf 7822338316140471222316) (lf 1548467) (lf 1548467)) (node (lf 6510321693) (lf 16845537300) (lf 6510321693) (lf 6510321693)) (node (lf 140204310388927) (lf 101165002326036) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3288653861) (lf 14227767363) (lf 3288653861) (lf 3288653861)) (node (lf 97926090784102505085681668) (lf 123157382692916) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1876069) (lf 1062946279485440048) (lf 1876069) (lf 1876069)) (node (lf 3326247) (lf 114360350015526) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1138823) (lf 3408193) (lf 135251742343216) (lf 1138823)) (node (lf 10920940896786848202760) (lf 16912769148) (lf 10920940896786848202760) (lf 10920940896786848202760)) (node (lf 56630687948871) (lf 116560447045686) (lf 56630687948871) (lf 56630687948871)) (node (lf 7047274567) (lf 936856485035114564) (lf 7047274567) (lf 7047274567))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 16643981328) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912724033677) (lf 14362001486) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017630382) (lf 6124958618387998687240) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 14161191059) (lf 10469531676) (lf 14161191059) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 100066161770526) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269653250196) (lf 882790748511567884) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9372063017957968232630) (lf 127552744914956) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 1302559) (lf 112161125400640) (lf 1302559) (lf 1302559)) (node (lf 4094074925) (lf 100067235512366) (lf 4094074925) (lf 4094074925)) (node (lf 8523620447) (lf 828752501791981604) (lf 8523620447) (lf 8523620447)) (node (lf 3219847) (lf 9076734915458884042774) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630618117) (lf 3342663) (lf 134153572876356) (lf 4630618117)) (node (lf 59926403915789) (lf 783720896249823248) (lf 59926403915789) (lf 59926403915789)) (node (lf 40136939708425) (lf 1117004865827602496) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 16845946950) (lf 1908841) (lf 1908841))) (node (node (lf 112711552966797) (lf 3473791) (lf 112711552966797) (lf 112711552966797)) (node (lf 3288702993) (lf 98966515908636) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465414) (lf 136353804124246) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 112434528969722038816768052) (lf 7305658325498614562824) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14295474325) (lf 13087522846) (lf 14295474325) (lf 14295474325)) (node (lf 9076653868811560468630) (lf 116558836432926) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9076798001593970114710) (lf 738675560569667598) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775456441) (lf 91268994875406) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1351843) (lf 139648916504640) (lf 1351843) (lf 1351843)) (node (lf 4362592287) (lf 1008901980485697582) (lf 4362592287) (lf 4362592287)) (node (lf 6510321745) (lf 882796796832153638) (lf 6510321745) (lf 6510321745)) (node (lf 3244303) (lf 8560118002699601379364) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1543577607) (lf 3359063) (lf 135256305746036) (lf 1543577607)) (node (lf 130304007577741) (lf 1144009971319816208) (lf 130304007577741) (lf 130304007577741)) (node (lf 128106595131529) (lf 17046683712) (lf 128106595131529) (lf 128106595131529)) (node (lf 15906726091) (lf 15570526312) (lf 15906726091) (lf 15906726091))) (node (node (lf 25840603750411) (lf 112155286855696) (lf 25840603750411) (lf 25840603750411)) (node (lf 29140480991253) (lf 109961632350236) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396644407632502259728) (lf 738675560167014408) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9298276040563618513108) (lf 127552476479496) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12282159239) (lf 1135001672419401772) (lf 12282159239) (lf 12282159239)) (node (lf 16711622837) (lf 7527091331768779194412) (lf 16711622837) (lf 16711622837)) (node (lf 2056415) (lf 1062934733740933134) (lf 2056415) (lf 2056415)) (node (lf 2072701) (lf 9002947934765865107470) (lf 2072701) (lf 2072701))) (node (node (lf 8412526040113556504708) (lf 116559171977294) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11806208975238779568176) (lf 918833285130879028) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1876131) (lf 1130538757541249062) (lf 1876131) (lf 1876131)) (node (lf 3490077) (lf 8560081975002093977638) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943850287122169894) (lf 524304) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162635) (lf 9372062992111659581512) (lf 59928820162635) (lf 59928820162635)) (node (lf 130307497500845) (lf 1130534364192292972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898505) (lf 139648916504592) (lf 44531361898505) (lf 44531361898505)) (node (lf 134702591025317) (lf 9372080982320913285148) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 1044920334828765192) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775538359) (lf 90169349013516) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 253979) (lf 12080144436) (lf 253979) (lf 253979)) (node (lf 1564851) (lf 9371864818334892130348) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 747682760361295894) (lf 8389369933) (lf 8389369933)) (node (lf 1148555360443547838) (lf 127553281785876) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 3825606695) (lf 1135023667417153620) (lf 3825606695) (lf 3825606695)) (node (lf 117111747322053) (lf 138550545711156) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 1130538758212337712) (lf 7315693637) (lf 7315693637)) (node (lf 3359023) (lf 129753513033766) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 8560226100085774745656) (lf 1204363)) (node (lf 11611234443) (lf 17046683715) (lf 11611234443) (lf 11611234443)) (node (lf 127008023060679) (lf 9298167919530025418806) (lf 127008023060679) (lf 127008023060679)) (node (lf 6912794663) (lf 13154345028) (lf 6912794663) (lf 6912794663))) (node (node (lf 24740957888523) (lf 3252619) (lf 24740957888523) (lf 24740957888523)) (node (lf 8781442908838841073806) (lf 86871887822876) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 121509793800333) (lf 16912449614) (lf 121509793800333) (lf 121509793800333)) (node (lf 16443662547) (lf 78074452492296) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 1144000075715338268) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107859607) (lf 10603724830) (lf 101717107859607) (lf 101717107859607)) (node (lf 12618104422856248672326) (lf 936833944040112140) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2039929) (lf 6789068429939049660430) (lf 2039929) (lf 2039929))) (node (node (lf 10551960982613777399822) (lf 13086867520) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389107757) (lf 963865983540789294) (lf 8389107757) (lf 8389107757)) (node (lf 6376054815) (lf 1130512369127571492) (lf 6376054815) (lf 6376054815)) (node (lf 3326211) (lf 135249997512726) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3539277) (lf 130855172161606) (lf 9463472261)) (node (lf 90673421238059478307651596) (lf 918828887084204048) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 57729796874309) (lf 639040) (lf 57729796874309) (lf 57729796874309)) (node (lf 136904835915977) (lf 1130534361642156102) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 918828892453707914) (lf 85766403489808) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 11879694508) (lf 8264961085922410414108) (lf 11879694508) (lf 11879694508)) (node (lf 100949364644900102929432590) (lf 138553498501216) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576213) (lf 6789194527430081380360) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7822230220957683957892) (lf 819749701120606252) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 66524279136309) (lf 136350046027806) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007709) (lf 792711607997562894) (lf 1007709) (lf 1007709)) (node (lf 136905708437688) (lf 7674638246268285353998) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1351717) (lf 13422362691) (lf 1351717) (lf 1351717)) (node (lf 8523341879) (lf 1144009971320078382) (lf 8523341879) (lf 8523341879)) (node (lf 123709958095056) (lf 936839992360697894) (lf 123709958095056) (lf 123709958095056)) (node (lf 3490065) (lf 8560181053094384680996) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2617368583) (lf 3539287) (lf 2617368583) (lf 2617368583)) (node (lf 8707709976289488486564) (lf 98961281417232) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8560226109437932765320) (lf 112163608428616) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9224444023324234301610) (lf 15973179502) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 96217938911371) (lf 13086867472) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987297813) (lf 112160655638556) (lf 64324987297813) (lf 64324987297813)) (node (lf 15034097864) (lf 792718755695558664) (lf 15034097864) (lf 15034097864)) (node (lf 9298262528114529304756) (lf 135249057988616) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 118209782145159) (lf 918841538044854318) (lf 118209782145159) (lf 118209782145159)) (node (lf 499755) (lf 94563235004460) (lf 499755) (lf 499755)) (node (lf 1728667) (lf 1107970730014720014) (lf 1728667) (lf 1728667)) (node (lf 1139548161054703804) (lf 135249460641806) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 88859811120685952352403462) (lf 639043) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 680003) (lf 7527172400960118521908) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1130511270421233712) (lf 1892515) (lf 1892515)) (node (lf 3440927) (lf 101166210285606) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3178857) (lf 1122313) (lf 1122313)) (node (lf 97318524510375) (lf 1008916274136809488) (lf 97318524510375) (lf 97318524510375)) (node (lf 59928820162573) (lf 116561923440716) (lf 59928820162573) (lf 59928820162573)) (node (lf 1067481769849749676) (lf 1130538762373087342) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 44533509398541) (lf 878296495806578716) (lf 44533509398541) (lf 44533509398541)) (node (lf 6936804533563976614036) (lf 783713200876404766) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 1130534357481406472) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 136905775440087) (lf 6789194529629104635916) (lf 136905775440087) (lf 136905775440087))) (node (node (lf 1269907) (lf 100060054945846) (lf 1269907) (lf 1269907)) (node (lf 1466539) (lf 123156845821996) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 1130504671606538262) (lf 15101305037) (lf 15101305037)) (node (lf 8523849825) (lf 90170020102166) (lf 8523849825) (lf 8523849825))) (node (node (lf 7046897703) (lf 1135024762163740739) (lf 7046897703) (lf 7046897703)) (node (lf 117111478853765) (lf 1008906378532094006) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 1130512370469748792) (lf 16443580645) (lf 16443580645)) (node (lf 3522863) (lf 101166881374256) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 286739) (lf 3211577) (lf 107763951239216) (lf 286739)) (node (lf 3825508361) (lf 1135030262339436640) (lf 3825508361) (lf 3825508361)) (node (lf 8412634141899923931268) (lf 109963377180726) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1130531062167699512) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960357789828) (lf 3244397) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015240155279) (lf 638992) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912724082885) (lf 123158993305676) (lf 114912724082885) (lf 114912724082885)) (node (lf 69826438094895) (lf 6493884492663606050824) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 10035389090457605750792) (lf 918823944650850332) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1499191) (lf 9150368773764572102686) (lf 1499191) (lf 1499191)) (node (lf 121510330671253) (lf 698139315498287116) (lf 121510330671253) (lf 121510330671253)) (node (lf 135805995245751) (lf 101164465455116) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 10478164998020038606868) (lf 954863187500105782) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2056347) (lf 7379508373079091216430) (lf 2056347) (lf 2056347)) (node (lf 14832803997) (lf 10403102742) (lf 14832803997) (lf 14832803997)) (node (lf 8389599329) (lf 6789194535126662774806) (lf 8389599329) (lf 8389599329)))) (node (node (node (lf 7158066364012550996100) (lf 3260741) (lf 134152767569976) (lf 7158066364012550996100)) (node (lf 8633859947400709554314) (lf 10469212176) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 963880284776317062) (lf 13422362688) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16577847527) (lf 1071964473856475204) (lf 16577847527) (lf 16577847527))) (node (node (lf 81000834017446539126980612) (lf 3375485) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 774704903049543708) (lf 3288719405) (lf 3288719405)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 86865915412510) (lf 46732801187861) (lf 46732801187861)) (node (lf 135802505322663) (lf 112160789856286) (lf 135802505322663) (lf 135802505322663)) (node (lf 135804653068487) (lf 1062934733606715404) (lf 135804653068487) (lf 135804653068487)) (node (lf 66528440295481) (lf 7305649321597894688782) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1302685) (lf 123158389325888) (lf 1302685) (lf 1302685)) (node (lf 12684992669) (lf 900815588220796974) (lf 12684992669) (lf 12684992669)) (node (lf 17114603743) (lf 1130533259848810532) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 91270471270436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11074117765) (lf 3178833) (lf 130855843250256) (lf 11074117765)) (node (lf 130303739125925) (lf 95661806960656) (lf 130303739125925) (lf 130303739125925)) (node (lf 128106595147973) (lf 1135023662652096576) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 13959913552) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 25839664226315) (lf 95662008287248) (lf 25839664226315) (lf 25839664226315)) (node (lf 12282405043) (lf 963856087936139292) (lf 12282405043) (lf 12282405043)) (node (lf 53331750412361) (lf 139654620758136) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905641205973) (lf 7674674271766769500168) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10256777044238822162438) (lf 94563235029036) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 66524816023605) (lf 783720898397323308) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827037) (lf 1130511268139532302) (lf 1827037) (lf 1827037)) (node (lf 1040507) (lf 7674674275065304383502) (lf 1040507) (lf 1040507))) (node (node (lf 99517413499013) (lf 1008918473160097859) (lf 99517413499013) (lf 99517413499013)) (node (lf 12819292319) (lf 9298167915131978907694) (lf 12819292319) (lf 12819292319)) (node (lf 843811) (lf 1130531060959739942) (lf 843811) (lf 843811)) (node (lf 3211543) (lf 129753378816036) (lf 3211543) (lf 3211543)))) (node (node (node (lf 9597689991) (lf 3539291) (lf 9597689991) (lf 9597689991)) (node (lf 1433647) (lf 1135006070465789968) (lf 1433647) (lf 1433647)) (node (lf 5302231115) (lf 117661166649416) (lf 5302231115) (lf 5302231115)) (node (lf 13429788191944845393964) (lf 1130533264412213352) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 95668115988618) (lf 123151745310736) (lf 95668115988618) (lf 95668115988618)) (node (lf 101716973740197) (lf 117658213859356) (lf 101716973740197) (lf 101716973740197)) (node (lf 14430150867) (lf 1130511267736879112) (lf 14430150867) (lf 14430150867)) (node (lf 66528440148023) (lf 78074720927756) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 12416376969) (lf 13087653934) (lf 12416376969) (lf 12416376969)) (node (lf 417835) (lf 7527172396562072010796) (lf 417835) (lf 417835)) (node (lf 6510321749) (lf 1130512368053829652) (lf 6510321749) (lf 6510321749)) (node (lf 8523800687) (lf 7674638249566820237332) (lf 8523800687) (lf 8523800687))) (node (node (lf 1035923583015338118) (lf 139651063988302) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613893) (lf 1116991671688085556) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 16845766704) (lf 1990819) (lf 1990819)) (node (lf 3195173) (lf 108862791794726) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 9002947953457562779696) (lf 1204357)) (node (lf 7046897713) (lf 16644333688) (lf 7046897713) (lf 7046897713)) (node (lf 47834058006599) (lf 1008906378532208694) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041038983332) (lf 1130538758749208632) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13624254603) (lf 3244399) (lf 13624254603) (lf 13624254603)) (node (lf 131403384971431) (lf 1135023662652096528) (lf 131403384971431) (lf 131403384971431)) (node (lf 112713566560397) (lf 139651667968076) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663206) (lf 8559919828922833928200) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 82814444134824463330082835) (lf 85767142006812) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 65424767508503) (lf 819741998834958366) (lf 65424767508503) (lf 65424767508503)) (node (lf 1098999269653364884) (lf 792718755963994124) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 135805189939383) (lf 108861046964236) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 12684861581) (lf 1116992771199623222) (lf 12684861581) (lf 12684861581)) (node (lf 4362575917) (lf 819750794927980590) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 1130494776941264932) (lf 1826911) (lf 1826911)) (node (lf 3162371) (lf 107762206408726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483101701) (lf 3227975) (lf 127556503011396) (lf 2483101701)) (node (lf 26941055082509) (lf 86866653331472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 963882476215304256) (lf 1646665) (lf 1646665)) (node (lf 16577781927) (lf 936857584546742342) (lf 16577781927) (lf 16577781927))) (node (node (lf 95118293049477) (lf 3539325) (lf 95118293049477) (lf 95118293049477)) (node (lf 3288719377) (lf 783712101364776988) (lf 3288719377) (lf 3288719377)) (node (lf 44535523106831) (lf 139652204838996) (lf 44535523106831) (lf 44535523106831)) (node (lf 68727597867061) (lf 8560027915313891016712) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14295408787) (lf 1008893184392585246) (lf 14295408787) (lf 14295408787)) (node (lf 9076653869361651925142) (lf 1116979577060179998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568553951382) (lf 1130538755796418572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8121032761) (lf 6494001589552452780046) (lf 8121032761) (lf 8121032761))) (node (node (lf 15033680028) (lf 1597504) (lf 15033680028) (lf 15033680028)) (node (lf 1564735) (lf 9371846805035894243374) (lf 1564735) (lf 1564735)) (node (lf 17114587295) (lf 1130500274633703462) (lf 17114587295) (lf 17114587295)) (node (lf 3195149) (lf 8560081973902582349860) (lf 3195149) (lf 3195149)))) (node (node (node (lf 13221798021) (lf 3391829) (lf 135255500439656) (lf 13221798021)) (node (lf 130304007577765) (lf 954858784151683088) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595147913) (lf 1135030259721961536) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449976939) (lf 1071971070926241872) (lf 7449976939) (lf 7449976939))) (node (node (lf 25840603766799) (lf 100060054863888) (lf 25840603766799) (lf 25840603766799)) (node (lf 16308953267) (lf 1134992876326354972) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 698136016694919176) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104664461493) (lf 108860778528776) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10671546503) (lf 11544059948) (lf 10671546503) (lf 10671546503)) (node (lf 12416639157) (lf 7527082324569524437036) (lf 12416639157) (lf 12416639157)) (node (lf 1810587) (lf 16845488142) (lf 1810587) (lf 1810587)) (node (lf 2089211) (lf 108861181181966) (lf 2089211) (lf 2089211))) (node (node (lf 1026919682631049378) (lf 1117004865827602499) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 17114325151) (lf 139649654702126) (lf 17114325151) (lf 17114325151)) (node (lf 1925349) (lf 1130534359494672422) (lf 1925349) (lf 1925349)) (node (lf 3391773) (lf 6789194543922755797030) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10134610055) (lf 3473761) (lf 10134610055) (lf 10134610055)) (node (lf 61026184060943) (lf 1116992771199516688) (lf 61026184060943) (lf 61026184060943)) (node (lf 1053954476615417994) (lf 138551887888456) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 130307900154029) (lf 1108013062084804712) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 26939175854093) (lf 1597456) (lf 26939175854093) (lf 26939175854093)) (node (lf 134702322573461) (lf 136349911810076) (lf 134702322573461) (lf 134702322573461)) (node (lf 14430134419) (lf 10402988040) (lf 14430134419) (lf 14430134419)) (node (lf 113039213249465437307715638) (lf 6493992581253686394892) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 1515657) (lf 107214463942708) (lf 1515657) (lf 1515657)) (node (lf 1548459) (lf 8265060173910305767468) (lf 1548459) (lf 1548459)) (node (lf 6241820749) (lf 1044920335634071572) (lf 6241820749) (lf 6241820749)) (node (lf 140204310257855) (lf 107762072190996) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 3825524773) (lf 14228676692) (lf 3825524773) (lf 3825524773)) (node (lf 97926681079912863791333380) (lf 9298167918430513791028) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 1130533260654116912) (lf 7315726437) (lf 7315726437)) (node (lf 3375401) (lf 8560226090190170095654) (lf 3375401) (lf 3375401))))) (node (node (node (node (lf 1204359) (lf 3440961) (lf 107764488110136) (lf 1204359)) (node (lf 1400875) (lf 16912449603) (lf 1400875) (lf 1400875)) (node (lf 47834057990151) (lf 117659958689846) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 1130517868833275972) (lf 7047274535) (lf 7047274535))) (node (node (lf 1155085) (lf 3359091) (lf 1155085) (lf 1155085)) (node (lf 131404458745999) (lf 16912449552) (lf 131404458745999) (lf 131404458745999)) (node (lf 121510062301325) (lf 15033172046) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986913395) (lf 6493893499862860808200) (lf 7986913395) (lf 7986913395))) (node (node (lf 12013723795) (lf 13087506460) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 9371765731446508404766) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1130511268005314572) (lf 1761367) (lf 1761367)) (node (lf 9150697582724241866934) (lf 129751768203276) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10551816850382935736334) (lf 112155286855744) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 4094074909) (lf 900815587818078254) (lf 4094074909) (lf 4094074909)) (node (lf 6510338079) (lf 1130504672546062372) (lf 6510338079) (lf 6510338079)) (node (lf 3260675) (lf 127553416003606) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2483200005) (lf 3375437) (lf 135253084520516) (lf 2483200005)) (node (lf 90671650296583557193433100) (lf 810742494416699408) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57729796874311) (lf 1135019264605519936) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 1044943975603830854) (lf 7047258185) (lf 7047258185))) (node (node (lf 774704907278172292) (lf 3506559) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 35737416605713) (lf 9150395794262824747036) (lf 35737416605713) (lf 35737416605713)) (node (lf 100948774286038799349235726) (lf 138552827412566) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104933028083) (lf 7674593206973476683784) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 12147925125) (lf 1134993975838007326) (lf 12147925125) (lf 12147925125)) (node (lf 1515577) (lf 117658348077086) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 747682759824424974) (lf 778333) (lf 778333)) (node (lf 136905641238713) (lf 8560036925811680657422) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 1368227) (lf 139646432993344) (lf 1368227) (lf 1368227)) (node (lf 8523358271) (lf 11677581358) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 1130511269750145062) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3375377) (lf 9002839860469435924516) (lf 3375377) (lf 3375377)))) (node (node (node (lf 2617319431) (lf 3408215) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 819754091852234768) (lf 130304812884133) (lf 130304812884133)) (node (lf 128107132035209) (lf 1135043453861691456) (lf 128107132035209) (lf 128107132035209)) (node (lf 15906726059) (lf 16846225512) (lf 15906726059) (lf 15906726059))) (node (node (lf 43432789794827) (lf 112163272884240) (lf 43432789794827) (lf 43432789794827)) (node (lf 31339638464533) (lf 9298059818845317169180) (lf 31339638464533) (lf 31339638464533)) (node (lf 123709085556937) (lf 1130493675550572552) (lf 123709085556937) (lf 123709085556937)) (node (lf 9298276040563618513076) (lf 129751499767816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429642887) (lf 95668450885678) (lf 14429642887) (lf 14429642887)) (node (lf 136351858475188) (lf 819749695416352812) (lf 136351858475188) (lf 136351858475188)) (node (lf 1826971) (lf 1071941932995690510) (lf 1826971) (lf 1826971)) (node (lf 8389566573) (lf 127552879132686) (lf 8389566573) (lf 8389566573))) (node (node (lf 1368103) (lf 116561319460942) (lf 1368103) (lf 1368103)) (node (lf 565315) (lf 963869282075672628) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 828759098861748272) (lf 1925351) (lf 1925351)) (node (lf 3522845) (lf 9076590809066900946982) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 13355901063) (lf 13355901063)) (node (lf 91277957880799342247591950) (lf 136347495432208) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 59928551710733) (lf 13690847308) (lf 59928551710733) (lf 59928551710733)) (node (lf 139104127393965) (lf 1130537662727225452) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 44533509398543) (lf 139646432993296) (lf 44533509398543) (lf 44533509398543)) (node (lf 134702591025301) (lf 7379472335485979164702) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 1130531058946473992) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140204444672231) (lf 8560027917512914272268) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 221203) (lf 13087703092) (lf 221203) (lf 221203)) (node (lf 1564843) (lf 11543363628) (lf 1564843) (lf 1564843)) (node (lf 6241755165) (lf 1130494776001740822) (lf 6241755165) (lf 6241755165)) (node (lf 1148555359906676926) (lf 129752305074196) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 3288653833) (lf 14362632278) (lf 3288653833) (lf 3288653833)) (node (lf 125907840344261) (lf 139650057355316) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564549) (lf 882806692436803640) (lf 7852564549) (lf 7852564549)) (node (lf 3408175) (lf 134151559610406) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1335435) (lf 3547567) (lf 9002947957855609290808) (lf 1335435)) (node (lf 15772000427) (lf 17047249022) (lf 15772000427) (lf 15772000427)) (node (lf 118210990497927) (lf 9371954895824997842998) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040927463) (lf 16845930564) (lf 16040927463) (lf 16040927463))) (node (node (lf 24740957921293) (lf 3309943) (lf 24740957921293) (lf 24740957921293)) (node (lf 8781505959783715651726) (lf 9371657643955939688476) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 130305886822541) (lf 17046683726) (lf 130305886822541) (lf 130305886822541)) (node (lf 16443662515) (lf 8559928836122088685576) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 774708756708950046) (lf 1220629) (lf 1220629)) (node (lf 135802102669479) (lf 1116979577060065310) (lf 135802102669479) (lf 135802102669479)) (node (lf 12617996332616565440534) (lf 10403020812) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 8121147509) (lf 7674512145478718750734) (lf 8121147509) (lf 8121147509))) (node (node (lf 86441664369572064459407374) (lf 116559171977280) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8389107741) (lf 1008901980485582894) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 11007123492) (lf 8523604047) (lf 8523604047)) (node (lf 3449251) (lf 6494001601647080685604) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10000343173) (lf 3359055) (lf 134153707094086) (lf 10000343173)) (node (lf 90673421238059478307602444) (lf 94563234840592) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120437257) (lf 136347495546944) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 1098987171132375110) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046286980775231620) (lf 94568939094032) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450158) (lf 100066027552796) (lf 1450158) (lf 1450158)) (node (lf 100949364644899552838074382) (lf 139653010145376) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104664576181) (lf 7674638242969750470664) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1237015) (lf 94568939257900) (lf 1237015) (lf 1237015)) (node (lf 4362543159) (lf 138549069316126) (lf 4362543159) (lf 4362543159)) (node (lf 778315) (lf 1130500273023090702) (lf 778315) (lf 778315)) (node (lf 1121531563521933496) (lf 96766553096206) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3557138469) (lf 13423370312) (lf 3557138469) (lf 3557138469)) (node (lf 4228243487) (lf 116559910174766) (lf 4228243487) (lf 4228243487)) (node (lf 843877) (lf 1130517866820010022) (lf 843877) (lf 843877)) (node (lf 3358995) (lf 8781541981979301953572) (lf 3358995) (lf 3358995)))) (node (node (node (lf 4764852231) (lf 3359067) (lf 4764852231) (lf 4764852231)) (node (lf 8707655931444491223180) (lf 954862082686615568) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1044945627757707400) (lf 13422411848) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1941613) (lf 16846274670) (lf 1941613) (lf 1941613))) (node (node (lf 96217938911367) (lf 116559171977232) (lf 96217938911367) (lf 96217938911367)) (node (lf 93089501971846011145191444) (lf 9150503880653881835548) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 1130500272620437512) (lf 1728595) (lf 1728595)) (node (lf 9298276040562678857908) (lf 9003083039456151584776) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7896026205551422750854) (lf 95668451000366) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 1007677) (lf 954857684640202796) (lf 1007677) (lf 1007677)) (node (lf 2056395) (lf 747682760227078164) (lf 2056395) (lf 2056395)) (node (lf 1139548161054572732) (lf 6789140490831622602772) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 100617059360903) (lf 1597518) (lf 100617059360903) (lf 100617059360903)) (node (lf 1614019) (lf 109963242962996) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 891809493645049904) (lf 1990891) (lf 1990891)) (node (lf 3473695) (lf 8560118003799113007142) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4899086345) (lf 3211625) (lf 4899086345) (lf 4899086345)) (node (lf 131403519221931) (lf 13422362640) (lf 131403519221931) (lf 131403519221931)) (node (lf 59928551661581) (lf 9150539935839179931724) (lf 59928551661581) (lf 59928551661581)) (node (lf 1135037413930401964) (lf 1130538762775740532) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 44533509398537) (lf 783715955829489692) (lf 44533509398537) (lf 44533509398537)) (node (lf 9002857885867424759972) (lf 7379481342685233922078) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134704470319301) (lf 1098963530357309448) (lf 134704470319301) (lf 134704470319301)) (node (lf 136905775440055) (lf 7674638245168773726220) (lf 136905775440055) (lf 136905775440055))) (node (node (lf 1269899) (lf 918834390481076278) (lf 1269899) (lf 1269899)) (node (lf 1466523) (lf 9371954890327439704108) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 1130511268676403222) (lf 16980386013) (lf 16980386013)) (node (lf 8523849793) (lf 9076536757075279380502) (lf 8523849793) (lf 8523849793))) (node (node (lf 7046750217) (lf 15033172003) (lf 7046750217) (lf 7046750217)) (node (lf 125908377247941) (lf 12214337590) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241477) (lf 936849887965347896) (lf 15638241477) (lf 15638241477)) (node (lf 3391797) (lf 8560118009296671146032) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3309881) (lf 108863462883376) (lf 77978150488493595035746308)) (node (lf 7046897701) (lf 1135030259721961539) (lf 7046897701) (lf 7046897701)) (node (lf 8412670170696942895236) (lf 918834384776822838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547845) (lf 1130533261190987832) (lf 16443547845) (lf 16443547845))) (node (node (lf 1138699) (lf 3260781) (lf 1138699) (lf 1138699)) (node (lf 131404458762415) (lf 139646433083408) (lf 131404458762415) (lf 131404458762415)) (node (lf 130306155323595) (lf 9371954907919625748556) (lf 130306155323595) (lf 130306155323595)) (node (lf 13503516619794991923246) (lf 6789032397843495747592) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10035389090457605734408) (lf 918820090991370268) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 31339772796967) (lf 9297942726354516951070) (lf 31339772796967) (lf 31339772796967)) (node (lf 134704470204565) (lf 738675560435449868) (lf 134704470204565) (lf 134704470204565)) (node (lf 140204310323415) (lf 8560117989505461846028) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10478164998020038606860) (lf 12215148598) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 9224227824150015983770) (lf 8264952088618760306734) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 16980353229) (lf 16845553686) (lf 16980353229) (lf 16980353229)) (node (lf 8389599297) (lf 96767089967126) (lf 8389599297) (lf 8389599297)))) (node (node (node (lf 1089541) (lf 3293509) (lf 135252279214136) (lf 1089541)) (node (lf 1417261) (lf 1116978477548142608) (lf 1417261) (lf 1417261)) (node (lf 1035937878814244998) (lf 1135017065582231616) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911047) (lf 1130534361507938372) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049483) (lf 3391869) (lf 95118293049483) (lf 95118293049483)) (node (lf 35737416622125) (lf 8264916049926136627228) (lf 35737416622125) (lf 35737416622125)) (node (lf 8707854107422429315212) (lf 9371954912317672259668) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 68727597867123) (lf 6493992579054663139336) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10182981059645083369476) (lf 918821190502998046) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 135801968320663) (lf 9371864810638310735902) (lf 135801968320663) (lf 135801968320663)) (node (lf 135804116066455) (lf 1130533258238197772) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 90169483231246) (lf 8121131113) (lf 8121131113))) (node (node (lf 15100797085) (lf 524323) (lf 15100797085) (lf 15100797085)) (node (lf 16980091053) (lf 7822320302841473335342) (lf 16980091053) (lf 16980091053)) (node (lf 15101321375) (lf 1071946881670430756) (lf 15101321375) (lf 15101321375)) (node (lf 3211529) (lf 8560036937906308562980) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221601413) (lf 3211601) (lf 135253889826896) (lf 13221601413)) (node (lf 130303739125901) (lf 900815587817930768) (lf 130303739125901) (lf 130303739125901)) (node (lf 110514274869385) (lf 14362001472) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 13959651408) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 43431850270731) (lf 107214061027344) (lf 43431850270731) (lf 43431850270731)) (node (lf 12148170899) (lf 1008892084880932892) (lf 12148170899) (lf 12148170899)) (node (lf 44535523123217) (lf 139654889193596) (lf 44535523123217) (lf 44535523123217)) (node (lf 136905641205941) (lf 101164197019656) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10671546515) (lf 107213927071788) (lf 10671546515) (lf 10671546515)) (node (lf 8120639541) (lf 95669054717996) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 1130512367651176462) (lf 1810643) (lf 1810643)) (node (lf 1007731) (lf 101164599672846) (lf 1007731) (lf 1007731))) (node (node (lf 125906229502117) (lf 13691543628) (lf 125906229502117) (lf 125906229502117)) (node (lf 17114325175) (lf 9371954891426951331886) (lf 17114325175) (lf 17114325175)) (node (lf 876579) (lf 1062940781927301158) (lf 876579) (lf 876579)) (node (lf 3277079) (lf 130852890460196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 10134560903) (lf 3318163) (lf 10134560903) (lf 10134560903)) (node (lf 26941189349415) (lf 100059853537296) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 123158724870216) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944442740780) (lf 1071984265065775208) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 95668115988614) (lf 123158389325840) (lf 95668115988614) (lf 95668115988614)) (node (lf 134702591025331) (lf 123155772080156) (lf 134702591025331) (lf 134702591025331)) (node (lf 16309199059) (lf 891797947497889800) (lf 16309199059) (lf 16309199059)) (node (lf 69826975260759) (lf 6789068428839538032652) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 1220745) (lf 1116988373153112110) (lf 1220745) (lf 1220745)) (node (lf 94905178124558540946620442) (lf 109962706092076) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 6510321741) (lf 936833944576983060) (lf 6510321741) (lf 6510321741)) (node (lf 115457101795695841518534718) (lf 96766955749396) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 1035927981061849222) (lf 1008922871206674499) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 116560312827956) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 1044931880975925296) (lf 1597603) (lf 1597603)) (node (lf 3162407) (lf 8560181054193896308774) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 127555160834096) (lf 1335429)) (node (lf 7046832137) (lf 16643981379) (lf 7046832137) (lf 7046832137)) (node (lf 56630687899719) (lf 12214452278) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 891820488761327684) (lf 1892455) (lf 1892455))) (node (node (lf 11476787339) (lf 3285391) (lf 11476787339) (lf 11476787339)) (node (lf 131403384971407) (lf 14362001424) (lf 131403384971407) (lf 131403384971407)) (node (lf 130305886871693) (lf 9372081008709192351820) (lf 130305886871693) (lf 130305886871693)) (node (lf 131407344877742) (lf 5460875831733246869512) (lf 131407344877742) (lf 131407344877742))) (node (node (lf 10134659219) (lf 107212853329948) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 7896026205547059920926) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098995421161226388) (lf 1130500272888872972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 9372063017957968363734) (lf 114358605185036) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 103914386137229) (lf 1135007169977540662) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575901) (lf 7896026214343152943150) (lf 4362575901) (lf 4362575901)) (node (lf 6510338135) (lf 792723704772952100) (lf 6510338135) (lf 6510338135)) (node (lf 3187075) (lf 108861718052886) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630585349) (lf 3260743) (lf 129755526299716) (lf 4630585349)) (node (lf 59926672416805) (lf 10603446288) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 1008918473160097856) (lf 44535120453701) (lf 44535120453701)) (node (lf 15503777959) (lf 13288824902) (lf 15503777959) (lf 15503777959))) (node (node (lf 112710479093893) (lf 3359103) (lf 112710479093893) (lf 112710479093893)) (node (lf 35737416622097) (lf 95667980976156) (lf 35737416622097) (lf 35737416622097)) (node (lf 61028331806735) (lf 123159664394326) (lf 61028331806735) (lf 61028331806735)) (node (lf 66528305913909) (lf 6494001586253917896712) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10537312389) (lf 10940039198) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1134993975838097438) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108003719927611542) (lf 698139315632504846) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905775554793) (lf 7305658328797149446158) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 303139) (lf 136347495456832) (lf 303139) (lf 303139)) (node (lf 4362592311) (lf 112161863598126) (lf 4362592311) (lf 4362592311)) (node (lf 1144037465621446814) (lf 828753601303609382) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3244301) (lf 7305739405685070168100) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1105927) (lf 3424597) (lf 130857722298476) (lf 1105927)) (node (lf 103915728511117) (lf 11677319184) (lf 103915728511117) (lf 103915728511117)) (node (lf 128107132035269) (lf 16643981376) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 1098992668690514000) (lf 7449960491) (lf 7449960491))) (node (node (lf 43432789811215) (lf 10939269136) (lf 43432789811215) (lf 43432789811215)) (node (lf 8929043885775664726162) (lf 1144000075715313692) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 698139315229851656) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664330421) (lf 114358336749576) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12282224791) (lf 11543273516) (lf 12282224791) (lf 12282224791)) (node (lf 136901614297269) (lf 98967589650476) (lf 136901614297269) (lf 136901614297269)) (node (lf 1827027) (lf 1044920335231418382) (lf 1827027) (lf 1827027)) (node (lf 2056435) (lf 8560181040999756775438) (lf 2056435) (lf 2056435))) (node (node (lf 1026915284114751620) (lf 1135019264605519939) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1144019320927797406) (lf 8264961099116549947444) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1990885) (lf 1098969578946330662) (lf 1990885) (lf 1990885)) (node (lf 3440925) (lf 7674638259462424887334) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 11208351879) (lf 11208351879)) (node (lf 61026049777679) (lf 112155286831120) (lf 61026049777679) (lf 61026049777679)) (node (lf 1679437) (lf 139651399532616) (lf 1679437) (lf 1679437)) (node (lf 139104127590605) (lf 1130538761970434152) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 44531361898509) (lf 136347495456784) (lf 44531361898509) (lf 44531361898509)) (node (lf 103916265447589) (lf 138548935098396) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 9127813128) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 140204444672243) (lf 6789140486433576091660) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 101165137297544) (lf 1008905279020490804) (lf 101165137297544) (lf 101165137297544)) (node (lf 1548443) (lf 112161729380396) (lf 1548443) (lf 1548443)) (node (lf 8389369941) (lf 1071941933398343700) (lf 8389369941) (lf 8389369941)) (node (lf 1148555360443678942) (lf 108861583835156) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 2617548809) (lf 1117009263874179139) (lf 2617548809) (lf 2617548809)) (node (lf 97926681115941660810297348) (lf 9371954894725486215220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 1071953478740197424) (lf 7852597349) (lf 7852597349)) (node (lf 3391789) (lf 8781587019075087368230) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1335431) (lf 3473729) (lf 108863999754296) (lf 1335431)) (node (lf 3154485291) (lf 16913031292) (lf 3154485291) (lf 3154485291)) (node (lf 98531217785703672605851654) (lf 123157516910646) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 13153894427) (lf 7449927751) (lf 7449927751))) (node (node (lf 15944059559947) (lf 3277173) (lf 15944059559947) (lf 15944059559947)) (node (lf 7010555477762724118670) (lf 17046683664) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306155323533) (lf 1135030259721961550) (lf 130306155323533) (lf 130306155323533)) (node (lf 111830139851395719213236274) (lf 6789041405042750504968) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 14161207443) (lf 1116978477548462108) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669491) (lf 86866653610014) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003799) (lf 891797947766325260) (lf 65426781003799) (lf 65426781003799)) (node (lf 9372063017957162926262) (lf 135249326424076) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 10551960965571011592206) (lf 10939383872) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8389107765) (lf 918829986595995694) (lf 8389107765) (lf 8389107765)) (node (lf 6376054863) (lf 882795697320525860) (lf 6376054863) (lf 6376054863)) (node (lf 3293443) (lf 130851950936086) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3391821) (lf 114362497499206) (lf 4630683653)) (node (lf 90673421238059478307651620) (lf 94562295316496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535120453641) (lf 1144026463994478656) (lf 44535120453641) (lf 44535120453641)) (node (lf 8121032777) (lf 1130531063107223622) (lf 8121032777) (lf 8121032777))) (node (node (lf 918820095354028164) (lf 1597475) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 4362477585) (lf 7527091322972686172188) (lf 4362477585) (lf 4362477585)) (node (lf 100949364581849158054887438) (lf 139652339056726) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 136905641320661) (lf 91268592222216) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14295408773) (lf 783720904101576748) (lf 14295408773) (lf 14295408773)) (node (lf 35737953558581) (lf 123155906297886) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 1130494775464869902) (lf 761939) (lf 761939)) (node (lf 136905708437736) (lf 8781397854696597929998) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1400995) (lf 918844280247222307) (lf 1400995) (lf 1400995)) (node (lf 4228309039) (lf 1116988373153202222) (lf 4228309039) (lf 4228309039)) (node (lf 15101321425) (lf 891803996086911014) (lf 15101321425) (lf 15101321425)) (node (lf 3408145) (lf 107763145932836) (lf 3408145) (lf 3408145)))) (node (node (node (lf 4764803079) (lf 3424599) (lf 4764803079) (lf 4764803079)) (node (lf 130303739076749) (lf 98960341893136) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044949476249747652) (lf 1144052852273938496) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 16040943819) (lf 15838961772) (lf 16040943819) (lf 16040943819))) (node (node (lf 43433863667727) (lf 10939383824) (lf 43433863667727) (lf 43433863667727)) (node (lf 64325255864357) (lf 918820091125661724) (lf 64325255864357) (lf 64325255864357)) (node (lf 14027423944) (lf 747682759421771784) (lf 14027423944) (lf 14027423944)) (node (lf 9298276040563618382004) (lf 130851011411976) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14429905047) (lf 95662008434734) (lf 14429905047) (lf 14429905047)) (node (lf 516157) (lf 100067101294636) (lf 516157) (lf 516157)) (node (lf 1728715) (lf 1130534357884059662) (lf 1728715) (lf 1728715)) (node (lf 114852565098911132447113276) (lf 130851414065166) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 3691372583) (lf 123151745400899) (lf 3691372583) (lf 3691372583)) (node (lf 581699) (lf 1008905279020466228) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1130504673351368752) (lf 1990887) (lf 1990887)) (node (lf 3359007) (lf 7305739406784581795878) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122169870) (lf 109956397858832) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928820162629) (lf 1117004865827618892) (lf 59928820162629) (lf 59928820162629)) (node (lf 1135037413930598604) (lf 1099009161364930670) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 26939175837705) (lf 734173611149213724) (lf 26939175837705) (lf 26939175837705)) (node (lf 103915996881045) (lf 94568603549726) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 1130533257969762312) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 140204444672215) (lf 6494001588452941152268) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 1286299) (lf 1116991671687995444) (lf 1286299) (lf 1286299)) (node (lf 1564827) (lf 116559775957036) (lf 1564827) (lf 1564827)) (node (lf 8389369885) (lf 792718756635082774) (lf 8389369885) (lf 8389369885)) (node (lf 9408965512754617893054) (lf 130851816718356) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 7046832167) (lf 14362001475) (lf 7046832167) (lf 7046832167)) (node (lf 112713432342661) (lf 9298276004821570879540) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 1130511270958104632) (lf 6778560549) (lf 6778560549)) (node (lf 3457327) (lf 135251071254566) (lf 3457327) (lf 3457327))))) (node (node (node (node (lf 1597579) (lf 3178821) (lf 127555697705016) (lf 1597579)) (node (lf 11745452171) (lf 1135043453861691459) (lf 11745452171) (lf 11745452171)) (node (lf 127007083520135) (lf 136351656640566) (lf 127007083520135) (lf 127007083520135)) (node (lf 16577798375) (lf 1044942876092203076) (lf 16577798375) (lf 16577798375))) (node (node (lf 42333143965709) (lf 3449251) (lf 42333143965709) (lf 42333143965709)) (node (lf 8781505959783715618958) (lf 6715389547731715719196) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8707854109071898132676) (lf 1144052852273938510) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16577880275) (lf 6493920521460625080328) (lf 16577880275) (lf 16577880275))) (node (node (lf 29139004465171) (lf 878296495940796446) (lf 29139004465171) (lf 29139004465171)) (node (lf 135802102669463) (lf 1144001175226941470) (lf 135802102669463) (lf 135802102669463)) (node (lf 12618104422856248672278) (lf 16845471756) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 66528440393833) (lf 82472901722126) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12819095695) (lf 116553870237760) (lf 12819095695) (lf 12819095695)) (node (lf 12685058221) (lf 11677466670) (lf 12685058221) (lf 12685058221)) (node (lf 6375989279) (lf 16845668388) (lf 6375989279) (lf 6375989279)) (node (lf 3482023) (lf 6789149506826970382372) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074084997) (lf 3408207) (lf 135253218738246) (lf 11074084997)) (node (lf 97318390292645) (lf 11543085072) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259970569) (lf 139646433083456) (lf 57729259970569) (lf 57729259970569)) (node (lf 1117020816129425608) (lf 1130537660177088582) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 918828892453707908) (lf 94562496643088) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450156) (lf 918820090991345692) (lf 1450156) (lf 1450156)) (node (lf 1712209) (lf 9298276029010826690656) (lf 1712209) (lf 1712209)) (node (lf 139104933028069) (lf 96766150443016) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 47830836371463) (lf 918828892922937388) (lf 47830836371463) (lf 47830836371463)) (node (lf 66524816023607) (lf 139648580960286) (lf 66524816023607) (lf 66524816023607)) (node (lf 680011) (lf 828747553117241358) (lf 680011) (lf 680011)) (node (lf 136905708339384) (lf 8560081961807954444302) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 29140078338053) (lf 112161125417036) (lf 29140078338053) (lf 29140078338053)) (node (lf 8523341871) (lf 117659421818926) (lf 8523341871) (lf 8523341871)) (node (lf 876645) (lf 11141341222) (lf 876645) (lf 876645)) (node (lf 3195157) (lf 9002902910864219226148) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2617434119) (lf 3391835) (lf 2617434119) (lf 2617434119)) (node (lf 8707709976289488486540) (lf 1008905279020367888) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1044949476249747592) (lf 1135017065582280776) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 68726792233005) (lf 16375832692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 783713206178758790) (lf 116553870237712) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 93091568025198314593337380) (lf 10469621788) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 828747552714588168) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 6493893502061884063756) (lf 2023543) (lf 2023543))) (node (node (lf 1237141) (lf 95662746656814) (lf 1237141) (lf 1237141)) (node (lf 516147) (lf 963864884029161516) (lf 516147) (lf 516147)) (node (lf 1663131) (lf 1130494775867523092) (lf 1663131) (lf 1663131)) (node (lf 1139548160517701820) (lf 7305649324896429572116) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 127005875364007) (lf 136347495546947) (lf 127005875364007) (lf 127005875364007)) (node (lf 1630403) (lf 112162266251316) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 1130512369932877872) (lf 1925315) (lf 1925315)) (node (lf 3490079) (lf 9076626837863919976486) (lf 3490079) (lf 3490079)))) (node (node (node (lf 9740205138888510980100) (lf 3228009) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 105015240155303) (lf 13690830864) (lf 105015240155303) (lf 105015240155303)) (node (lf 100344827939109294114947140) (lf 9298113888429124780108) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 9298226494919463764140) (lf 5239505895649074839560) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10035244958226898321416) (lf 819744752848519196) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 9002857885867424759956) (lf 783713201815928862) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 1130537656016338952) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775308983) (lf 96766418878476) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 1286173) (lf 100066497511478) (lf 1286173) (lf 1286173)) (node (lf 2056371) (lf 136350985551916) (lf 2056371) (lf 2056371)) (node (lf 15101304989) (lf 891797948437413910) (lf 15101304989) (lf 15101304989)) (node (lf 8523817057) (lf 6494001593950499291158) (lf 8523817057) (lf 8523817057))) (node (node (lf 3825606693) (lf 15033720928) (lf 3825606693) (lf 3825606693)) (node (lf 117111747289221) (lf 1116992771199598646) (lf 117111747289221) (lf 117111747289221)) (node (lf 15638241445) (lf 12349300792) (lf 15638241445) (lf 15638241445)) (node (lf 3424565) (lf 8707691961886615994416) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p32661 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb642798126a323185c2588416a31f1774347442787be18842268426a31b06d442b50d78dfe0cba289c1b521ad143e28785470a25462e37f852e880f0f742035189882e461e06c87b3105946162e6868ea2f3155c2a88528a28300ec042489d86da0a5a3e1c45322811bae45087c28b870f7402391788b83170c2e085bd0a3245141868831113a1baa8c1c4b10d0d460612082bea2ab06d48aa46638c9a198a8bfc5fd08b145f614090d4a2f717642ed8024a2f312742025177893612342b051758a4615828b9c18b008602da0d0c1a101c145c63118640a2df1a348b6c6ef0bd145ae34e8386a2d311143214877914621dc2e446ed8c320f5c8a2851910621bb444ec8671139459e2fc8640904f187c32047998f32209a8b2c7a700fd458e410807ea2c3173c32040bd803602f28afc83110ce2244343515d8ca219ea8adc26b0d0d079e18e81e6a2b3194434751578c3a1a3a8aac35103cd454e3dd87d8a22708841c34821a22620828a8c18f0275453e31190dea29b22a443585b4849f012c0b74241849e09041c351118aa2127a298c3df088e4442297c52f0a9e14c2854c0772151452e272852ca2931a6430385e8a28f451c0a247e787ba1f9a8a3c7c7105d451630c851908310cc6315806b08510cbe19783730661223e2fd87350c891ece44d87b288470f7c21147c7911e1f1a181c071084d0c06181836b0601215e03b8856a287113c8a0c5fd0c7d44fe2a58545078e1dca36ec6f921b51b5e0d9804503951a0636e85cf0dad19f634085cd0cf91dd61b883690ee944f626a857b09511fc644987f0a277085c13b51398c16074a27fc4ff0ac144de04580b4a26b1a6436a51338d32181c36a513187860ca2897c72d1ea92b660508ad8a25b022c05c512ba0fa0e1c35082ce8e2f1a6436c47138e26175c38b41e98c5a07a2894c3dd0af215ec2044803913e200a893c7110e1e0c9c295431f863e14aa892c08b016d448e0be8177016d448627386a2a23f022c07050e7a1ce403a88ec1b70436009288dc0170bd1446630d841787ae105a88bc3d700c6106244bc88f112d44561628386951b06d431485e894cb0dbc2b04a5d84d2292a356c6ad14ca1aac52e46ad8d5a1abc546511391461e9a414c82911421e92869c01521a522ae455884f913e213a888c041080d443e2f4874f0d3e1582886c61d0c81442e54784c919250fb61ea83eca213228441451078a9a157c25051018e9e4402882c3d50be210ec1f651038d1e08641c351018d3615822d5c6cf0eb905460a885ab034502fe2d683cd0ee902ee05d800b017d43fe2668102a1fb16041f984a0a1f71d342d4870b0ee543e60b983bd01ae066a87bc6cb0d7617a287ac74b0b061b043b0451f8a3e1e743ed50f399721de465e50f1989632f43be8cba8ebf161c3af50ef8e961d743af86990c0217a2876c1b3007e182417981d08f27012c2014791800e1e4c3c850eb8cae11b2215c075085543a63a686ef0ee6153c351442b87be149c315842aa1cf3fec3929012a1cb0f2c3bb50e38bfa1002870c5ff0c85437e0da831b03cd43761a8873ea1b70f1c3b8450389fa140c2b050d98b6206b286bc62303cd43560da862303c9434e00d80e0a1a30b341c350cf8b021292866c6c90e79432e162832aa19316e426c85890359431e0da81e695bb290456e80a115551dde3a68776a18b0f740d9804d0049430e27285609133111413f47bf91461efa445c8a111151e663cc88989aab355c6aa8560a183182c0268404a17f219c41347e591461f9213fc621215d024e0be809284f709fc13d8386a17b027c0508aa8a1770244070442587be1092857c3df084d42a61ef90ae8faf42a43eb50b9896a42de3cf87dca16b1d343ba50b38ca21a32858c74d03d218a43168776a15f18bc21350ad8c5a079a855c1b503d120f641e90a9916221a209bc12d026e0092853c219053942962c0850aa14718ac850c3df0855427e1ef862f085542760da862f03d1426e2bd84d509411ebe411889b0f5d2096458883c8f83209444787c0910b226c44250998d321b4a84bc57b094142562be83a321271d2c3af50919146208242bc62f03cd214e458885290831eec435479f8f3e21023f7c8a90fdd1e763ce8856a11f161c253508d8ffe227c3e747718e9a1dc2845c821114621f2844c17902fa0382843c6510cf1421610c82988c93187c31f46478c8e172c32450838bae177434650818b961734346507f86f60a8283ec1b703720e1a83dc21904bd41e653e82b516cd41de2348560a0eb1d2c1d386750ec141ce032808500160382838c06d01c1206e1d7881aa0df1e7c3dc81028f9b204c3ddc8a90f991e863d087ba8ffb22a43fe506d87c20f8c2b0506b89be147a834c2c520cd2b561c8838f15a9419e10c839f070d2e2e0b88577030921d61d883af1715206e16183148fcf181c203469391421f9a348c0950205039e34885d50d250396072801301cd1e8e3d1881a8ff71e8c3fd478f8f1e21d42e447f791261fda3f9c8b10fe5043e0878024a0cb139428648a79152229a831c06501c14186408905f91621f5a3efc8710fbd22be45888aea0bb0e7c12d47d38f421f4a82dc171013a061c5b8c10315031f3445487b694832a045b8809f14812a0604e80a3150141660b985950766066282bc467093d415664484c11931) (ReplayFast.packedGroup 6 0xda419944cf8bfa1012069cf27099e47642d781670f8605b401d91f31f7201741eb8fc111363d847d88fa5021206c418491e10c3620bc41987c70fd6050c0ed826f01a63f1c3cd91a3006e17f47db489b82c23dea2d7ca7700d245043e144fd8a323f2a267cfc111363c9c3e185c3007605847e0816723b222c42fe8407080a160424691f309fa133c26385af0a1a153c2dd8c948b5f3f048ec87c3007622c42fe8405080e160424681610b8605b48f984fd098e00ec7e088b10bfa101c2d786c90c8d24a65d88141171916be7d88be3068630ea27ecfc102da3ec40b385af1efa13f452d476d8a9e16ea27ec8b109fa367c8f291951f7a16b4494876c8b5f3f040b68fb102ce16bc52dc3010a1a153c2dd8a5b098a12b452f8f5f05b23efa52dca5b1ec20b647e445af916213f46cf85af0b4a3df48cac61f0e5e46522d7d1ed032622c42fe85af23461db64588f7d0c3e217c39786990eda196c38a837b065147d65358141151d47be0da8629218e0094779c2cb0235228e4518fb31f3e07dc7d44ef18b7a0fb23e1cf271f821f0c44d8ef123363bca778cfc10f86226c7788ef39de63ee27ddc06911413ebe42488229de301ac2148a7782da47ba44dc89b00d622547db843b1f851f0e79387c31f823bcc7d785fd23361f0c7e08ef101de29dc8d18fbc9de712b47794faf82da47643e180411f823bcc2568fbb1f5e07ec7d191f380d20212779cef301de29da8f8c87b0c7147be7d88fc303f63e927dec4af095a3ef28f3c5070fcd476603584248f871f0c793519b80d622523e1d19b00d201ac8ec85fd02c2468c7e08ef301de059c0b691e71efa187c39787c29efb3ec41978fb9095a3e947be8a68a3db235c26288e2a3d716b40d151e58c3a17f48f251e98b4a16ea8f3cfb1060247a42568ef31ec23f2407791e6a3d33bc47af8fbd1f7e03bc25791e785b2296a8f2c72f0c7d367e6ce8d9f0ac147667e091d900d622c28f1c4690125366e6cc8d9b0ac147667e0842511613df6184830b1ef946be2fc8642a307023424690eaa293184c20b514588f24412893c7410d321cfa858c603080942b61068faaa0b7420c3874f2b895a12ac79548b19f7210d47e148a98a9e1432451c8a31f5a07cc7d348a383f608347ce48a18506227e31481e491373ee42178fb6885318bc21448958c4210a2449d06d235d21e6316912690e31894856486f8732416a433c61723051bb603086ec8b8301842e04865836a42c2431c3dd23b12186037808490bf0f748a4481d87ae45122d5c74b0b5506160b88184832b05cc0ca419b82e6066a3abc7430ead070e0d781c2830f05c40c3418982e206220c0c1710301060e0b8818287d30f541f443eb87aa0faa1f8c3d507e1206e19b881a833b05cc0ce419982e606620cbc173032d076e0d881da88330f5c20c47678e8a1d9a3f0c81d0fc11f5640e87d4901f21c4437479b901e1e6a3d5c80f0f551e5e43387969063219c41847c990ce1f2241cc89310711ee644987b88fff227c3ff47bd91521ef23cac8a90f2920de45488368d2f22c434b480b9162202a086c8b10219200645888009093226c42447ad91461eb23c6c8a10f191a5e44a86968b9321e42e4454390ca150a42ec8610a8520364318542901721742a147bd90be150a1b3c80d06cd1e564058366821b1ef408640078f2a001a3c6c78d000d1e5e3cb80068f371e6c00351e18c36018c2568416a3bf189c211519180ba4642198c3df06610c0e1ef8302a27306cc89c51218e9e448288cc06322311dd62d2877482a305e40a850eb87c243aa3afc74b0ebd43e62cf90f88f270f743c950e387ba438a86fc07321bd477631190e0823705ec08d46a38e9e1a8a112c1b704491dbe3a6876e8ee71d343b941e5836a07920f1c1b503c511b61f0846c832305dc0c841d38366074a0e8c1b303a107360d981cc839f06cc0e741e1836a0782201c3dd080510261ee84088cb71d4432d475d8e961d723adc74b0eb51d663a5875888530f7c21442cf83720b3a277c3e309dd072e0d981ca834705e40d147618e961d82202c3dd080910061ee8400864f01cc19345278c56149a8a7c073229d45f6037917ca1f70f1c87d40bf8e9a02fa84ec077213943061ee90c0a0eb161c83a51db80ba018c79051d9892610128ebc37b06ea0caa8eac4e50a51474e0a38024a3a316fc34351cf8d321c628e6c069036a0a040f24263860a463212ec25d06da098a8e5c447215d47260698142a38f18ac85751c580d642ba8e1c06b2383189c85745c38c06170a8dfc2bd20ce0afa834c3c320d146f603481e68fd7203c3f551bb88d212928dcc5a921c942b61ee869922921a2438c4327836a0c9c85651b788c242ba8dac1b5063a18b40f141e7836a079a8d9c86b109b22a442651b1832606b23e6c7cd07a546be8808561022e13ba8d6c253057d1416089856089ff141427f43ef87aa0fba8d5c3a3070d215e312915883d301cc0da832703d10c6e0da831b10ad46a603890a0a29b13dc8a6884c83cf18b40f351a780ee427a8bac7551985149629291748a4f0f7c03a8527085146962c0850ca347187432151a1a30a190a8cfc64d0d0d220e4518882a33b17d427986b2a3370104042488d913622328ccc2310be611f43314809916220241b3519784fa0e1a8cac6990e1d464e2fc915c824f)) (q (ReplayFast.packedGroup 6 0xe0412f88c111f64bec2a6855f094e422448e530182f605f449f89410049251e4a3847b08ee344a4a3cd1b08fa384a48ec38102f60ddc0be8179052e24e448f802512862474980893e923f05e44a38941123e4c0606b8d4308fa340a97fd2ff03d6080466b52ff9b1607d466952fda5fa080c0fb8d8aa5fb36840f58dc2a5f705f40bd83dd004a17842ed837721124b9c3474dc787020ddc3479089052d23ee1b7838104be23040bd817d1b8e23ec01281b325f523ee1b7838104be23046e388fb25f707ac6d148fb8ba2073a460c55f02f615340be81b5004a0f742e884a711f6349446081cf1b4523060bb822d118123ee2a6855f07ba129c47d822f12a123ee2e8817725f608c4460c94111f6027c46052fb839e341a49cc17b02fa24e449b8024a5f308bc68352f7a112340a2d5c583074616aa97ac62f00ee4912979c2f303994bc60518186a5df13042b380a3030e497497052ed8c061804284481590062052975c75125d3195c2b052e7836e06d414b52e589ca142a971c3dd07c2127a970c56725414b7e35e86cd0bd14b762eb85cb0db14b6e23084590c4242821adc56b25b108f62ab85510a5908e611e835b04714b661cc809d030d4b5e2c286c125ab0ea43ae52a38b164a8a969c13106014b3e1c682a7259d4b461e5829f8dee16a43b9429b853e0dd414d52cf842e08ea966c4df10154b2e01285e108d94ae638592b8a5931694963c3cb21694b163428276a58720e43ee52c18c5a078a95fc6b105c14af6276811aa577151c29652b982ae0cb295bc7ff05bd4ad604a8234a56718140e7525f84ee497c25c469f8d3e13ba114c22905b94ac63509250833b035c0ce52afa55209da956c60503994aae37c8772a5531f7c3fc52a78c1218143b052a58cbe15cc3ab52a38752424a950c46509054a7e361875ca2bb18048ae529d83ba44c294dc7970b914a0e2be83a70b4a0f1c8498773216a19ac94152998d824a4294bc55109494a563018406a527155c2525291874e4a3e2be875ca51b04e4286419d8772166c0a086e5033a0c54945c8030fb54a263038404a50f18a40f1528580de0a72941c62521dd4a06274811aa4ff07bc7e948518faa214293ec13105fd49ee272852aa4f3075c189527788ca12e293ac06f004942de85b84b89f7b18947de48b38c56108a28bc0d70b3e1d1434284b9107e210c3cf87bd0fc222cc0ce85170ecd49ce2cf8141081a42e40ce527186f6096a937c4e50a1149b642784f4a4d705c40b98a9aa4d30b0c4045267a4ba1202932c3930ada028c0c4c1250311498e84091a2a4c3188c0f1525f8ff6210a92ec8390fa1471631591c4a163012c858525b8bfe073292cc075084943fe05080cd0552066c87f92578f721f7292ac5ff24a700fc0e7519b889a466a8b4c5fd22d1043e036810ea3571b6436982c52355494608882ce8b8301bc2e0524f879a16b43b9524d8b4a1dca925c0712381492630e90e08f8713cc3e144fd80de13f28c7c5d7231d48de3059236a467012491952478d3a0b3a8a8c04322a14916305804d23f5490e0f29069218d4906024860905f2074291fc047080548f6305804d0811089632c82248227044c277523b8bba173436c523985e6074291bc04d080d218e2218862a3cf012c8f34863808e218a91ac1450a2a4282919c5ff24630bc40e8522f80ea09fa916c5f707d948ae2278642a45304e417f522788ce196a912c2c50659488e3108642a40701cc90152218892190a90fc62f03c9486601480eb2431487630b8057005212ac07c921b9052105a90cc051232220a6414807ea42f00fc90ac60903a1484e16283c3065948462a2852ca41f172c857520d873e41ea905c14b0235482601f80692405481e2ff81cea407188c2ff91fba18e07940e89069039d479630581d0a30f0dd412f50ab808211440424fc78c16073a53bc24b039d109e035842690cf01ac13f45c780d6113404244a98082114c04244a38946152425445c1852618a485544fd8526227a0a1c4fd1ef5016e02d8f2681a71ad42f4405b80b617040348623218e0c140f2826501a6114c7e0816702c2461c07a91e502861a0c8fd4143885a01747db83d71f8e3d847bd9191006e0424415882d105e22343e388670286171c53b51879f82480c06991e50b8305b42e050ad88de19da84fc7bd10d51a1e02e919104da461a2e0cfc30b8242b47d8464b858a0bea2e0c05b00d2427c20582a31f8212b40da80d3085a115c0b08fc31f6247ec7bd8613232220b4884888d10f61704392872b1f963f2431681e510be099432586868b83184c31c85bf0b821a1c7e58265240b18b40f25203895a2a12900c2210bd1427e02d8069213e3ee28ffc87d0c7147f636486c7081147ee7d588a11f8d141e2838408a3db175433b508ba11618e282dc62520b53ebe7d7889a8f5f17cc0448033046202943d783eca39318748b34a7781861e423f5c4772209016e7938fa501a629dc2168fc123da47ec8f088330fd620bc3e3861b07ae016c0d8816d02c2059c7d88f7b1ec20c2401b810903b647243cd51fb81a6114c7db51f98bf647de30f872f0c8147b60698a7723cb11347dc51458af616ea7dfc3c7070d3ef684187189efb15f43ac4f5f8bda18e26cfc6272141297e40587ca94b715e428548b18af6127a44dc03322891f0e2fa83ee8b5f) (ReplayFast.packedGroup 6 0x29346f190891686372c3118621199d372e5268de321120e045a18377053a08bc2fc922103ca333e0fa8d091b9636dc3438d34949b05f40bd836f0702293412c90c5045e17e4216922322f500be014802f1a2529365a1822f199e29348448dcea1630a9c51f4dcf9bc6373c1c08377053a293c86a891c9b8f1f0c6b44cfd8e6a1902667c5f90a9a156c248844f2162100433d867d0baa23048a14a4d9686332411785f91bc605ec0be8dc70cf2177c2f085d5004a29346678cd703e64bfc9798cde999f378c5a1822f0bf2371c33c85d507020ddc6674a4d87020ddc5268ccfa1120a740f24a4d99f20e041bb8cd7053209ac4848ccd01da4bfc67e8ce30a9a156c0248ccf0a2213cc5264dc799c633e42fc838106ee15342ad8dc72602335c14c826b260e4bcc9198cfd199e14442798bbca60f17e49808cd704d6337c1e88b9ea6030dbc1be86230c82496c47d90c70d8601241a782fe9b8f17e41b7854d19a64c040ff8dc6a603188c97f4dc799be190439a875c968708bc3288b430bf24c046e3402d805a00a468353018c3a15541bb8641218e4bee955868c968708bc97d8e451bc633cc32881f50402082c6e18da11c0606d4314860511f62d0c00885e8a5f7391472992fb260208ba982c7732607187434653018aaa187432883771b454bee30e822f06de0e0412c860525f619026e3c61d1b8d4bee30e822f0ca20dbc1c082590c0a05f40bd90c50abe05dc2a681790e5e1d7433b8643213606b297cc1f319bd48ae676917b9c3210cc7174e71887e3862722cde3041e33b26f5d0891a65378625690891a85376607e80f71a3528e61538a389b9f03c407b8d028d0f022407684b10d0d368e3b9868c9abb19445464d5387ba0f7c22e4a3b8c0628ea697c52d214134961048d8e96d720a440e4aa380ae01540298ddd1b560c6c6bb4a3b8922101249cc6c10eb9247e0bd817d22f52306360850c845f378c1178e56846703ec23c8a3a845f08bc1b7838104be157c2a6855b04663474118891f008200fc01e84a70a1634945518939118211541018e1e954708c423e8b6b14762a8c07690891a5d34962ad854d008200f4285855f094e00fc68e82311a4a11f45b58d69154705dc551836f06fa04945a6816d05f53496020823109ae23024a3c08901da029248fc23319d923064a38e1301f628ea119c2331182083c690861d1a420dbc1c0825f03ea08041058d091a0e344486385ff039a0d3c3204233918208bc1b7838104be34946a98233123e083c8448d4e923f083c48f8e1f009a35561008da0923f03dc21987ae846708cc1078e34846703dc2af854d0c4e42bc2168443094e08cc8448231123e350a119c0f70f5e08ca6a9cd251aa611ec1078e4a9a4b08046924d5381ee08c41b7838104be157c2a684a5147534a671784371c893496692807b25fe08c4117836f0702097c2af817b0a9a156c0be90c5009217fc253820b1a524bcc28881f51b6635746e7847d09e62daa694c1f51b5d349610588c10c3a03dc1b7838104be05ec0be84fd218e367486285ff24b619048ee834f085a34fc6fa87af88fa1eba5a1c37d0ab6079c5a14b73911242fc1f64b43a5e61a8a4a0c0e1053924e649c804d0082334a49ccce3007e365a48fc47d147523061c083771182422414e48c19182247c49c8cd325fe083c0f286231b4124e648f88c125fe080410181e50c4633ca48fc8c1123e341c10181eb1a424354684491f8a9a157c1178041094e0dbc1c0825f118224e44a0804116e6365c23e8b4304d6247c6c54b738082080c0f58b7308fa387c86a8db296e72d0c1568a3a9273369c10181eb127125a60748d54918308bc1b7838104be157c0bd854d02fa431401f84a7118238946948cf908fa08c407b8a3a9273372c86a8e66918315342af817d02f64314253822f007e0dbc1c0825f118233240fa8d0903ca188c1078d20918305f40bc8231118211f45a1891f01d2247248fcb430aaa0ddc0f2862d0eee2dcc3428b689183338c0fa8db303ca188c119c20f1c3d08be1b7838104be23ec460836f0702097c0bd837702fa08cc1178941123e0a640da89510049247e4a0817d02f224e448f8e7104da037c6a9491f927205f40bc80e902f605f448e81b5004a0f7448f494192824be4692422f846623041b7838104be157c0bd83770a9a05f425383dd004a06d414c8909123a24e44a0822f1a49250611682311b45247648e826d04d2372a48ec55f0aaa15342ad8d3504d63552484c17d02f203a2119c8c106de0e0412f855f02f60ddc2a6817d02f237ac6868def1b1e247411984a707ba00940da82991b5624e413780e91a7123061b7838104be157c0bd854d02fa23046f58d0d1212363c48e84a5094e0f7401281b51b56176c2e981f12456379a48ecd8f046605ec0be930108f611f46f08dd907ba00940da85d31b56101422881ef19b524266868deb06de0e0412f855f02f605dc2a6817d0366431401284a71bb211f44a08909013a2352117cd091a06341c134822f127123ee0bd817d25f5230647d836f0702097c460817b02fa247411782311a0e06cc4b48024a5ef12b497b4969846205f40bd822f1a0e43142a6855f094e34241c0837721120a5c681896904d2197c4ad49699a120e041b783770a9a0a5c6818269212625a297dc1cf03661744012491d86de))) (q (q (ReplayFast.packedGroup 6 0x15421d8d21045a368202ac1b50aaa156c2de80550c5e211c1168da1041a364c445c31b03ce34ba2dec84504c616f4423cd07040634822dec0fb045a11e46d08da71f5e16f2414c02f07020ddc0be81790c4620864a081e48f4b346c1168fc084c7098c689402fa11200ba02ac55f0aaa15342ad8d17045a366a017c38100aa378c1178377052e00bc48e809b0f4a080c6a782691b851e966c582691a65026e3289156805f378c3d2837707020a5c04d836f00aa09640168177005e176c49b88fd045a028c6cc89592396441a017c02f1bc61e9407d837707020a5c04d836f00aa09640168845105210b44108a33045a365c21d8da09043157c2aa854d0ab609fc410484582f605f41ee8041004920a66f187a50702026c1b7805504b200b42af85550a9a156c25092fd10521134410c8211b6d20a697e855f0aaa15342ad827f1b9e20860f58d9a8f4b01546f18d0903d6341a04dc02f1bc60e041bb9089052e026c6848d0301ea12b452e409b86ee0e0484482970abe026c1b7805504b200bc0168de30a9a208441484a10f4a21141168232908b03ec6c591db1a66186c256808904d24622414c37707020a5c07d817b02fa010448f80250bc2230c347891c904305ec0be842f0f4a010448f80250bc21a3c48e893712ba08b479547a59b2e350c6d9822d095a09a45a24263845a365a04dc5df06de0e0402a8259045e17442af854d07ba4bfa02ac02f005a378c117855f070205ec1bb854d02fa06cc862803f0942247c012805521120a5c04d826322b22472131c95b12c211e42568d428137342468184ad04d2258202ac3df1bc6345c70780fb00a711e446a402f9a36378c01780ed21123522017d0891b76346c0168de3070205ec1b7837702fa0a5c6a48269118e230c012803f04b23f041168a32805b378c1c0837702fa05e45268263005e33ac7168dd91686393401682991b7603a41358d490962292a016ca4d005e33ac1318e2d005a378c6ec8e450136015c0bd817d0402082c7e08dfd218a453c0f38e131b0639442198b6a805f014c13187a5005e015423c92f71a2d01566f08e0e805f014c02a87a51bc629342378e4504c6026c117855f070205ec1b785550a9a156c0be90c504b2464c01782011b3500be25582011b4d00b60bd817d005a431401747a59bc6293402a8dd915090156029846f1bc639145268263013608bc1c0817b06de05f46648ce701f611e467190c504b2334c8c9822d0f49014e1178de31c8a2934131809b0abe05ec2a6817d00a6332402a8cd3218a128467188210c3a19440d98ce70d1e31d42568ccd0526335c4e5922125f12086673842f006603ec0be817919f212ac30b86870b7a3334423884501d24244445826523a20fb202ac05306de0e040dd82591992378c11680fb04c6339c02a87a599f212ac51e405586de0e040dd82591992378c116822f1c8a2934131809b0bf205ec0be861d2326441c1ee864307ee0152029ca4d04c634a46f18a4d1c8a098c04d817b02fa014c0fa82011a1226dc68340539bc608040294055929a0092029c0291bc629346ec8e4504c6026c2af85550a9a156c0298d9b00ae082c414805480a7378c5268e4504c6026c029817d02f643140fa87a51b6d014e52680291bc6376402b882900a5048671288211a85014e52680531bc637647228263013608bc1058120904313f46d9412180ae05f40bd90c50052048441089b912d2446420b8ef11b6525a62aa8377095612b44b486510c3a47243998da292d3157c1c0855506ee15342ad817d02f20a644b449b982fa05ec4dbd0c50f49208602b91628f4b11648ee412180ae05f40bd90c5005237d40fa8daf024245922dec4ab09a1048684887ad07da251c2de8d3f082e13f42558e0880a700a46f18a4d1bb208bc7228263013617e42af817b0a9a05f4113822d00a61e9c3d287a921224424424882100aa4314250919302fa05ec86288fb0092048426884ab1bf2383c6b192f30f8638f2090ce25024238243e192f31ced01562af85550a9a156c6cd8d9300ae01548a781e71ae220746d448218416378a02acd8b23c237aa029cde3149a3914131809b1042015c02a80531b6e35fc8a78895841637e2410cde3005229346ec807e8243369c70492331add026e2af817b02ee15340be8d2119e6392c71a80291bb210dc1eb8057112a20841168da103664314250845b1c3e2b444db89b9013600940248d6d22ca42443c8812107d520866908cf31c9638d46ec889500ae10dc014855f02f605dc2a6817d040236840d990c50942116c70f8ad116ca26e40128049038a35b45ed812500fe20841f5489582f605f423c91431c3d098e7228de3112a33cc131817d02f6450e8628d5484c7378c7228a4d112a392c6798dd902fa05ec1ef9143036a0094013862f1c3e10f41008da1009235b49858d8904c6014c084807f0f4a1bac91a530b8636333a984c6b50d4522660da9220912b450c52685550ab62264984831b03ce14b496d8894a613378c984820b1bfd4c262af8a4d0a9a22642508de3199233ac671847919be0f44618530782ae05ba97fc4a10cf5450e8a18ceca44317e41be855b0ca247242f487350e661a8a8a1cde303ea36fa86ac6b50eb9373e6dd8db31b1611e41168b649b9739146f18cf303ea370a667c20b1c0529367228e5319da) (ReplayFast.packedGroup 6 0x9e72b802717b603a41198dbf03de3672119c44904661a0c074824d146a00241c0837721120ae2224c0e90bf2015430f81210c822d143978a350092225a119c55506ee396c328930481d303a472d862311420a0c00c80730466078a074ca59085a03a45ed8497146a01145b5800916ca441c2248d1d1a96486471744978bf2188c3208a5901d22f6c3768121092e01dc8c686ff2141125e21680550abe15542a6855b092e3332376cd9d0aaa188c2ad86ed00ee463485081570a591bb65ed820514b210b40748055092e1bb48a78cc88ddb38bc2fc862317b603a452c842d040a015424b8cc919fa2ec44228d5b1a6235643b286950dd9211621692191a3a125e0bb8253108a02ec023849708b12ec652c842d0c4603a45ed85f9060a463486381e300120a0c51a8bb11946334c6ad8e41243221146954cd38bf22f6c311830503c60a0c8638009146a2ec465185550ab64634039852b0c82296421680e90abe0dbc1bb854d02421cbc3ae90b50e32177433c8253199b33241028d331b3648646834cc99a7e37e490c8d109947369c73c8205024238225d8c555060a188c0f1828306ee1b7c3bb8e5b0c460c148638073231a1d942aa855b0a5636147178519196d2dae0268a34912f01541b7837d168a0bfc126925a804f395c02a802700a333b472981fd1b7d009e72b8bb10c0a09345b592f3146a01340248027008a01540748ced00a2352a359c8970d6501460288e531c32347472f8e7101d6458c6e34bb197622f6e02a8cec9763394c1048d9c96d701546768e53042237fa568cad119e6335c0fd8cde96cb093430293010cf92d165b28cd319ae07b466f484582ee05f44224b43987632743c08c9895ff2d1457f8cf28f331e648ce4ad195a22d0a5b2cb65040a07e46c54b659b5e07bc6c94b45968a370c0f78da0968b07f41048d8a9687380c0fe8dae95ff335c0f88cd295a308440fc8dc294b3188c8d7484584a602d2116c60504ae073a02ac16102ce0154422816d0aaa156c6ff8a5908aa11342958ad11c5e05f40bd8069036a00940b68aff1bc600b40ff822d1b392bfe6b4836f06fa29347dd917d15fe0bec72d8d4b05aa12c44b64aff949a45f402d4ad19b7e07cc0f68de3149a367252cc16d108a37fc8f9808500ca01ac6df8ad10aaa156c295816d06fa0ddc19481ed14b217e41c0837702f229348d18d991a660a844948da695a335cc0f981ed1aee29346b84a599bc607cc6df484582da29644228dfe94b317e431180830c85211601f8d9d03da36fa02ac16d00aa394c6ff803f040e367202ace5302da01544228a591b5607ec6ea4a59841a07dc6d7484582f605f40da8069108a009401683df14b2297622b808480ab29346ce820700a9296624b9122925309bc258892915fd08b612b822c949b00fc51a4a4b8bf2488a520c519176128f6312868e946b09349594a27881611724dcc609247126de310916892d328d40518a5892c3011c249912292bb0e041b7817702fa02dc05d804504b5256e219841685730a8415c495982f605f40da8077004924de01d80b6923b0a2407240e9850203a2484d23903a223f6178850c91f716840cd40e982fa05e403780e891b70a6407248c78aaa0ddc85a48999bce10e46ee488b80ee487a423c81307a520a603b862f111520860f3852c8f4b2904513468782ee05e40d645bd8b7a36ac1078dc28b7b07d40fe8de684c7082c6d742338ca218a41bb837d0bf222648e48a8d0de60cb2117c6f70a5100be6f1802f045e03b40788cc8845f00bc6f1802d045e3324681806f03ea3422117c02f1bc603dc67641218e66209a017cde3005a01a4032816d005e03b469f81f31a6900be68881f31a1100b6017802d1bc6083402ac16d1bfd014e0678d02805f394c017802d1bc608bc1c0836f06ee17e422a86430c3a188c48f8299007e242412c891d07020ddc14c8b470566293a017c22f005e015431480530242392c34390c6824300b401781b5108a014c70980550c52378c117817b0aaa15342ad817d218e0484302803f03a200941ef8e2d041a37f40f390df21da0bc41a78e511b0614cc7278d670a22146438f84f31945048602985bd1bc5014e016802f036a21143d2882100a610d421d8e0e80a720843d2802f00aa18a40f282651bc608cc07d8683005a06d442281d500a6383c090861300ba0224256918880a705f40bd802f036a098c0128de3046603ec2af854d005a2114250805284c720846f187a5045e00bc01681b5108a015431490c70d0e13f411980fb007e098c23c889b1046212426882031a6612b46cc4821805e00b40da80550c5205ec0be83df004a020c8574263807e098a3d2c22f005e015431490c71ca61a1e31486510aaa0ddc3434233805e0154314822f0ca215541bb90c704663484343d2fb239108ce6f1802f00aa13f468180f5005a06d40bd817d046600fc01283df1a2e12b446d42338406341a02ac829005a00bc0da8de302f605f402a8e4b04660f7c012803f0b7b080c7e04233905201547258e4d005a00bc0da88451c26346c6f1817d02f238b4218868701c2352202ac02d005e0e041bb817d02f2015401f891f104101566f1802d005e20a402a855f0a9a06d442284a107020dbc12c88470466098e70f82031b2d0156113822d00aa1e92116c03f11f501560da884504c6)) (q (ReplayFast.packedGroup 6 0x1a1c7044e1384320e7c0bb85890166419c13082e9032138265018e2483171a241e58e090512062c33b824d0c020c0496981ad1c1f16b4707418b940608641cf8e131c3e071c2fd826103160c0270fc6890d160f2c3a686871c49384e704828909b2384c70f81ac9c4b0e7c833907d059217a270fca030d121a2c1cf83cb0e9a05dc833907d059217a40e392d30d8e365a709c3cb0b5a493c0d1842b02c2117a704c6890d1608641cf83cb0e9a382433b8601038e0c0412c818b83164b4c0d6418b80860f2c2d6818b224a383e0af81a29c1308641cf920d04b625740d981c720ce0b2450185e89b6736cc5f54e03a1f20ef49574dfd8b1206426c4c7091b1137e66d780090082428422f47a18f4220626fac04708c137be83e9201070d2c461d983af162137ae02292069bbb0ec46ee4de780e211726f0c06f218d37761d78b909bb30f2c8534dd582c612626e7c2c9070d371e066819a98f305040ca4ae195c2219c63c4bb38b9e172c38a4b2996522ecc0678b00965303340688b289b8721ec88491909b7741841e94db7808e10226d9cda9189536be230845700d642820f0c06903c1215e9278857017d36ae64280b315cd36a61a98d969b4f0fd426c4da3819e167c0cd4da1856a2dea6ced24f147a02fa6cdc21d0d1d366617283869b2f1e1c65c4d938d06363e2d683cd0eed362e34585e89b131c0c2f44d83814235fe26192a09a67197c6994d778142040a6b9c21d244d35c63a0873b0c7a1eca6b7c59b033535b634492269ad3033c0cd4a77808a29da6b3c1410b3606626b1c557093d358609c850e9ab715dc96c4d5987ea18326aac3f30a1d353e1d0813125a608b40c84d4b8bd234d40ef832a9a930dec13046a98d5221da6a1c25d04c2086415e4d3f837608e269ac6f30dfa17a2699c0a1047534c613b87f3102134be1dc92729a570ef487f4a658b0e2992694c45523e534961f092ca9a430e649774d1d8b1e41aa68dc6111ebd345e15790b09a270f1c95c4d1189824b823d7c0ed0f5d34361d0927c82eb10dc90e410d82ea043234bc7470d2d33ae1cc8cea94770e8c51d48db873a236a3d6c06b0f59342601c922c8f8700dc3e1439b87364a9240ec06110390bb6258861704da467a088c2ed0221141e303850692b30f7c4ac4cfd809a3f1a67cc58b25a910a603b842899e7013489c4a658e9612442428a65212533ae2ba92f099cf15d43e692f099c743042e1825899bf0e8c09c86cf05fd334e2d283c70ee5333e1c682b507a533362b892d890cf15d44334cc98d921432651c2c5029e0d345208499052602fa5edcd1f1a3a158228fc51f03312ec60cd925702092d96232856d0a852a8e2a2854f14b31b249464a41829e0f141944a3b8d861d6a4adc299053a022c93a4947873e49c417e48db8aee061a231c4631089226637b873a912f012c27f9294912b19d43af4867813e061a422c59f0ee61dbc1d68683216e066a3d9c6f522d91ec65d48c25055e29f224cc3cd23d50c1e1b283af060e0f4a1b3c3af054e085c1e98367060f0c1c138448b891612642b0419f833e0f2c072418f8b3e42e40cb40bd8086063c05e91508223044492347ad8896450212ac60504aa073a283c04b0a0d1eae22988668f5318b486347a780d218b492246ed8dda1e9c10781fd1e591e9e79f81f51e691bb67498e9503ee3a7224bce9303d63a4215ccf231e5a07bc74a42338c4e1a32090c009215d03a60b0852c81b301bc88f40a58032446a03fc44f1475015e2218a3a805b110c015c491218100a6313868e804f395c013812117b616f402b822d005a01dc0908bdb00ae1814116802d0012073c113823303a20bcc17885bd00de01cc027802f070215541bb855b00fe083c71a8d6d1a4236246a7802b014a00a4074829d1cce14cc736826d148102960448e350c0a0dbc2a684b1095a399c72586510eba19dc2378491014a45ec3d6916480ff04845ed85bd00ae08b4016806f0c0a00240e782270466074417982f1009e00bc1b7854d1132377469c82b91ac2343404484b1005637bc03f86510f4e1eb43ae90ad0149015e02b8d251bcd015e1078d5480531944090837d0ab616f4314823321be0ae410782011c6a353c6c48da107ae015c0788605045a00b46908019001200a40448a8d03a2073c17882f3044e35b43518109236a099406c87b10f661eb43c8882d0f52251c2e2895b00fe11bc70f842d21810ae60908233113237746f38aa30412184c6c78417045a20cc0178d0d0f5600a403f4233846608441078dd48467333c6f341218bf208cc0d9822d005a006415c861f024219448b791c8824301546768121092e37bc1058e08892f0154119822d19da0484016826300ee2254422806f0dda12c424b4895912a3772422c42d23b91bb669f820b1a71125e30b8055046608b46768121092e00a4016804f005e486a24bcd0d04163442090c2b90bf2048215cc2b900aa08cc1168ced005a01cc0b18262857308cc116802d00aa0e041bb817905721884311861d11b601e215cc233045a00b400485f903a20ae4224c3530c810ae62fc8233045a00b400481d10032015467681b307020ddc1be855b065a459c131806f03c60a7432885e90d721a8a131c2b904c636aa15cc1f503f23752116c045045908ce02a8ced1b3a08046f140e987020ddc8da928503cd) (q (ReplayFast.packedGroup 6 0xaec4fe4d399cce0a2c9518131034a0e842c5819104a62f044fec9fd166e03940668f3c851702645018d391ce232ec65e834d058a0e8c0d683c302f2053c520838705161262738cd390132280c7338cbd058a0e8c0d683c702f202fc92783870cb228f269fd15310cd34e604c8d3f197639c457385ab056e0cd469c4e77a0da43ba69cc38f182e34e47264d3f983234fa6d0d1531b4534fe04c8e7119762b9c1c78da1182e34fc1d788469b1f0f2c34582990c5a363a69fc7ef0f760e8c6d08b7b15ce393404e87690d9e04e469f4e71856e3064573839f1cce2254736c38f182e32141d787cd10cd399e04c8cba9c9b2dec6668ca48ed3161c2c187689a7f1d84180865d1a7d07a61e685ad250e07a46c74da9813e2dc2651c4e525d52b861ba826094071d343a58cc08ed30e3c5708867199a2db21b3c38f10cd09c60eb8bc4813336a4138836702ee0e840988099058a343417d860907860b143a990f11b2e062c501874d0dba1a2c6f7409986ce04c41d08ca31b421d4c168809916f6305c63383af192a131c0d28b371b46033c3ec87dd106e1ee43b481031c9a321272bc3b31b453826854852e9bf3055420e852e9a5f0cf44234caf8a8e155c2534ca384e21d4c168839f013243c46cb8c670e9a0f2c64a84c706ce05dc09881a520d237f459b8c17190a033c2328d2f053e32ba1b3c75305a20264633827121e2325426384db0722328c60b82b700fa0ebc19e83671d8a03040b084990359371e0dc8e088fa71f4c0d64d39875e1f32651cca3035934ce2a2929684e31d4c13890f096531df45e347d382f20f140a7832d1a6a1e863a8821d070d126e1cf81c70d8e0bf223fc5a11b8d0d9e19e807d07a61e84082414d829a474a175c065010909c64fe82eb04e2365c5e08b7b0df21b7410b924f0d062cdc594849a84e30bac15d89fd0722377423f8d971782305c59b8b7b165205cc10b83671bf204c43e987d90fea34e437b82708fa70e843a187ef0f2a34cc1608e5719090d9e1c887430f961eec3e987f310260d9a23fc2eb08fe02fa6fccb7b1ab62b9a175ce671bf22ca44fe8df905d60b1468983c71b2e1b745e08b37195e1be43418e1306561f740ea87f704f137f60598dfc9ccf399c0728b290ea60b4404c84db13fa319c64a84c7057a3cea733ce671782034464a4e67978227f46ee83911cce0f4c19e8c169ccf37744fe8811249e305c36f8d9a9cbf1ae417f4e5b838e1b1c1804df9873e0b146fc4e5785f616240dd92b50321394683787dc9c9f392c206853f0a41393604a8dfc9c97131c20684b497871e1c5e14d9b90021fcc0eb833d1b3539161de819a84e30edc066819504e20c3c18490029c7b05ec163906681b7037406d4e35838a04d41804e2d82c2068a709c0cd077a35ba6a7ca41029e353c0f24df9878e1d340bc8a41029e0e1c24c821b00de038a6d9d2cf1b5f1fc43e84da78182126260cc349067a30626cdd27906ca09c2604cabb10ce3022271c6950e3e138a6b8cfff0eaa40026b4c07303c92c06071849890cb1f4404f88391afd1da62b9865f1b05026604c8d9685d70ec41d98b008133026487882eb0ed107a60f488651a9f01bc24c4d3997822cdc60b8caf019a31e24fec2af17811da636e8ddd017e0e445e08b37182e0abc06689fd0dee32bc2cd876893fb1b7460b80bf166e1dbc2c687698336417c4088687867a0f4a24ac5cb23090bae8788beb1b66026417585d113f90bae17584951b421a0c5bd8b371782033410b849b9c06325224ad24f0df211fe6ee8da10d062dec5e08217192a034413b87f50f76356c0d28ae685d70bac31d82bd092a0af415b8b37178203340728f391a720cf423f8c16892b0adc92786f9250e2f0460b81d7067a3f32175c7410d721cfc3b587690d0e0baa23fc39f0e9a0b141e38d9b070d0bae37b86250d92104c1cf874d0ca2087432b83871bf20b1c17584ef04c2158424d84951b5d02666cb847f21e22fac6d9809894030dec1b683811bdd27fe22e8da708bd036e06d80248f3304ac01240998132280c3cc89fd8ba617346b8479987961dc437a86dd017e4b1c0c58b110b1a15442a2839116f6104c20a82210cb61f6432e87bb114e356c5738aa31a9e3294352856f0ead11fe23f8d968c9f0b24351447fa1e22fac6d9847e89c71e643e144e185fa0bfc02481ce88ff0f2c0c586890d16104c31e86c70e81104e50189ff0bd1062e16486b921d102660c584130131105664a8d69166d104e1cf83cb0e9a4b1c3b8855520fa280c209866d0ce638b2209c0bf07961d3470981ac8133062c71a865d07960e443a1874d258e02fc2aa858d0b5241a48338b11058232546428b370132119406784c302e6066c3ec87dd0f2a1e7c32784b881331d0c50089fd192a321460b8b37195e11940678573098605040b9819b031e1f642098415106e229c3de8d7f08fe1d5c27184e1006602642fa929a9c6b062c71e8e349c831bdc8dc4e3d8b9a172c2e985d10b9e0f2c3a692c70ee215542d490690e2a35c63638d709c6b062c96385551c6937e626c8daf1bf2102271ac39f07961d3483e8219258e1dc42a8865b140638b63d98d969c130b1c012418b831608641cf83cb0e9a38242e885d30ce6071c709825b04c20a2405880ab035a16b40d191d31c3f16b40a681a29c131a2434583cb0e9a) (ReplayFast.packedGroup 6 0xe5c6ee83d31026205c3dd87b918122e2c08e812518223554601807d02094ade04c9163035a046415e828aa51702645eb4bc1809a4792145d2ef1782075c7e692c103c6188c0f4873905150b763e787ff05b90c560a0859b062a4a2c0cc469d801a0b3a08ccc1702321a72923cfa917df06f45bd469d99761a94970839706720b0c5738b7b037a356c95b87ce823306b45f7809925de3e7408c869d21e1485e2fd86d48d3b0f248cb85ad017e491c08a8289034504661e4821902f24b3c6eb8601070e1a7408892470232045436d800d002a4854861816f04b20214938912497df0af490b4aeba582078c31185d70b961cfc36a4225844a2baa5ebcbef0efa2f5a90bc1ad25e2458c04c92ef21e239b49278fcd16da1cbc7fe81fd03e23aec90b8fa8a5e306b41e690f0a5df4bbc5e7834317f54bbe19c833d17ad0b8684682e09603006c00a8b00a5c302645f552d58d8a17a2456c577073a22b446d52cf84be096c965c04524294b1600e800f016d4b0e2a884a0a573011402182faa56b161c26c4237871a08da6c5c6891b154ace5538efca55f447c038806508b513861d184e10ec14aae7a88f0f01d63b3a738c4d91dfa39c464252a58026002405c52a18b420f040cc529b807647ca47dc3c111f5105659b85a108294a5e2c084a70aae1442922d245192934262168d08a51b175c320519782f21d348cb80bea50b0a0c36e527f8836117a93ec3af07a549d62ff85fb060149ce2ee85d50e2949c61f990a4a48b131c6335239836e06d414c40d9853a036414c523581c24b9a916c065223d48863028678a43f1ba43b34d4b858a1b1c35c8d4aa2271d44889521da18601cc14b521b8772368a6e7c74f1b9d48661598b7aa1870a7414b8e4d8c52431a658ce4d15cd2f0e1d1929e96db32c46254ad98b02430a563cbc517862e72553cad9154e027c5b642258efa2b1a047c08f04490a2e879828aa0df41f49034e95a0de3a5407580f31df9481e2c581772546459432880be9b4f161c3af866922c92b6604e8ad896fb04f46d3428b99820a2c6264b6196fa1df45b0520589da1582900d2c31afd47c61e392aaa3d70bec30482fea3c30efc06886850b3a130c232925e9b5f1c8c7a34d77898635da270c2fd0c0a138245ac8b50ecd08ee6d7823aa3b71be419651d3a326312a594cb9d16522f128e8c3bf01a24b128e5cdaf046946e61038fd2915b1f5445640ff813a03fa8daceb11d4a081c75c519f8ab2152c285519d8fa21fc411c5193990e32f28c4c5ad20d941ae30e906aa30b130c0688102a2f71b947d6c4df0a3f166c28f4f9d856e312a753cea71f5a49fc7604ea79d4e07f41048f9ca2df0ee45d8487f910a21fa8b6c06500d20a5a8b4c153253945963a5924f017e16b43128e76a2c70adc1568b9c848b0e7c17282449d4f3a9c0f88eaea2c30e7c36686710eb5455e30f91610e21060e04f81828f5314bc03487a8a2a30e7443351438416083c0fa8fdca27f0e745c5513989d61bc435c864ea23716a496350ff817e0a246ea50b1873e04c46fe50ad858a0ca2456c8ad0ead09161228386813302646254e959d2a3b7c07c8f3a99c3429c670820d19e9429e66e8dd7042237a2837ce951d0a03bc75e506b8c3e1dda800c7bb11b53ffe316806f03c93f1e19384fd09313ebe320910d0c3e1dc2795c4550c8d2a06277856081ff236c54080fe9dff0ba41c34ef1858a1be41954e7989de4baa4a3c1c7128d39b694392c10ee1399e03492049c4b0a7414b86291b5701a48634d979dfe3afc0758f3c85cf0f2c1734c0d8df2493a082c105181934363428d0c9a9310348034d2f8f1e47c2082c0d1098e0412686c0d104f13076162849b20d21d3c60e4665823a199265cc0cf0b3e2ec2658cd97197509c61388c1a8ccf1c2c3bb40998cce399c2c58cb90131199e3338e67013234346438cb90b5628ec5bd8ae7190a158c32e809d19623932686c0991cce161c65cc3a3253e321a333ce670746199c361907514761d745738c850cba158c1c7809f10ce32c63e888391afe3252333cc870131199604a81808b7f199c2df8664994f39b45734c878f0232e260ec2c520d20f0c3a88d4a98331b2409c8300978f189438c4b11873e352417d47d380f605ba145c781197d026614580991cce32f41d186c306a628ec3ae85450b0e4b1c3e98a09a3261d023e9c6c307461d742a292c707961a24345818b147619c420942e78d161a24712409985160d4c04c82e7058a2c4436183a319be343417f82fd023a06cc59c8a0915d62f1c653838f0ae206143e887f114761d7432e86050b0e321c04f92cf0fa62df259cc6f9227e1d72588ccc1178a0f1c68986f9055e0ec4658832d0656053c0ea8b39019a384c3ee87f704f2280e34186dc85cf0a2c1738e6713fb1b0c67c42e79bba0a2c73386c307460b9c60e8aeb178e27f45be809d14761d7432e8db30ed127f61578aeb071e1b0c83a8c8710ce215e3dd8d2e85cf399c1458a3b10ae06b2145c2e7058a0a2c1a6813107420bec04c8cbb0b16064411692a285cf32f4733828b0262069404c89fd14060b9c5888b371b5630646678b7a9b572c44408905f1b463252173c3cb19f24a8c1d0858b032205dc0bf8dfd20ce094c26c82e71b560adc60c8ff89b5736ac738c4c3192934e60678e5093fb2f0414581a51a72))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4c50283a7249e02fc7e3869d25de3f346338ffc86233ebc8e4831098cf07c40fe8fa91d7600fc4ff469d912a0e9c05f924f029e290424c837b18ce096c8e4869c98cf0e9c4ff8011008a465c12f49ffa42a0744302875a8d3b3a9c12c80dd80764492011c237017e493c31283cd02f23e740a3809907561d3460692ef197a008c3a983a717de281434e8ffb0e663292011c237017e493c3128c0d197a02641e6829f1f3a051c0118dd50e6632940d9816d1bfa1a2406e90a119e6319c6a989ff0f6537f651e85cd03a22f5e0058bd6994b05b4753469d8d3a32943d94da783a2353e005800901c133ce03e8ebe985f1e8451e469d8b9a1e8434e81d0828f08dc0a38cf30579051e0d683ab046e0af4617814699e743fc0d64ca5802207420a3c09900460e9c0a34bef8ce21afc3ad4aa781b628f21d5c1ad0132329497782bf24320eac11b924f017e189465e8aa706aa3f345f58bef19e52a9e04c8ffb0e6605b475386d7039a30445534cf39f52496c0e5803f1ffa07f475d4cbd879a431c6f08e1e994b06b411b83c721f60afc04c92190756493c05f8c0d0e1232946ea831d02da353c2e68a3d01ba428465e8ea713fe4ab436b8cf3248a136c25192b2997b17ec8e48cbd256a1d626a7c1cd1f5e3a9a553caa71dee3a140fe8f00997b191c8bf8fae994b08dc9278709017e0f1c1d58ca5194e0dac0a78d4f14820a4c24c4ca782f21d3483e8da6994b0afc5538ca6822b045435043ab835a026411b83cd017e493c0bc82bf24321d3465e80231baa05b41aa87330b82023c7538ca5075532f68b1823687570eac89546a18d420b3a658c2c3062b0ee418a4ca5801a072a2cec59d01a24a5a0c4c3950ae206225f6c5830a112b9e30086da8ffb1b249144237846e32f23b4c3a51bf908de04c823717d50c462fd875a846f08dc62582b7076a0e2c8c990f1074e24e41a18ca507a62044409905f0f7604641888ae68b3307c4768447f8776166216fc3bf08fd08de04c8beb18960e2c1da9219232643c45bd81bd06860f4c40987bb0fde1ff43b48cf925461a9432e82df06ca08da3b4cb7b15ce32c404e87690d822fb411c441585860b82188c1a50829099e1338310a21f18ac88752bf8fb24ade10b83930f294a5e3428cc0a5170e5c3ab4d3f9a7e368a86ac3a721a949e66d19269866e36ea91ac01d002e48d2502d07d074e2812923c3a7070d205619b8814a267160425391330949487e30386d8a39f181433b42e1872a0b828cec0c118350b86170811881bf007400b80dea32f19ac3388d88a11b0f343a6817920fa423484940e38036005407151658dee452a8b1cc0d16d944ce1f984daa11b19ac8b24fb5a2661432784c5cd0da939c61db92689cdb1c2c8a54ac7872a04648468ac69c1f0e9c33a92cf20e937761e190849baf1cfc8e787409b27006c00680b69b1f139c28645998b32487a6b8c65d0d4a1d5a6b3c7bb023122561d388949a1b1bfc39f49398b0624e2660c465098612e2170c12505c132fe165832c979f417c5e74c418f6630462c38c108ecf31043b34ca7817648647384c9786da0362626c6c10e75310634182a0985f02fc1448c1b829e126208fc5751afd043608f810c982319bc35f87588ccf0f1c33340d38b0e1d7c3ae86690cde034a604c6210bd1300e360874097f71b043ac4bed8cba1d625ebc00901c50b4e1698234979f2044667469d8d421a725e2c28905750a3e1d78cce811f0a3c04742298f961f3c40487ff04512e7630289a29723077414b4b8b843241ec12d8b87808a2d862ff81d096531adc8904aeb86c208d24d2c2091ff9268e01f81d084f3454c47d427584f20d8413a481b8dfe055c86b888b0a5d205e2ff825c844b49c42ab90fc804732ec60b8ae70046089404c92ef102e4b8404c83ab04a20dc41b7836b06d2090415181ad07122db4878924f017e1b7c14486891c1e126409e8aeb22a204644d183af102b205440d49a3934a268c6178c410f660ff4362929695d71b7c16187cb0f9e20043ff881b134a268c3d98ac718821b143a085fd0a1d2b1e09292be95771b1435b8d8a902f4b8401181ad044a3e74573809925de2db41b683ab21e2493c6c780bf0dde1a2462583af102e329c20981190ce632943628d70902f1eec409838907a6312a138c6231bc108960118389013206b48b192ef044a2fb45e28c1b04e231341db82c307a620443f9880124f21b7c64b80d11a1a09e46c98cc0902b20541e94225804606b41c48369057a0892145c6c50e81089604c9163044a305c97782c305161a945758fcd03ae2ca45ce8ac7249e37741e9872f10263ff43fe81f105bd08969778bcf170e2f5c0eb8e6d1f9904661ca8571024a0612082c3b91acd008e65d809925de06b40828119004648645c581472516486404c8b61037a089404e88170eaa2aea5c5cd71255a491c5f54023813206b40828119004643c40a3c3c9232e02fc92782890d4212640a382ce804708641e4817901324bbc7ce8dd71ae22db483e838721e202fc92786890dde0b3c011800d002a1ecc86186730c0a449412c4ae98c3e1c6255dcf090dae3ed240bc09d233a356a082c119013206b48b192ef020a2fb45e28ae91836313416183b7071e0f4c408880124f21b7c9278cc10dc61cec65f410581324bbc8b18119256e2f3c5c88abb17f6) (ReplayFast.packedGroup 6 0x407617992ca9feb0e7c83387a10d1d3f161be837706513da623384a49ebb092c67e4deb849637aa6a4c4550c852dce30d91168bd711f40198b73233116fe7e0901d0a4f0b6c7b440398072070a17ec2bf1f5502f611382be807b17f42fc85ff0c7a1ccc39780bd0b7e3d7401e8c25067a301437c80b98efa31ba01ec61f0e5e1ccc31e85ff0bf217f405e85bf007a3d7405c8301264629ca05cc0b9060217ac37f86f9058a0bf41b783710a4e1df41e88cb7237e352464e45eb867a1df461186f714d6303c60a842302ce01f42068ecc807b1cbc399863d0bfe17e42fe80bd0b7e00f45ec8f5d067a2f4437c877d17e900f639787330c7a17fc2fc85fd017a16fc01e8ff520a217ac16b8fc4a0a31ccc2ff85f90bfa1cbc31e80bd0eaa16fa7fac50f20a2059c9934f5d8e5e1ccc2fc863d0bfe17f405e85eb0b7d00f639787330c7a17fc2fc85fd017a16fc7ae8c430d6217ac7e4905103da0b549938ff5007a3de27aec72f0e6617e42fe863d0bfe02f42df83430bd74c9481040bda54628ec5fd8bef0eb630443ac857d017a30c45ec8b63184a310c1f381bd1f6d02f62f58ad317ba318c5b38c5b068604940de80a31eba02f477745eb8bd60d0c19e8beb17a21be4997c78317e917ae80a8fb10bd606f45bb83e716dd17ae5f383e717bd149e1b4836b0a4e10a419445bf8e5e1ccc31e85f90bfa31442ff85eb0b7e0d0c19e8bf318420c04162849b02ce31445c082b1057e4a5a2dfcc6d1f6216fc763807d152916fe8109025202a31446368a95056e3fec15f85bf19160f9c9978caa8b7f089c01c846f0b7e222485f83f109e6059c7b55333823a143a998c5a324f54c8e03e816726454cbe0b3850ea2834bf48a0532d8b02142201ec03d23e54cae03481e4a65310a437f918ca64f4c94993820526454c9e3aa8fc8a64b1d548124ff58eaa3fd2991ced50eaa3b62990c8410b6944462bd91110b754c7e2bc9064a63b44fc8a98198a6370b141a69228a6331b0c97d4c4197f6493c3348c40a62f15ac512531587961dc2989c62108454c463349226a61f16c48d85239872a0612903c3a9240d3bc61a78ef0830715d40c14c878f06321a5f7c3a717dd31e61dc8c789adb08846b643818702009c32e836f04bd256e91c895a8a2f0f0428b4ce78732339a986c20303d63fb28a1d1632285251e2fd8946a6173b2c21d8ed2a60b0e640c3518b82ae462a980c20d041607fc7564c1986a63062897c12b225d4b562fe92d4a5ff181c2044e45819a3912744ce9501e203b407a8e889cff03f407d8e7ea5fb004c00480b49dcb18bc2f44d979b2e4bf474d80f71dc936de24e8db68cb708240f78fec8447088c32d4a45948a4bfc07e8e9a9b87370c68d525ba4b6403c75f82111ff54bfe5228f50a56b4acc76592b51da5486690c8ed303ee3ada97ec0ed01e23a2a97dc3a30ec12d2615782b5169102e61b9836905f9006e00d800d01714bde2c58760a5e73a9c6cc8de919ba429e0fe8dac99c3338485352f1a2c64a5a977c4e902b94b8621f902aa5a715ac4374eb1a46e092c251425784ae4b4a670cce10416083c7024dd59d62375296ac047080d4b3e1c78186a5674acc816843320714ad62188ecca56710e421f9028a55b159c2b28c2aa52f3fec75f82051f5544be276912ea15b055c856525ba4b6082c1068ed2a4b73b1c107901ea4a73af40fc8fcea48b17ec2ff82fca43307d41078ff0a41717f42034c458ad2159462251b59f16409c1878fdaa32f1b947cd4e879d0e3aec07d8ec4a3270e641588ce6a2ff0e8c96f8760a2873eac7e881ef1d7d3ac68a1917f03ee0834758517fa2863ae40f98ec8858f0b1c1bf82c91501458e8b18eb703d63aaa8b1c20103ea3e928aec60524a544be163920aa1ff0c0417f839f039d3126600810518911e660218798a0df1eec6754fd3a06e410421c8ece9f8f180c2004db78c0636da7dfc06b1f4f00fc0424f9f8fae06627cec03f05d536661778d989e031d341628fbe9d5f2ecc84c4ea39d463c0475781f1041246d2780cea3042207ec8da4eaf9d5207f47cf4ea39d463abc0f6820523693abe7ee81ef1d913a8e7d98fa703f23ab270fce1f1d4607c41048eb69d473aac0fe8fa49c3f3f0c76981ef1fe137f630386d29bab37547e68fd304223aba6eacdd51d8207ec75d4dd583fa07e47fe4d53858e04ac08d4cf380da01bc8564a33813e2a82152ca33054930d62b485671869291607880f51d9d0a961528b4105662912519c2b7146532f6036806502dd0c4e1d7831294670aac1588a32946f163c28d42a5855a0a9451b4ca78232454c0824c95802a002409d4c678d6e4b52625c3cd194d2fee2c18bfa845305c4092822902310c8e0bc832303452cde67c915d25452816300867a93ff160c87b875c902b049416e81188ea71abc17040238132008a39cc6df0d061dba011c0231f3a312c59b8beb192a0e2c1a183b31b76368a0eec15303ba0cba36ac5f90c021ce2350c68b0e291a7630486d4875744bc7a34323822a0e1a18bc5850a150c461e681770e9a0ea48374023834a008a11bc0e30d410456191811483930ebc40a41478d6204947514023835a3e740a38099075608dc3a68179249e02fc1e6862500463f1c5b68753074e2814188869d06aa0c5c65287030f4227fc00881c90bd11a763a683cd02f2)) (q (ReplayFast.packedGroup 6 0x389c6a284fd1b6a07ec0fe8b619bee05b4672492980ba12b48a448b78cee388a43dce59045a2f6a43cc7510e96473a40ec0331b791c863048d7a8c6b182492082f3233e1b6a18fccf7041e37b20b2c02d02ca0c7c31a88b71c02398c395821103f608346788dc11bca18b49108fbb239a396472e8dc31a9918d64948e55103a0c7c390887d212200b470e8e011cc218249208d6b006e0fb431a820d1bc918d62ae85530a96156491086348e43184c0168e610c1235ec38d86388d271d3c3a6862d063a1c4218fc1651252102c016874f0aa6152c3a685591caa387473186130e421424730887b0d2635ac66485cb0e1e0c7c388469388161d3c2ac874d0aa621e46e080630f8613cc40f8693221244645b9851520b61c4c72e830503b61a14656487b8e42398470e8e550be200b438d887b1ad6422c3e1487b805a1d2c66486051cb21d54636816b08b91c8639893408dcf05ac6b546359cb229dc6a041659252059472a46198c6a37120b2c6e71cba1c8430c802d0ea21d34346862902ca21ec5b08db50be218e25b0c7210c3200b40fb8b610c7134be67b922119b92d862f885ed269920762f88e1c82cb00b4884881d1b8207ec0fe8cf11b0e059470046e7881624a437385cb16c222da664c04924612d8636f802d0e9a2be43b28c6f198a117439b90ed0e7d2be638d871f1af63982505ce07042233da45bc9291ca91c76390871d1cd51b9e30c86df1252102c1eb802d0aa6156472a8e1d0a5217c437386050c123964730864d0d2a1c7c31c887d10f621dc88481b1141620746e0873d21be361a373c5f1005a1d442ae874f0aa6152c3a5874d0ab206cc2f486e71cb208b433b8bdb08de00cc1f68a1d13f2424437091fe8dcf193445b8a1d13f21b843738d2e9253332457c85ff005a24a45b08d811af6379470e8e611aea35ac919820b1c01374e311832a9aeb1f0c40f9109103a35d26c0c5ff0ea21d3c0d9863b0bd237942a9840b0ab21b7c29489f90a3235d66c381f5041637048a78e0096c324a46648af90bfe1d443a781b31b0218ec2f480a500222d846ba87331c02082c6f24d759be635d4863834f041638326bacd751be536062ff88271cc535d60fa8dd2925317fc9108d75221a190430f8e5d1af6396473189291cc135ee3a7874b2482467c3694d758666488466485ff0ea21d3c0d9863b0bd200440e7824b0aba154c2a585591396396470e8d4188fa2f6a664ccc91a820ccc26b4d418bfe468c016838306f2445c8ee829917521d346378a7d055a1d946f94cc98bfe468c72e4b8d85324cea57cccf1007e11545b08f9d010a019c2a9840b0bfe468c1c183790ab2191c88b91dd05420d4c26b8533066635046f249298eca1d2c3a68755198d0cce2ae854b244237ac253402d866600b42168929246e4cd224fc55d0a961284116849e92532be4494804902722d8257cc929085a191c199802d14862f0499a4a438a961564664492992520ccc01693371c6d24a6199802d19e210e47194333805a00fc1998b61178224a49938e36925300b41998bc1007e2d8449484311ca924a69938e2091fb1acc860433386f23e9c032855300ce068c0348019005a1d441c1874f06fe06cc4948d471b72360447e8e370bfe35d42f482971bbe187c13483331c860c3c5c68a43019e2be247ecfa7005a01a46dc81fb11f924a67d38069125223f46bcc1fb1b8123f6016842d0a9615649938e01246e43b447e4929925239546bacfa700d20194216838306f217fc8d182a1057924a67d3837900ca154c03381a300d200b41c1837f0ab20a5c9a593530c3e1874199853302da35046f88d3d1b5a24a46bc4d4186f20dfc1998553034635046ba81f31af535069aa8d3703e635029aad3551b62374c6e68519061a09b45c75355925207cc70553539bd205b46e281f31c094d2e7d380190ea21d3c0d985e90bfe39527d3c42d1f4d00b6216802d269546de60481b30c161aa4443cdc503ea37a2359c55d0a962dac7ae84a4805b00b460491b71c4206cc30586a91b8a10b491b90c11782221c3598e6a910f0bcc31a46b38ab21a948d282f10c6b07e4702402da36e10b4220863526a608440fe802d215236d2016c3df08161d442ae83850aa6152c0d9804d19fa182c5e09325218248dc11386a9221e0b44313846f09e200b46d88dd31b9a26e43318dd1110e1a5435953539c3a1c842a983df0366152c3a8855d070a182c9a8d10f1cc54d3e38d87250e3e37dc9a08e28a69b388c9108ddaa36f46dc21f842d26973efc678534999b207dc66e51b79caa30260d985ff18113b9625f862f00ee46da354c7510e9e0f7c772466191061aa4330534788621f0a9a0c74f0e964d029a2ce3f0e3e390a9a1c781173d4d06179869c98131d443a783df181144b6022824b22594cfe3a8855d070a154c2a58e2b1c220f7c887533d83f6372299dc26b175136f623e83ec805b36f46da8db9005a3722910c7510e96488299cc75104671d341195221849a488299bce55087233c299accf11c6610cc70e53279c6610c470e53258ea21d3c0d983dd0c1617a2991c6130c2a36e22f7c5f10bde38a2965d23709aa48f2928c0691f4d0ba61749250a53f1cbc89a5199947e0ac453948b585e21b5a1dfc5a1077e43e434287df11690b9e3a682e6a22f191c01e861f0c8541461d1857d253d) (q (ReplayFast.packedGroup 6 0x371431380fb1cd20a641358a488007000c6788e551c3a01ac0b5823111423972118c16b00d618bc8508231063737941068e008463154c2ac831b104105ae0b58dcd02da07ec705416b82ca11dc2f68dc10c2a07ec0d9874f0ea20f7c31385e90c120594016816b220a424443e86390e4e39820b5c0370dce3802001ccf102ca0f7c25f849f005a0dfc2ac81b3007e01ac72a85ed000605ac23b85eb063e08c468f431f85461a0c1c18379053a222c5d7826d08b505ae151806b0d060f7c1c1837906fe15640b58231053a222c178c1f71b6908c60459125004a04a40f3c161023505ae151865d07060dc412f8d1508f608c45b740039c3a079c3048e550ab2152c284816508ee0f5430885ed0c9a12fc24f802d0e96398400183e9138631fc40f90910f1e21f43538f5e800711dc1ea86110bda193401684f31ad605ac700872b1a3621f4848866100061faa0f3ce55007e059434184bf093e0de43a681b30d52073c0f3824b1bb6421423b8c8d175e1a1463a41e7807e073c11385ed02ca00cc01681b303ce4cfc68a934f08f6346c43f866283cf00fc0e782270aa60f7c0d9854b0ea215741c2910f0c2217b40b2802d08ee198c4448883217e21f444d8f5f15f234b20b2c0331c9205940f382f109a238da178c5ff181233a422a91a304de38ea0f3c1651c920c7c019802d0ea21d3c2a5874b0ab206cc1788e111c6e0f542f985ff066648cc31a8d650a2238fc3e184f3103e1a540f385e88d2b183c30e861f0c4638ec7218db90c9a1a540d8878e866700cc6fd86d7006637ec18f81b30e9e1d442ff85e90066384410581f91bbe36e4199917d14ee351c68c847d01d6235236bc62303f236e2178cc091caa05960198e3302ca4ce472e41659c9220b417881650d2733c41088e0085e30bc40b28611063e17b4016869310fa424436b8635105221246728cff103a1f0c665871d19a1212631a9091063e17b401681fd1b6a374440e87c31a16357c38ec24b116918d63a7874b0c691b5e66e8829214d1a4e18f85ed005a18e438d93410dae1c9c67f8e7d03fa1a4c6e846d78e364d04319871c85e30594308831f0bda00cc0168e111bbe33a442482f1212221f40fe86391b721c6c349934126890bc6016881d1a32092c80e86d71c7e0bc43e18d64909308446fd416580660594719426f807e1a0c01683830aa60de492882eb010a36e46a382a100ce09bc5d28a470346033c57e482d9c92138c0b2882c9053154c2ac8828905b083c67844f18c663382271c0331c650c7e019802d063e384471c86052442377c2788e37105a33a401f81d105a208340fb8dfb1b7246f487682f11c8638fc2718d64905b13c471b92210bdf083c6ef44f1a442377c1168d190c0a1d443a781b309e233a407b81f51b72188c47685e889e3377c016838306f200fc22a8d29234636e45c68e3a863f06cc604831f1cca181491086a91bd237140fa84d182ca33d218fc31f2442396218fc1b309a21aa430290a908960c7a268c4d11b5a07f40b28d2e89a307dc1078cd902cb112c7df40338066059472441e78eaa27ca027c7510c3a1d3434640338ea21d3401993030066013c0f3847708f2059424f874d10f2399469384d1210229da268c4d109a5079e0b2849f081600b40f344d38ea20e0c1bc874d0d1a039c314829689a3059420584fd09a201142698dad041e350466c44d3808a059420581fd03ee350466e44d19a1e07dc685445b9aa234f40fb8d3687d70194176c03f224a069488f40338066102c0b2804f093e00b43a8874f0aa61d342ac81b310f239cc23b82ed1cd217fc4e58c8d18b617a430f863b1cf63224370852919050bb6027803302ca127c43c8e7308ee102c016863303cf115c62d403382ca127c027840b006612ac016845718b900ce25587510e9e06cc2ff82ed0bfe12ac01687510e9e1d2c3118677082e372488c882b03ce424453b8d27006611e41f58c5907da18ec27885f50da639d20f3c38306f20a640f3441788ee31d20f3cdc91bda01761358bb4809f059424f87510e96079c71085ff116e059470a84d11c4e12ac2688e270c2e059402e81e71c42385424f802d18ea116c23d88911a2a20c40459119082e36d402780610c4637846be814f01c1134602e81e71c4217fc0b28e15093e1d443a781b30c3a17a42688d1508f6272a268c1e71c4217fc27e8db514ee376c0fa81f316c1116e0f38e210bfe059470a849f036631d423d8d1514ee376c22d860f0c3a188c7138db50c9a456a22dc7510e9e0bb64ee85e880bb079c71085ff02ca385401681b31a8a12b402e882d10920bb42688ddb14ee345202ec05d0ea21d3420b91910c1e1a3471342ed81ea12b43a8874f0e961d34424888d09a60bb4713861d0bd2278c3bd89e483cf059470a849f005a184c5b9845b1a8a24a44168831109222040f38ddb0cfe388c7af871b269e38ac2688d1514ee1824714872b1bee17bc3498ce503fa36d2268c47b01de134233fc7510e961814126867e8bdf00b452690ed1c4638a43938f5e83cf00b4106820f03ee37dc6728db521da01a40f385ef1c564d3c31c445b8c660594205845b1bee08440fd8ce51b6a00fc22b886088b72dcc3198165081600b43a68d4d19ca116c0fe8db500de079c27e8e2b1c4e1d946304d4d807e35060328a5c96e7059470a84ab095a) (ReplayFast.packedGroup 6 0x468a019c04d0006256497a402d995a32ac3be8c42800700cc7248003178201741799241005a38040b586c902ea059426a83331caa1cb4635416580ba000c5e082f31c020594860417580ba000c5e0816b0d920bcc7009325005a13643a5874d07e605d4391872d1cc6187c72a417598d231cc3bd8c7082d7000c5e0805d05e6380491b816588a2113c67882111ca901760018bc10c16152c3a5855900ba33242869237247a113c2488e551cc239641a9872722e90176001805d246e113c72a800300ba48dc228869280bb000c5e0837106fe48a2019c00302ca01740198e5916d60c6a02ec16b00ba000c305854b0ab243b4118416b8006182c02e853102d61d441ee874f151a05d472e84ab1c6505d6001860b00ba14c425f923d0d664c940b5862d0aa615642948c931bca1d3464e817503be303c3748e6282eb2ed41568a8482d712fc001923d0d6605946f281f71b81059602e800302ca114c72a416580062f0491b816502720dc41bf82ff0d92191c72a4165800648dc860805d0c16156487682f080bb00cc001805d046605940b58c09236e2dac732416b80064c9471c8e3716d6188c6ef81f51b710596119800300ba00cc0b28e3916d617ba0b2c175097e000c0b581b30006182c354863302ca08ce001805d0066182c0d98cf719d22dac135417580ba000c30581b302ea08cc674826b9812105a119c17500ba000c11991b71bbe082c6fd423389e205d602e80330006182c0d98b6b1c72381c60486a9267a399202ec03300064c9402e8b6b19ee05d47038a0b03f239943118dc882eb000c25f816b8d6608cc91e405d82d61d4400183dd0e9e182c02e8a8d264a18b4311874d02ea083c73483e91cdd05d63a68df107d237ca0b5c75100060f743a7860b00ba2a34992862d19f63404255874d063d01760198003264a09ac02e816b1bda37a4116861d1a1e05d46f8416b80064c94135805d04de18740b5426f806607d46e48dcd045a05d4685405d87060de466e8cd919ea187414c8cfb095601720b2c165178109ae3198003178205949a440338006182c0d982ed006609ac137841707d633a220bccdd19ea1aa420b43eb80660bb4135826f19ea33741f5841783ee33621f5c2ed04de000c992860b07ba1d443a7874d151a18b467d8d0107d312ac18fc765193909be001826f19fa19741c183710066097c1f484d284df000c67e865d07060dc4019825f0aa60de413783e9053a0c7c5da8a85055a34f40668e2d16550fa60018bc1009a0f741bf855903660fa2137c3eb04de38ea1f5c003088e3efa137c00304de111c71943e980ca022c88f90c5029a1e6408d426f9f7e09ba135c00300660bb4992860f178200b4604861d0c4609ac229923702720cce5218646863f12b42558d5684d733a466e8cfb19b21934255826b22be4462019c2ed097e000c99288fd1eba1acc0198453181218746748ccb19f611ec2558c74806712fc2a9854b0b76000c5e084bf0d6648f411980330d921d02019c003097e1acc01942ed80f6197425f8003264a0bb419991b707d2117c18f43e98c4637040fa8de48667000c25f86b3247a08cc47e82ed264a182c2a9854b03660ccc31d85bb00650cce03d845f0d521862176c07b0cba12fc2a9854b0c660c7c2dd82ec863f000c305855d0a961564860923711fa1294670901d05e333248d242ed8c6601ec25f80031782182c0d9845f0d520bb47ae816485db154c00183dd0366182c2a587510aba0e1403d84bf0c66117c887865d1782129491e8233219a00ca119c0030c1601342a58559121108c6664850c82cb01ec1c1838506f2338410792f280671d2c3a680331986331c3bf8cba806743cc3c290548007138c0198c09000601ec77281648067000c2718c090066221c0fe820f1b5905ae0fa8dc4806700cc2718c090006059425f849f02d638846e28477046207e470286351cd61d2c3aa8a828463138c604800302ca12fc24f80f301f235448968d2282d7000c0fe8dc08067000c03d84e31812059425f846109c630240018165097e127c019867f1cca07f48548dc8806700cc2718c09000606cc6f48ded03fa18143548dac8067138c604800302ca12fc24f820f10f23992001c165097e127c019838306e206cc00185ff18123844674925504620bc471c825f08ee05ac71d8c7507d60c7a0b5c7510e9e05aa118c003006630246749255044e38442ff8165097e127c01681b30cfe29dc71c8d190be611dc40e8823110a1d443a786631c7605ae30e89cb0bd1000e0b284bf0066000c6748e37007e05ac68c8a5d00660bc471c80691b724c8c118416b82d600fc0b284bf093e092c9528a5c846305940198e11005a226c84881fb10fa37ec7af86350e4e38fa0b5c0331c6e377c0b58033005a05947088e3705e238e46ef82311a3212fc24f8069046638ec1768417063f12bc6a3423389fa134a118c5f10bd61ebc0b58e3b09fa351a0b5c1f71b71000e001816b04620bc43a882331ce50bc60b284bf093e21e2118c165097e127c0d982311c46181433f86a905e2376a118c61102ca00b42f882310c7221f4848889b0aba154c2a5855910f508c638d872107be1d442ae83850aa6152c0d98e591cc2181438f935082d7000c1ef8165097e127c3a883830e9e0de40d98e651c4208b4302867f1a461aa42f48de908f2)))) (q (q (ReplayFast.packedGroup 6 0x1874346809b0796013c8e485f90cee221433c872f0d6a1dcc3c7855520f919e63ae85450a9a1dcc83e86b28cef19dc33c825104a6441c83e86b30ee61514961488584a20afa008c08b00860042441c3a721aa2fbc849866b0bd121fe31290930ca2186243dc6f919a521e630e91ae90c301c421248518ca2189c2f44849a202140c36d482d8df24372414c5a323a9208e2ca8f9f0b691c3e38a8f010e1d20860238db70812181c3b0410f8ca6023423640118022043a40ec01118811fb6008917e8fd700446e347c380222a9a3d9c01113fd1ebe0088c66829b00440a640d38022034a3ccc0111a951e3e0088d8a8e4f004455d40db8022036a173c01105cd1c860088dee8e3f0044500471d80223072373c0111b111b5e008895a8d6700443d946a78022357234ac0111a6904de00881368d27004496f467f80224a0a331c01123dd1986008911c8c6b004487b4619802243ba2f4c0110bd1009600880248c2b16a437b876e8c1f010420145ef800635e46ca820703e236c22f3c6231b5507ae0f5820119b1145e0018dad1b2207bc66e447d80220f0c10c82c520d238f40be8381257200946798b9088f7013467e920d23c911e601e8642847306f411c4417882e11e478784771e1511e623d847d2055105e8218f1508f240ba0f2c34d242500661e2814f069a4892008c011082e00640f244b18b4a1dba1f8c3c721690c5e451831703fe080c0f58fdc862f0c5c0f691b8845f0e0c11743e1840207ac1018eb8862f3f340f88ffc85db16442da422f8006096a109ce51033507964d6878b1421006611781e5003227e448a8a170b1e15ac4d6838f042612c42c389cb05da16d443587bb10ce23b2109c22f13f2006448a856b0b1e24cc10989ad03ca285c1f889ed0032245411789f910d221ac82f87bb020a416408c898b027a0f844ba401fa642046200cc1e50e9a0c5c28b85ad003e00640708a17135a23b44ee8933112a033c15b82bf1e790c5e18b81e5045e16c42f389f913da285c4e5858f0aca137c903893302e60bb44ee85b508ca21ac3de84d91c8d17ae0a08fac87c30d441f045e3856e2ec22efc5b50bb320e443645d1874e424a258c179096105ae1e6829e82cb05ac0b2455d81a23302298c7d70b69145e0bb858920d9144687c846501ae130485b4509800647ea271c3c5029e4892258c74d23110c5e0998316895f06f41588fa8895b046442884f8893f0a9c209c21707c7035c70143dda2a6046218bc3dd07c60c5a1f5c3a903210fa62c38bc287c30b141e391da87bf0b0c19d86e506290cce28c8f9885c3160c28541e583ca26b2008c0110046239a160ccc1104a1f2a109c2130b6909be3648d60842723b426489dc83cb00442ef85d90ba2178c3c4841283430f1c77840538faa2d92008c8ed00a600442be874b07c20f8c24f40118342157426a89cb13ba014c3a580190022007c0708933019e0ccc0bb91231a06027c48a41a187c2014c2be83dd0342128400f801107d219d40d580b483430fac4de81ab07be0f7422c81a102ce138a0d0c0530a9614242be85bb0b46177c2e8826f0cf60e9c3ae91950d4a004400f80b707be0f7422c807b034215543a586330bb205b40b0864120a2485402d81e505460af4256832f03aa09ec1608213121e27544cd896d06860b82109c213135a0d0c4ba42138b4e084c3f6905f143a23b418d8932895b014c2be85bb0342168c2a584ad0a2227e2256c5d90032431c2ef868d095e07b4256899b067a260a256c4ad096212ac79844ad9fde12b479b44af8bb2006486381ed0bbe176434683df1fc63cbc7f484af13b914461ef8215a04e405c28c8f8a83cb17641ef801904b2085410c81e50a2227e40ff81eb1fae3f7c28c8f808a23277450e88ed139647844b2426f80a615f42dd81a10b4e168c2ef85d90a961a34849836906da0e9c15f829d13ba287447689cb13f249ac499891512ca15d423284c30a2d014e288826f0e9a0fac00c8011003e26f44ee891511da14c426a8333139602dc0bc9089013e014c499453191da09bc48a85a50022007c2dd857b139602dc04f84c31e1d09be0bb857f04dd144650b8a1d0efa26b2284c3dd07be157422e816d0aba177c2e883dd07be115c26a85eb0bde0ccc3a586770b7209bc001838306e20dfc2f1801f0a12285c288826122e6138c17d86db0e8214c450845ef82ee24522f5c3dd07be157422b84d508ba007c0bf89370b7216dc2f589cb013e23b22f5c3e107c62f6a2aec3eb1379152e2be91e8893f05e424f45318ef22872288c9cb0cbe2542284c0031b4a39941038e06846308c480344f18b4614aa271c3dd07c6296a269c57d09a3168c2dd449f8b4e15820d0c019003e068222dc5191dd50fae1f5842d003200440424417935a1e0c50e43f18d820f741f18bec87d70fac21684db07e108be2d4822e87d70f741ef933507d60fc4199c3e107c60cca1f8c3df07ba0fc47658ecd085e3b3a1f8c3df07ba0fc421b843d20510fc61ef83dd205610cc81b43eb87be0f7491543e98af64b8a199c5b90b6e158218fc34d21590c6e06788fa845f0f7c1f1822e85e3027c93342ed93ba13044e5426f8e9a1694836426b89e60fc2119c03b1be908c680985191f0d08462e585d50cf505d628592890a1905ae1018165040e3fe20b2d01b03fe402a02ec4530bfa) (ReplayFast.packedGroup 6 0x174c0da800f036e17940dc893917f601fc626836902be0ca402b87190b4a42d434786a705460f4c408905f1b46276245cc00f004204ec45c80cf13a6250c092809d1dcd22e67708f1b013a04944a44885802e00740d480e112e20b7c3b3867b001e02dc4e3888511ee3d1a442c3b30716233c4428d3f199e250a3b3c3510cf60ecc1c5857d0352005c00e80e10ece22e446588d711ba1d749488369117a0ac41e9881120be0afc87c92e71185237635286c1082a23723b3c3510cf60ecc1c58767120223fc485921b056e36ea480c3b30716233c479c2b707a5233e1d988111026417c3dd8da306ce26fa442c3b3071606dc0d99291074e096436082a307a62044409905f0f76368c08c89d28ecf005c00e81a901c2003c44a80b502da176c2e982bf12ca135432181b503660adc652467b8352003c0d9801d1202233c1ca867b06a225e41dc8997243634fc3ec89930f7622544ce80b5127a24e45fd81bd056602744428eec8cf7233c480800f002e00740708997019e19ec44a80b71326027c770467b919e2404007801d016a24f404e8ee08287050c7dc42df92e20b7c1a1892285bf25c416f887b13950b7e19a89e312e21d2c00780210366007447982df252222541d386c1016e41f409d89a9066e277433d8767013e24423b3c1b5037225f44e88329027a4a8233dcd0505aa341a16fc8f3036a06dc33d89910b420f0449d8901127a25e41ca809d130a1f2c82f88af254223ec16f830d01821d9c4aa493b93220e2c19b893b11fe02744c287cb20be0c6c4bf4985866a003c4c28181023a01fa4c8c9b3066e264233dc8f3066a06d40dc832906560584007801d016a0cd415f89bd0afa17842ed85d3002e007432191f70eb2038433d84d512c923ce19a81b5001e06e446788f3066e0ecc2d088cb065204f40af819900fe27724f1c97106d224e41d689e3119e26746d0899693c70d0c4b849dd8fb21eec4f48119122126164ce833711fe04644c2499d920204644ce49d582ae435a4e5c535066e26a24e1c6c120c901fe2be8bfb0d82143c3a0850d00fe1db24dec1b503663a8a4d6c5a922c9266e0bb874b075241f247bc90b019e23da4c5c3690651260e19b8cb092eb1b9c86d47078e0e239a20ac337082925b631091a892cb3a547448e7f1d3203dc77146a7853a1a9c14b495ba18625460098009016d24de162929c925315e41f9909b0aae142a46ac2c5069a0bfa44dc7430ade1ef23afcbfd0f121e1c60b8535183d0b0616088668e73165c263840d097514d624f8abd17fa0e3c29a8c150b4a2c4c2cd83b314d623543ec87dd0fb6417c39c87bb0f3e1e744088c1306ce15e460585bb097e13546078c05019e392c20685390a7e12ec0c28683023a4b1c3b78b930dbe0abc29083d3176204f419a87d28e7314d460a84df14d6127c55e859b0b4a1f643ee87db0f761e7c3ce8367181615ec2dd8c0f097e13540678c05081a146c39c84ba8a6b169437b924f053e0f2c1d6837706d2239c4948a6b0e761cfc30e868f0a6a15e46514535893e2af460985710c3a17ec5fe8b13071e2e4c607809b0d1e43e469f85350bba195c3ec8c0b0f7615ec3af8187030a16ec36d8095023a135444d8b1092532e4c5898a6b019a2ff4157849f157a0d4c0b4816317a20af48a580e51826049478c4915930e220c3498915183d14461109310893f303c28881ab182e2ff43c58789183e30841d489391826159424f84c914d514460d58c1717fa02544948b13076614445358c0f1267368c2648d388a2324a458981ab182e2ff43c187891846308453582af056a2e4c5ab83cb0a2124a60d58c1717fa261c3c187891846481c6104915868a2f42487c6f50d164c52484c46509861ee441c879f0202120425a807b07ca289a0cac13d03291fe62fd90988feb1c1c38085e88a6b2ff41578b57042e2c4c06683b1071a2af404e8535035a303c87c91d10fb21f7461187bb0f72356c0818c21097e152a29ac7f50ff21eec3ef81870a6a066a476c5951c8908ee04e823b06b523566d18c0e893f23b45ab87831846261c3c48c21240e2c4c2ca83a90f16307c49c8c1319f21ad495186010d4a162c3a581770322047446a8c0b01a61bd447e8c1511ce1a0c345849f172523f626f85b5236613e246acc1308de235433d86510ca61dbc2b086f7022523b63c18c23130e1e24610920716260ea43c58c1f1272304c9518cf90c0219ac28888950d660f2c6058b9308ca035c46a884491cf16a43b748e38b164a8c67c88831409235646a8b130b4e16b460b88e31845235660784650ada16340b988e7182e16942d18c23182a1d1446a48e7981e13040b984650ada16344738c230b52305426f85b510d2417c40583631b4629aa473cc0f098215b42c68a6b0a620c6a471c78317f9235626f87bd0fb20c6c53548b78f02308a02bc57d0b4616ec5fd86c1263e49bc93d804b00ad22d61d1875c8a230e9c4c388951816228c60b878b183e24e45f7829f1826144460a866b09be1d6c9518a3b0d4a2af42568bd0914716942be877310fe42d2288c74d130e19e414f86b30d6a30543b987710b361694341878f181e305c2888b92895b15c409284ac913748dc25348918b4a039a446c30d06123f52444cf8906163dfa443c02311c5013e02e861d0bf23524027467781060204012404f8ca2)) (q (ReplayFast.packedGroup 6 0x3c4ba4677801e19da428c00f10a11fd600787f490ff003c43f4883801e220a471c00f11c5228e00788a288fb003c23e481d801e20723f6c00f0fd91f0e00787c28f67003c3d947af801e1eba0a6c00f0299034e00780d28f33003c3cc478f801e1e3a393c00f0e4d036e00780da8e3b003c38e46e7801e1b9a3fec00f0ff91ace00786b28d2b003c34a4137801e04da349c00f0d2519fe007867e90e3003c438485f801e217a31ac00f0c69186600786188bd3003c2f44025801e0092443d16b0eb903fe02689b8801f003c07f4497892e07d41008f2081ff221c07f89a893230d4c17d49878b4642824c2c3a30db100761c5801c92ff0d0c8c9497d814636cc6754887910e284c3c489a881ff06ac07f48e9873e3c02007c00f11d125e61e4805492e316140d64963a50e4b043b7450980d200fc30485088f1b042402c878c92ab0b2c95e494d8c163322196c6f3059a0cb2332c5510a9e43f43329270915316ec0b488a8851700f414549478ae611942a149438b0624f249fc3a925ed24f62fd85f90eb124ee084830d0289198e0a4866282cb05947e0492f8b5224ba3ccc34f0f310df61db837c8a6b132429a490187722402135c03704d524be0ab8e6c8f4f000c3d349238006480a268c57909a124561a889d49223160c4e1490b8af249ba01cc5f7007124162fd929e87070dd41c1449f80064822247c49f1579043e247810e8d5317fc4d1422f86e208ba0dac1b50d5123e63368d7291af112c8e148cf80063632465c00319a922360018d9084530e6411447fd8e9639da1acc5971c9d0c1e1ac83068f330f0c3cc437d8556366a163c37d058d1f7e1268eb083930e2c0e442458006091238fc5971c951c761a7871c8d4717e44a3467b800636622f2c3530ff9176e1a88d0c8ba70e9c846438387061c7a2e1c5a921ca14443fa43eb8b521fd43b941b7859a1a8a0d9c6c1075204cc87a8d550a1e170c444418d89d2142a06fc2a911b901fe1658149226101563a5924680430f2c1c3401d876649a40824017813e2372007c3eb001e0e9c02a888d112a005c1e588871246007404a89a9125e258c15788dc803b003c1d38017079606dc0d982bd04b1005e00783a7111a01544cd81ac801f06d400781b3003a01fc05a818d01be17941f5894313360f2c1e3888d00aa176c2e981b5002e008467c92a323ee4564320888711ce1cd4467815d061d179615d800f003a01fc05a899b00aa0f2c33d802280ff015403f88868bc305a4285407f80fe13244ec407f929a17942f0807f0792266c48845e180fe17842ed868f017e19ea2f2c9a9056a01fc1ad809d0fa21ee4083807b0bca0aec46b45e5856a4b4c06081b5036e0f2415f82968a6b0aa406892d280ff01540d68889026204cc0af816902ce0ea44cd807f0b0e174c2f2875d0db2008c29a87df1196233e33d83c7093d232e0da81b3061e1cbc75347df80aa008c4cd82bb079619ea1f5c3eb0cf723e44d4407f857e01fa1f5c055110d0b7e2ca8d2a83730e54433407f81be06e40b3816d05be222403f42df836a06cc7768ef703da3bea0dcc0df0372162c16f41b981be06e41f582df80fe235a0dcc169119d037e15b82b3127901560d58055135101fe485867a80ab0b7c03f874b0bb6174c0da81b7037206cc49d80df07961f7c1d38261070e190402a8afe8fbf01fc49d85a501be4b1c4658289079624441c782df127e1d2c0d48a0d125e25344ec83b3013a368c06787df1032340c1e9907d068a0e8c4b848cb80fe24ec06f83cb035248d206fc1a905be24fc03f85db0ba606d40d980df112a0aec320894281bf241406f807f12220e3c49d82df127e15f43a585e10bb606dc0dc8a0d125e271c4658367013e340c76f87bb0576204c1d383d30eba0e1c19f83c7122925266d483669287329418b407fa0a201fa49fc1b703660a8c29a83a704b124ee50c87811419248e26689c691bb23b40668e5090370d4440d48b9873e0bea442d2bb0b7503fe46e80ff110a168c37b88b89243057c297490b813a027c49f40ff81fe2372482c3b3076206a449040ff910a16944888a13035201fc010801723e205741a98905073e03fc0b7811d227e1f2c82f8987125e23a490d89d881ff14d403d892f11d225344ec80cf01fd24160d981b905f6047489f87cb20be261c497810513e9202626f84ac845705c4408881310121eec1159304854f0a9c1e9488d82f22232480c14122f523fe1d88ce691f31e0c50c48f7813a060246eca130f0e2832446c74d079a41f2176c4c905d922262c583ea8a6b26a429a88e8861f237418788891f090c3e187888d1f992376801888d1f111b8e3718f4891af06d40d98ef71d0a07bc77648cf836a06cc97848c383ee3ab2442c885142522e62f085db0ee622e43b74535856a253203fc07f142614d44d488e9119e064c15182af12c6230c44248cf835224ba29ac971035224bc29a89a8919723a406689628a6b0ecc1cb888510f623a429a927913b10c56374831491870f2c91a48bd85862b1a45cc3cb0d1d22163be8a188ecf15e42dd407f835601fa33dc8f901422412194c4d50b7501fe0d4892f00fe23a216fc00f003a02d444a92c480ff005c00e81a901c225c416f87670cf60ecc1c5800f110a225405a807f1172242c47c8bcf1b4501fe00b801d035203841d985e10bb6) (q (ReplayFast.packedGroup 6 0x281c266858f0ace0d8c08e8133229a27c21b1c2f1140e159c2c784cd07aa0f6447585b510d620dc24080a112a60e940c88585034a27c41b1893491d70bc450385670b1e13341ea83d9122d22ee17885690ae627123dec2f113ce23ac4b7454382e61e244af41b38366255c2a187891355150e2a1819312ae23c44d883b313c2132445d45438a86255c0d287891249150e0d2893486c715940b9858f0f7a0d8c48d854310d11ef62b2858f07b60f643de886b1237246c2da495f933e23ac4b5495785e22432497c2b5003923ae3a183d507b60f642b786b113a906ce178890d0b1e33e43528945036627ac1ed83d50aca13d4426886b11d624bc2da494593561e2c507492b834a24aa468c78911a124be26489da923713244f0482185e2008a283c3a90b162084444804b0a0e1024301893e9233114c81c4917812a177c240490d80462392178c2f113550ffe23385e885e30bc44dd81a912620ffc4ed49078d061b7c25848f58b46452a1ffc8f511d504de09b802507fe142a481c6cf20e923d626388c491c3108c21285cb00121012466c4051215232603a90ae917724d445d89e0918b0ecc45d48bf8012483a45dc0cf119120fe1bb836f11451c2e1e588a285e306a417889308a3f15f42dd44ad8d5e12b21aec2c5069a344a178c17306ba0bc4468851f097e135438589951332167c4e980cf12ae23241e58363114623841d489028a3f0d7428f82f10a9626d2178c35d07ae0f64385854b097e135446682f111a623642cf89d3118a0f2c96488a30d060ea41d384b3117622fc837883e85e3033c06689c112be0bc41e5890d11df0ea445148cd876623244e088d9119a0bc61ea83d906ce15d417848c987ae0f642cf90b903351c2e50d851f8e1616841eb83d90a3e12fc26a89c111a6033c464451f8e1616841e0874502e623ac28f88ef1382368c3ec89c7035615c448348ef8a3e23ac1ae85a10e8a05cc1ed83d9112a23bc46689450ae2297c66648ef91d6147c0d585a107821d140b98da30fb2271c2b889128a3f0d7428f88950afa16ec2d185510a9e06ac4f583f324e243f40b392fd25b5147e38588eb0b420f041eb83d91382033c6d187dd0f3e147c25a470b8e1623aa470c3db07b215d440587cb06ce26aa466c1ab12191c2e23785a107ae0f6428f870b13b6232625a88430fc223ea385c0cf13b5150e82f8da313c1147e4ed89c9098623aa25ec70b0a5d0ca62bd832888870ecc1c78d3e86bb0f5428f84bd13f6168c1ae857909ca2784464841d0886386470e92e50ac204dc04885431e95110e2cf817307b60f641f98443088a273c0d588f11232033c261809f0aea391c484880c9193168c2bc89e109ca0f541eb8e3324f638bc814856102aa052c1f983fb1a4a02447a68543819e23c21aec4bd136212f44f889e1076627b40b9859f035623c41ae88c8897b278c466851f097a246c1d988ef13b60ecc2bb874302e60f6c1ec859f0a861f840cc8da3027a23844d6877d11e923263ec8da2897b233428f84bd07662324477c9df0b3e27d43ec8da311dd23264ed857702e60f6c1ec87430b3e150c3ea913f023a0ecc3f08199027a368c42e884f07aa237c08c84f511921a941a9816f122e1d0225ec17307b60f5c1ec89a111a226bc4cf8999019e167c44d87d9107e43e418d84bd12ae26d43418e40919b147c3c388cd1237246c3a1817307b60f644d0899913ca23442bb85430fc20c6c90d89b5125e25ea48dc59f133123360b989db13d6167c4ec451f8a3e166c0b981ab119a27a41aec7bb07aa0f6c1eb83d90f7a1d0c1ae8e311c3623c448c81870886111c72380f919dd23362cd83db07ae1f6442a81050a3a146c09e86df123623344bd83b31b46260248dc7d910f6259c0d589770aee246a4bbc7d912ed259e43d896712ef2884478831b13c1259e1a8887b035605cc1ed83d90e86150c3ea873f122e05bc08e913f123727943be891a922f020c1ea83d708a6171c814451f8b3605cc1ed83d707b2147c50f8743131e26344fa87d910aa147428d813d0dbe27cc2a187d5035623bc48b8e4522a244fc46d8967139a047404a81e509aa08944bb811913dd27ce4f98a1e93eb287c3a18173138e27ce2bb81ab122d263e2cd86e587b60f5c0a0851d10b61f84082451f87b6263c37283b90282147a4c7c9f3131e1e1c4bd49f393e61de43c089b093e7166c0b983db07ae0f644f489f30e861ef442a851b0dbe1e1c66989b493e727a4510859b07b60f5c0d588f1123226c44f9851b0dbe334a4f9c3b302e60f541eb885510b61eec4e387e1259e38c470d819b01de03ac22184471d9d27a64f48a1493db15c40d5891893d315dc4f149e58356240a4f1c1ab122527662b789d893bb0f1c45149d987aa0f6c1ec87430d562756936885c93a7167c06b83d707b212fc25a88430fc243e24e8c3a30d862ce240cc81901a203345954819976a033c581480f8b22204440c8825101e12e429c85b49397036c0d149c787b20f6c3de49c38cd217a24dfcb3b1932033c54947178afa26f4849875906d20e8c3038717249926f62488fc6936740ec28c8f9693532f0436492369347087c049499d933a3b1c0f78fb0933b07b40fc8eaa93373e941028fda932f0864150499386e641fa1f5c61f1a9200f4795400f801e0faa2e1c00f0b850046007801092eb) (ReplayFast.packedGroup 6 0xe5469f401b8b16006a406c0cf0425005e00b8803151e2344623892d166a0ecc49387d920be1eec408884719662034572838f112a245c5bc83d3199a0d1465085ab17d1211e1d99051182222545f48b79199e0cd419b8c1503562b9408c8ca10ea72fec62686690d290d7e1a28ccd0ea61eec1af8846926b13541f98458925b06a400b48d1988e200c00b857d151e320c64984c303562b9404f83670aea1f443dc88391afe197484983a7122e040c0678934901b06ac00b47ef874e24e22e4cbef0d65110e06882c085a71a0c4ba428f91f217a212bc6b3262907063f7838b0762085c16992b6815b02b40124017925a005c48d41bf837e07042e441118b1604c436183532632095c444401790062a3c08880172216311c3c58ae5192632cc221891716f20d6c96987bb019e204c59a8c0d182a0cf414744438f1632cc4a58442802f234400b8ae5177e20345bc8535192520365df8ae5112a320c1b3809f0fa2324c3dc9184802f2b145cd801716be14d461c401797362b144688017112a05e41e680bf249e30b4341880d18722f542c880d1072a0b024a5cbef017e251492747218212001a088c8030b162a3c623878b1966044400dc94f0035044667c86c317d20e2c0d28b35076623445df88ed20be20441a183d280370f2c1d481770e9627f44a58cf925461ad435f82110f1e1c8436e8111059e006c444494b875233e460880d30d6a252a4a7cbef110643544a5c78f0dea4c52003c1450f8e001a4a2c6ef0f1d045e08b84ee888722545728b351926110c64149318ce219ac2f4491b988e1e0c65b401797362b1458c8017112a30b2401c803151e0adc623491785662de2145c28b0d6523465df82af188d09d60eb8274830f0e540c34017899a005a401c803196922ee39d91170e81215e4a8911e900722ec42b88d11006245c623480387962a3c43d81ab2592493434586890d6600f40d48c4710060e44572891b0af623948f488b3097e324c59a892718ca033c2cf905f1762204495983d310be0cd43a0491b8722324c59a8d3f1905215e42b88d19236311a42bc93111762a3c623891710f62b9446888570af623948f481a918ca324c25f8b351032167c03e8bb090af21ec60a88d10722320c42b9150926b06a459a4931835622ee45d892d80462a3a468c3b111a117263cb85c89257164461c48d38986033c46942e98e9e4342130c3cb0e9a08643b480b3074a05dc17482610b9e373c02481d085d305dc1d280b30ed20e1c174826090070ecc40149279926368c59a4925873e1e3615e825e826704cc3c640078266001a3cdc1330f35172609985c890ef04cc43b479782661e5a3c8c1330f21246e3be8cb6922f1e1c659491381f64002486c65d1afd23c62cf80cf058123ae2b786b1251523962bd84d523d1238e5b888da91bf23ec46cd2570201234e72888fa91a30ebc5c748c5855e0ec410b8d31199d22ee3c48c4684db373c3874107820e09b40804803875e2c3a3cac65d12f9099e3ec87db0f2a200c1334855874e228a40ec3531cb52036312874b22b228f47fa8a3b058a49ca166c62b05991b9643f88510a510f6e2d4836906de42d4975800e87af16a427285830e961d6484986cb06d20dbc00792e9216904ce099894512ad0bc62c186350eb10b36850842b00e21262099c133135506ce16693088267255c3c18133075e0ecc50d8989181a24c2099c9570f06286c09982f10dee06cc4068972836704cc4ab87890f0606cc45d413392ae1e2450a881d12ae1e0c09983db07ae27dc4f58a1b0b1e06cc4b98bc3147627442c3898913921b94498924f017e1b7c3288a370d6621545f787bb19d6253a0d9c9570266046409287cf109e06ca40ec9570f06286c4ab813305e224e42d58bfb074e27dc4b9865d129e2074626828b0d6619a44ed8d211391207649c83a7129e04cc19a83511312464c15889c9003a207449848bb94360a7c1b48a15127227aa455c6fb0de217a2410c33507a5203636185068f7b160c3ae875906d619bc33486e712ea44843c7464f89d6193a3b0c65321251616161833b0ea5150e33887608a0f0d4c39d44f78c2a4a8c31383a90c2a034c32888e287b31fd400788e7079600a21eac15f111102be30086d8815302a4057802486c722ac27d41b387aa0f6c2b284f6826726ac4ab878312ae25144898133036626ac178ca1505e20d8c3c488e486c71e2441041b3943627dc67c86b5254618041d4893903661bdc30a8db710a2248444441b38d6a18041ea83d70c2a21448144151879a0542099c91305e224340d9854302660694493899506c623144e0436389922702099c1b30a86163c1b184cd0ace1614099850707aa0f6c1ec85b51c36385c84f45858ace0f541ec87bc8a87163c1b183d507b2234c2b385430b0a1ef648b88888b0b159c1ea83db023a04cc8a688de8a87130446c436386c6150c468858f11761d0c3c48995099a0f6c1ec81a50b6a249443481731015150e2a1836311760bc447289c505e206944068099125a23c40b9859b0b0a1ef2406c2f10e860f541ed83d9034a24b40b9859b101a20e4475848091e30bc404a80a103220e944a548eb85e2130c4eb454386c60bc448681330262047445d858f0a8624ac1ea83db07ae13dc4258853146e1b7c3c4877b124a493c4da436385e20f541ed88f1139e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2222013c02712ba0e024f8ca531462035c54347978f2e3f0211fcf7303f63d8a0e3c23f038e44aa4f7d0c119c6096a443c74b2546162c44349ed82c619824edc9db0a5d174e2e98bb7019e2c12443c887126127ae2c892768f2f4c343cb49e99e463cfc0f88f2c8f2f3f3c0f8900a8193032406187968a4f0b5c293495d8cba257225ec1570979279e2b3856518f90b8627282e0902f17e440b46618836187c297437b86f6046c33046678b52199a4f2c0f11ea5278e22f84590bfa44324f0cf451ff203c476249df8e1a0cba4edc4eb0e21275e033806b24f506de27581b692ab42a48e2832e82b305644aa41b78e0a06da383c9d7019a1c1a4ebcb3101a22c22422cebf1ff607e47e8478d8f1a494c1058844930326043a0499d9ff6403c0fd8fd093373b3c78780f7201108be3a78977045d260622b898108bd1dee39f877b0e811e163c2899d1335275637d8478939f26d44e5c1fb137f081c7d249b59f8607b47f8498180824bfa4bdcfc112e325c410381ed1fd925c680d81f11fb1252e9178528924f172c8f649258b9e175c3214921a44614ba461c27f0a5d14c62ca853111d921964618ea4908b07cc75a4785933a3ada3bdc60911551d86455873e8c0b097c30282588e0f033c5dd46e5899a2eba2e9c0d1019a2cb2299c397072a2b32250c3b3055e2492071c0e30942141e53984f78f162a4a250c0e3021e29cc44a878314fe2a5c2d4816b25a21bdc5178a4f150a24fc231c46501ae2112087ca730f122a52071c0e3112a04a408783d58f0a05463c58789198504a63bd87830f12331a087c5b102d6038c09481ac81c7038c272810f02a21dfc3c285a9074e160c1eb875d0cd619c435d86350dca1c1a0a8c10f01c613942d887ef0ef616a40b592d10dee0a7c30a852906e60da41ba83770c4e2ca40a885e912e24baa0a8c6c50e6e17e42ff82bd04b5043e07184e50f161e0c3c4810f122e3314661874d0b52160c1eb85d30cd619c459d800f0fea0ddc1e585611032118c64c410f8f121e0c07187ef09ee331a071c5b102a20f543bf8785021e458425080e3035912863c2877f255a25cc0bb83112546273c4ea410f82a20f543bf90fb0f0a275c4a583a70b521d340bb858b254612842b0867107b21fd4087853302be06421eac151255a25cc3b0877b07aa44e436189cb0df6141a1eac15107aa4ab44b98c3b17b22b242c8932112f50f560a88973255a1d843bd81a5130230c458d8c3b18a6033c18d83d50fba14bc3cf840b13691d860b592d113a905464b9878b0f061e244328c99195232246628cc308ca159487d8c1f075e1d848b0815115da0e3c69f8b3b01c705e405f82e701c505466619161198a16a464c8151254626fc59d866b0fea21123b0d0fb183e0e9c2d48c9908ca32a45f8894b0ec22bb41b3809f082a1f44352890d907224343ad47618e9a32640bb83110b1633e44df8b3b0ac24b743b0884490cb1e243c184f7124e32746468cc712421b0c51d8cf90cba2bc4432836692431e243c184f7198e0e9c6468c9d124e2fd41c589db167e0ecc6d180cf1a7e1f643ee8af1106e1e7c4c0858b254626d432e840b1afe025449049db8f0613dc64e8591191a249c4b981a515e22766990836689ef1e242d885a902d64b4437b81ad09ee20644b9898d19362cf4232884493af2f646278c43159216145fe4785989e1e14628477b98a61dec62849d59636274c2ca85308eff314c3bf8c4e82a305440b589fd198d24966dd88ec924324840c8415199860c4466240e3817e05440718bd7224a0874328892493a72e7c4768b1a93a3132461d49ab93a226ac58b49d1819e034457d49cf8b5219ac33882e70fea43924e6c5471ac5272e4988a3a939300f43a049c78c56187c22f47c389ca14a403a914a81c7054492780bf01c62f5c3e149c5876a0ebc58a49c185e6350a4ddc2af155d1fb62c387ec936b164423284c109691ff63c785c28ec31d843fe49b18ad215ac56649af8ad6159456149ab819a2e624d0c52d0a5205548e0494b874e151c275875d1296424a4bcc21912f1267e36d873692f706e491c812518551ab6356897a87f70fec22e497b92f62a2a4ccc17b240926561b482588a870e9c35f8542917b0cdc45e495392a602ac012493f950a130453f40218e9a0864010412f874a0094053812f0321239e1a1833d14a91e367628fd903ea3fe23b4d0c10bfa3a8a167c5cb0b9e173416791028ce725dc65744f789ee0f560aa814b014e0f52250c66b247624fa130ca3d216904a60d290fb0b520e940bb858901661da4858812f0252057c25083cb258e1a2413087730ce61fd2250d0fb0b521d340728953132a0dd43c6876b1bf208f4250478d91ce1c1c38089770f1926563b990b5256230ba4c7c2af1791056e0ad8159004926363c48c8a93132ee40678b069303162c37d8882922b462c854891492fb151c908497b95321ac453149778ce619b42f4495392a60092052c70d0e0a029244bc6c320e9128626d84a1112e12924b9c4c9099a31d217ac73705ea1cfa4b7c0031dfd25ae31d863d0bd1259e1e489ca92bf13ac2964957a5d623e24a9c66123c50796854924b210902b60ab81e4814f029c056494b8ce21b62493c565124d24b626484cd1851249e2b38c80922f13242668c7691a313942c08a5889ef1bdc27b852e908f) (ReplayFast.packedGroup 6 0x297c5d04381869a055c386832f0c5e14ba088c483173d006600c8111173d09b6420835a83d316b40bc864e803300640888bd8829f027c04e8b4c820f103481b4019829e0444083847f04da006433c810e803300640f489d1070204e423f826d06a61b24137881d057a02fc92787410c4a190c229844f0f190e061c0847f04db0e7c13643818cf2043c33c8c45073e30ec26480d105da21b43dc80bf1b3a087432882bd04be0e04348414f82220f1200cc2c5069a053c00c8a411ffe126223fc0e3078b06945648c3b14e614d45b1426d879a05e405f924f147a189410e826c87030ab4539423b8d0a30ea0c1c1290b0e1642083c1110efe044462983530fda15ac2c9823b01c60f1400b81290b5628ec44b8a7317fa310c32e8a43125a1ba404f85b5070221a443588af10a61eec23f8d1d0306041c09e811d0fa508ee3f682a50252284c51d823b14e5245e4e387188fdb0694564449b8552126a11dc2170cba08ea327c5870c9e304405f924f0d66463c73c4795873e1fb22c8cbc3025113de2c785911925086e19e8c2282a3086c8f1411182a20444241444389922ed20a8c11102a2110c3c1878b17f2298c18880bf17ca2ad4341859101a20e3c29a82c116a222545f0444382a204443c5878917ed054608884f702a20e8c08884430de60df42d581a50f16279c2c789f720aa276457646e589922b7a221c2af02a20e8c08885b1034a1e2c1be80bb122e0aec26c89f713d63bf21becc4b140d05460a8811186fa1b940888a610cf22842088c6e506fa04445c4867914110446379811112ea163c1c7878317ea02fc44a8be30d06110c5ef41118de6044444b86790f2a1e0c57847958f0615ac2c78c8d099a2762372c6e5149e1b941be879514c11e864f88cea8f2b069451283a3147e28446258a3b0f2a29fa372c37d0f422e240d28aaf0ad62a2c00b858f168e0d6c3dd886b1786161c37285b4951705ac504c78317991e861be87a112ea0df43d08b4f0a6a2f8a3d0c353034a1b0c3c18bc31476161c3d084e315e11e865e18587147619743c186c306a60abc24d8b8309c7282405f449b842e08ea1bec37d14bd0f161cf835302f20f1416284e309361e8434a4a5f8f122f2a1bec37d021d1fb61a986c90bca4c6c3a0873b05922ba21bec1a50b621e0c3c48cc70fda2bbc9278c21071e1b7c64d80d106f9262e3c48bf292eb0694559483d85da20f439c4679879a19e236ac6d5210d1fb63f689c4826f160409b48c787661f3243fc1fd1e4116be1e386f906a2052465f43ff8946433c1fe83fe86d70dac2d747fd801a00240ae47ed981a27ea3ded30b1d9d1dc68c784950db517860b48fb50bc11d4e31285e88a9b15342aa8a8b118d0b2e1b5898a825b0b2c09692808d77165c52f44e18ea61ef4334866f0d761e3c4ba42578b0e0d3416284e107460f2c36682568ea735b43de82f10d961b9e34589748c9f304449c86c117f60dac1b490e90cd21acc2f487710c3a1cda29dc35118221d4a0e0c7bb260a060429d81c08b87170c334866f0ffa1fd435e864e8b87161c97d8d6d0fda1b3434585c28a234aa489d42578d7a095c3c790cb0a22077c34946b58d1218d212bc58710fe144437340d38796304412b80d306d61ad43c785110bd11ad635a90e884af17543458256953319a433786e6951b19bc3f64a8b90fe1dca022c3a90b164a9c0224a8788ca29ba153c2a721f11f361c787cc826b14bc4be8851212504ae095813500492a0e36e86f906a21c9c39d45c994761b0c1a9866b0b921cea4a7c3cb129e151496387730d1217222c1c4e50b0529c63c792c6895b137c25641c5838a0092537c5972599228e1d188a294bf05c493284df00a51a1e15b8686865b04f4196450d8af214321bec37d10220ec4155868694a7294c211431585860c5252ec46501a2130c2cb925e8f9b04641a187cc94b31ba44c14a558146472c6754a5390c2189c854829a949311843108458948f1bdc258498d931a30c2521c78318610a9e830838d07620a9a51bc819149d27d64fa8ac094630abc54a4a2796c6360c61d4a0f86ae219a33cc39f0e9a1b0c51d8bef0cd619e238ec62504d90e1610f8a0e869f1c741c2834e93ef27dc6184a21942229ca50fc9c502d627ea50ecac90f162bb250dcc3b0f16326250ccb630f162dfa2c1c58325da0f5a50bc4eb261108e61598238942b2e0c509c78316c528463c18a96941f0f0c88a44c189822caa4f9c58b254608444f9447d96361e0c59f434f869e11f2506cb3b0f162c6a505cbfd0f16307a503c5b10efe321c3c58cc4940b26640124a01908227e24f8c4c1264127ae050809f1555275657b8ceb1535251e56f8aaf0d0a2bc2383c70713e123f63a18946824f00dc09344978b1e23f215cc497057125ce26089ea92df2754323493f92e624fa17bc2f712dd2466223891893ff17e432449fb87aa2db24e2c12921e114ce1c585328ff30ecc4e246f381c6005a0d9c6f3036517d639787f884d717d4135422b873208aa424c607109123f62b288fc84770e6411d447d873e11f24fcc56b0b6927de3c58c8893eb33ac5ad4223925a088a4f9c3a30d261d724aec5670aca31ea241c78b179111ae05082a923090e062b387b70f7220dc43684830a7a16d2111ca6f098229c20e9c46b0445012668b82b5168d01160e98049008a)) (q (ReplayFast.packedGroup 6 0xef42884103819e040c92b819683b32dc40c3410d91ba238c5e540cb8d121c9c145873a803f007c36e8a830d1204340658a9b104a2cca086cb77104a2aa2065c6dd0d0615a42c780cb15be1b94067883d15a616d4434882d20be25ac19681968197163c4128c91099209b200fcb81167a2bbc64d856b06b613243e5801f20be32ac0828a831841007e2c7801e818b1e8453f408f811e16c44fd8311018a141c50e86f30ad628641ad87bb10d60bb450d40c5818a163c2d889fb011e0c4450e83950a0e02fc34183cd249e16b43a682d11436032c44a83a7043227dc19180c10581032e2838a1b0992163c2d889fb011e0c4450e856b017e1a0c92786df1432043462782b510de07240608c1b141503162c785b113f6023c1888a1d0ad6141c062889513ee133499081b8818b16c44fd808f0622287405f86830a0e0a9450c835b0f961fcc0658bc9189e031410b83b11416467413b40cb8b1e16c44fd808f0622043450e408f8b6227ec86c8cf92546180406583cb011e003c00b408f811e28342838c4f14360ecc72b905f102223ca047c0cb079616c44fd90d919f24a8c3008a0d05a21e2c1ef8bfd011e086433586e7110d023e28389d10b6227ec951865d141a165404789f70ace177c513408f943216c44fd80450a0e283450d80cf079633e49518601075205dc2708a990db24c5417482bf1f5e023c14682b313d1032e86c817f141a141c0ec80170de643ec0658c4f1792123c1c5880e81970a9415d8a0d0a0e1e2c0658b9f019a17aa0ecca0d0a0e16c44fd81d9112a27dc266856704e614c45e442738f1614c45cf41d983b20a942d889fb21b205fc5068507189e00741698a0a83b316c44fd90d925462834283878b07be28644e98b9f17fa0b7c3ee80cd077a27dc3fb8a990d221a0c86d41bf8ad6141c6278a1b1432132406789ac821b141c3c589d104da2862065ca0d02e6141c3c58bfd1432274c5038b9e818b0edc161839502e20d6c04e821705521f2c3e88e710fe61fc42a087470e921a4413982350182031406581b103b212640df813d02190b4e64c8b7f17922bb410b82df055233e49518c8907c6180433482d28b0b2a242c28a6a85bb43e454241bb872a0b440dd8bc126660b72359c73f0e82182435942238a2a088c3f6486d97322ab45a087a1172d1fb64d7892b0b6a21ac43687bb0f721fb44fa8aa108d62afa4d6c2b510dd203e19b84a0839307245be880e918b163c1c583b1055e231426480d1101e26b429a821714ba2ada4d6cb5305822a7a407c337101e1d72462c58f118a2d546038ab9099a09b2462c2af066e1d740e48813027a1eec24c80c1118a2da41b38aa491e70e2c1a188f292ff1bdc39f475d871649f21b0c29f06e6285c1b486f70c2a04d44be86bf0eb90ac6158897f037a0d8452a42dd85ba48e223fcc5318862ff41e0847e931730ec3d08c3092e72bc43c18ac890e72f643c58bf083170f2c1378c1903162a8c3058a7090b7262c5ec47a18ad61e8242ccbfd0f123082429cc430f1232aa412c6b1101113062478a9b13062aca241c483164a130499089d49047208c64d84131795208e3c48b9f082630ea400cb630f122e023d1c5b1138a1d7c610453795921e2457743138e864ada133c105028205cc1c5801d066e0b0c13342698b6a0ec44348873104a20043d18973062609a41e942cd859a493a259c1491de50f5661d83d51636163c4d684b30ad2309441185b5081a0ee443488530ebd12ce2c78515184e103453785390a6e147442c885b0f3e1f842598a03189129be2c788230b6a0ee44348c0110a7209442986dd0a3a1a0c29f84b2873711943a186b114de2d8c452839a9427060c5ec4a07877a284a4d6c9ad187513161a18bf4844b047425f84c5044a32ac0928bf2898b326c2628c6c935b131461249a1873e17922c0c78117b1003e88d8689001d05561dc83b317fd052e37b89a10c2904de3a685a909ca26b40a581550b0204da4ecc34d13b1060e0c18a068b2316445034815872a2052546c3b312fd29561cc8a54910f0e9444348a98af222a251eca0723a515361d98a3c86df0dbc2a6497982f225e250bc6f1142d05460558150838f000c0e34267876e099a1afc38f06bd221e0bb88869517033c39c4a639fc207ec81649eb80de27aa17ec1bd05660bf2521c20304023b42520c369192d28f61e083bd174504b60a4812c94270b0c95f4107898a041a2c0c17d0b0112be1a184ae8fdb1fb45ae811916951fb667587ed185604945e94505827605ec28247a595ba1e924fac9f51851282639380be93f332bc85245818b021584234813693e302fc6ce865117f524ae2c7892a8d431a6435048d593fa06b244bc131074205dc16283c3112e23520d0d285034102b637f80ac93d74634863862308bd27661629169070a04aa322d2450c890e160be83848f831ae44ec426b84d61f0409347a9a31a1ea24f3c5cb0b9a2a324edd0570d1909b613689f893b31b1c3c780be92eb10dc81c48af8a8e4a4a44bd1130f31210614d82970c3a0e0a40ecf910a3240da3f6c3990ad606123e9c9db0a551dfe0a091968d230aa489d467996361e2459e464f8ad2159465540d781ae2a122f5c0e51a75120e2b5856515c504460888b8888ff1ba42f543c587720504411411182221e245cf4111803216c40d6811113fa) (ReplayFast.packedGroup 6 0x44200dc0a901b2064c00f885b01c604c4559801b037504c600f80df01c62f7c1d980a9071e34fc5f140e3803e216c05480d90326029c00d930e8153037c06c810f008a27f436185c906a62264054801681bf036407183e9021e037c3c483b3261e0e848588589026220040c882b5012a24cc64d40df81c6064c06c83e9021e007c0bb83a12162162409888010322025406f811125a2062c44b8017188a04ba0bbc0e301b20fa40878595003e14dc4d8817710021bcc29885b5022221a482f810510b206841a7417781c603641f4810f003e027406f811125a2023c00b40e381b2064c00f885b01a601140dd80a681b3141c06c84c91435036607189f70ace16c44fd801f10e6141c0c9930f02ee33e495181310d9a22240df8a1904a6091c298811107960b9c06c41bf8b6227ec00f887319f21af4951817713ee0e8c283822705be27cc59b82110222088488d870f2629038e283801f10e616c44fd889501c61e2c1d98a19056a06fc50e8131111202544998a1a81c716c44fd801f10e622542d585070b2a310c2b28a1904da28740988889012a037c08885c304ae005c2da886910d6417c3dd8105091e0d6c5ab404594c2007e00f8045142a038c48d858f025222542d88a3d0fde2fbc0e4895d03b2137c10b8783191a13340f485b512e621a4435858b19f24a8c82f884d11061a9433584f507ce0694637847d0c760414024848e842f007c0948045142a038c48d858f039216c451e87ef03b2225449681e912e633e4352858b21aa4a8c629895d17de125c2da811d10d20694444905f08fa274c129824711f611fc1e180c10d4d07a65008118808b007c022847d03d206944b941e98392007c1c985b1147a04a404e835b0fa21f3c3dd87f10ffe204c0f487830b2606f41598239046a19741b28bfb03b2049417186a50eb2161c4c541e98726314c15a81bd15d623ca0eec623065d011600f8129261e0b44113804505fa07220ecc01f18861e0c65641c9803e28820cbca3316b1061e2b38d110bb20bb2083c0cf11b2486a065c3370eb9023e2c7826c80930d4434a873e803f007c04785b100924b444a7801b01a6005c05d893f09b202a486c924f017e3034377878f007a1afc0658f11030e2f142e08efd03ee3be2065d0bd15b602745b740c58182061a054c58f150a28fc0628a248093023c0ec816b002e02fc341924f0dbe303400f8311079a16b40bc819701961d341688d9d0152196449f81070092085c46281c9176907660cb80cb003e06ee2d880e5103206ec44a893f09b20af415b8f3a8377206407282bb00923cf20cbc0cb0716007c0478197181a29ac161833702d6005c2c78c0d14d60c4498b80bf0d06493c36f8a4f01522a1453f893f04d1065e51785950196293c00f808f150a43e482f8869032e1fbc44a895d127e16d20cbca4f21f2417c40883b107160a9451f83d308260cdc34186dd14d5032e00f808f05a2032c5394187893204360b187408197029c0b58017181a0c441e680bf249e16b40bc874d1b3a27c432c80a90196041e1d38055046e0c8a065c58f044621b2054c0bf1b3a195c92786f522b227c40b585ad02f21d342c381e90eb2224c58040a793a6417c4348c3b21b24b5c621856505d9007e053924f011e02fc37780a90f1e00f400f80e3059a30340d285370ad61bd437985b110b20b0c0868789104a30ec6218a0901960cd40b681bb030e041c22f8c24830f136426d89771ab1043604780a7181a216492780bf0d061b7c0878c511936132415b81c88153029c0d2801f0de6043c29b853301521e244128c4313a2023c5cf856b014e02fc341924f0dea007c379858f021e16c46ce91591876195c06882c1131a44cc04a82ad03b102a629b856b0a66023c0538c0d10b202fc341924f0dbe043c1688c5117960abc1d7833707a6204c3dd8187247206e404a898d044a072464d40a7815219e400f86f30b1e043c047810d0f120ecc64d8da30992033c3ee879f21b2029c3d189830dbe4c5434184b90a7209da086c0a90cf2007c379810f011e31444e88569021a14dc053812f878a1e8a053c3a502ee08641e586dd23e21be41a885af05d207742a285510f1e029c09786050512024a086cc51072e15a40548c3b011e243c33c801f0de6163c087882518862a0c3d183b9020a050469f87d907aa4c744c687bb07e604740c38d5524e2025435b8672815302a42b48789021e274c82f886905da30ea054c679021e31445e5838b0686128200fc01f017e1a0c047924f0dbe3034400810f10b202a43c481a5021e27442d88a1f002e163c400826d0a6d02a66288c9b056a13240e4401f8cf21654400810f011e007c3d180a925a2005c082905f10d224bc62889d10ad216d2054c801021e023c15280a9100618543418197021902a61dc82c302e6041400e87d918a20c4c5cf401f803e19e40b9810f011e43ec36e91f10df20d442d780170d0615142a886d504e62a0c0ee88530c9e137c13b87890d6230ec176839b10d6263442680a909ea0f9425342779936314417687d71cad09ce33c8801054a208a00fc6791002043c047853706b61f2c82f88ed003e1e8c082880325a2043652f8b9e803f19e408788010a6e0d6c3e5905f11da027404783c721f60d4400b801f054a28dc221810c842f2d5c2478b930a6a303a0cbc8ed019a))) (q (q (ReplayFast.packedGroup 6 0x641088be902062fc409b8bf301522f9c10b878117e9085e272857d0e96168c41f83d70b06158432983db0fea1ecc258862723a902a600c813717e615f40818bf104222fa42d18a61042e2acc5ec838f076615c411c8bf521f62f4419f85bb097e08ec5c482af019a0f4c4378813169e1eec44a80a8847700641088be90b4604dc5f9857d042e2acc5ec810304722fd42dd84bf0ae229841e58be310aa033c4d68b4e847316045f8413782062fc43c38bd8820700641088be914c2085c5598bd9071e0ecc12b87d920be1eec408836717be040c5f9823b17ea4b44523813717121dc415788211131040e00c821117d229845ec82171566095c3ec87bb06ce2f7c5f1859f0b4615ec2dd84bf112a08e45a7813d013a040a11dc77d17b108e600c8057112a2f9c6668b4e842329845ec8211048e2fd45308bd9042e2acc3ec87bb06ce2f7c11d8b4f112a08e211dcbd90766091c5fa878117e2298410b8ab30fb21eec5f180cf0b36027415a8ccd04262f9c25f801914c22f6410b8ab30fb21eec1b38bdf0af6091c2dd8be3019e1f743cf8bf5071e19945ee871f0a724b6411d8b4e848f29845ec8217156600642d282570fb21eec1b38bdf228a085c55987d90f760d9c5ef87db0f3a1f743cf80190b4a13545f18bdd019e091c34184b107e21b7c5e8814106b1095e530821117b1091e3ee879f15162f8a11dc7ef04731df45f9401980322faa11bc01916f508d600c8c84844b006453d4223873223da110c01903522faa10bc01903562faa108ce5717c5075e0eb8fb083c727ec964814c83af407c0f88fda834f01946f340b998da02e4612417795de1e1c576414d8306035e0bb814c81a314ac8e3852c814f40ac91f8f0e81371d3c3a885e8808b06a4022887b0c7618f40e481e30392029c517887b01ca29ac0eb82bd0136035c79640a78392293a04dc2ab14e5011643d863b0c7a07240f18045014e41440f4857d0a960afc0e68455013626ac07282b88137493c05f872f01361d62053c0450c7a072447280a7034e05ac05f88030d062e7c6188c3b01a2165c2ae88430ff60ab413a41a7834e011431e81c9173d069e053804510f618ec31e81c903c62c6c06680e5055a075c15e8f2c814f011443d8bfc808b18f40e488e50c76029c5da81c910f62e4c19e82b7008a41440f48b89039a0bf45a3404590f62e4c1d78bcb07220f4c408881320be1eec72b8045034e2c0a053c63d03920adc15e887b0c76078c47280a703ae3f42053c0a7091e302c3e8809f0f72461460741c9839207620f4c57d110507661e5924c8393251496441c586d2461a0dfc59709be103428e41bb884622cc310873e834b05b43a041a18cce235c25e41318262313a0cbc493247d064e3de8193208210f4816419388824b8207ccebb1ff203e477d419181e63ce20c5c9e101ea03f474b4187946229420c1ccc3189e1df466241778f0e1de4629414d998e1e046284131856a2dfa081c2b50205026600c809882531df459f41118ade1ac43a1811110ba202c42788a509f611dc47541118ade1ac4239847106c623aa087c2af076236ec70940e38356037e06d80238032008a06dc019152103664d58f40818b08ec5cf40a986ce2f7a053c48f14d62ff41b38c0a81270e7c1a6838513b20b1432591690389023e15a8af6808b2abc1b38bae803f2a2415a8b768037262406880cd165d00662d8801f008a04a451e801913fa4cbc5ec4019803e01142d88a3d025200643c18a11265e25cc0c18a3b0ad60e3c646865d10ce027c3e888391afe327200cc01f0036011423e8019079204a43a585b1147a2f642c886c3147615142a48353011e2fbc4bc82191c7a38d4164896701b61a9c0a682530125023e0228ac9003e284c61881290b6228f45ec8a3b0cba28546908c3a808b006c00f8045014e023c18889fd1615023e022801b034a19e2022c0a901b201141f48a3b0d8617241a984e301b202a402286c306a6226400b858f0b9216ac1f4801b0905011606c80a9011e006c00f804515662c2c1c78019249e02fc0b580d30dde1a0c27b8be317be1e3c160803d0d7e031206cc0a90036007c42d86790032493c05f87c106a61bbc4e4878e8153023c00d801f0b62141c4fd8873141a28741d18019017e0df42b5838f14361a2434589f710ce1a4c04f890d0fa1023e047801b034a2c6a053c01b0b6227ec1888a0c811f02a4539808f01be03641f48a3b0cba029c4a78b5b16b2065c0c340a781be29cc054801f0032029a06fc08f0152006c00f885b163620040bc8019249e02fc3e082e706a62722047cac9011e02a406c8a3b0cba29cc071801f09360444968892b04d9036600f8bd8811f29cc00d85b1163614dc50f801713a2023a054c01b003e16c428389fb10e6283450e83a3003202fc62586890d1627dc349809f0eb619740c38c3a8037007c2d88193003604a451e80a911aa4cba054c01f00362f642d88a3d025227f48d8401b81b2006c06f80a901a624fa054c0d9003602a406f80e3032606ea071c01f125a0fa45ec40df803602a42d980df0f1209da06fc01b13a202a606c81930b62043c46a8044803703640c985b10036235407187890152037c4c6856704ed04be69f8c9a81c7006c06c81930b622354054801b01be03640c98c35261e038c9688897025e005a071c01f0a62) (ReplayFast.packedGroup 6 0x417c43d881103ba30120c0c1690a1d02e60c08763017106060c0838d044a0c545b3889505e10606112832d06460cdc1a78ad3044a15f41da889516ce29f483c8b23013a168462e8e57019e1f6410987bb097e06046668313023a2304631434f8356089219bc1a904490cb617883238f0231aa18acc6b0f023092178c1a916460bc401443138a8e1db2188c5a311090bf651190bd1561053e0a7896885e3036c071905100320e2c1d982ed95a634fc62e42e983562b4a066cd3f0051007600e8ad510f630140d48c5d00522c8c87c905f1022077200ecad320a2152c43d8c05035203341748b8515fa1ec45ca80cb003a204c00b87bb042e04645d34195855e28e2066c26520a2006461287b1035221ec60283370eba204c3dd8119019a28ac53c801d00ae005a066c87b180a0cdc3ae88130f760464408905f076e06a40e082ed003a03340ca801685db2c8494c8af4832b06541b042e981a6135a173cc6b0f0e31b2112c02304490b8e3f3860710be140c233840484230d4c10841c182e20e2c04e81c084ef11942618480835b038c0d6426d9fa609b413b8ecc85bf233c44681f51195099e3a5826685bb2334169c90b00964c7a164c66f1385093e020824e85871e4c201804102dd0b0615e90088557190452486468553326c153c77d19390a362a885ba85170a2c74e8f3503de3ca2145c28b1d2607c4748428b841221fa144c895029909de21a8ed284eb3f0432d85991d6909b6220897480f301e44a942678e9a0532130d2eb07b103160628c5284af3f947fb85191f0508d61b48ae084570b6c00c412982522cf20dfcb3b03331e1c59e414b869a4c1a06dc0db003230c40a58c83033206fc1338c0a837f30c419e822a833308d406d8019186232243c08c8d0332302c0df8c7b0f0e24046458b25079a228a0ccc23501b600641e388a30331052e0148c310296322412b87811919095e644823501b600640d58adb18620e3c1ae8c0b075e0cfc3c38c8b074606a43858b25175e0abc13a414b846a168c06d801906a6095c646897f008a135c0a5854723d1095e11a80db04c2006206dc2d11862006411a80db04da095c644834500520e2c1d9827587a6204482f8da318e909b612b8c89046a00a415a82af16de2ebc1368c8d079621540cc426d8f02322212bc22b066e095c6054267846a21ec6468261a0a21df46454257846a21ec646825700324144645877d1861095e1a18c30845708d40d58adb186208d41c781a9164a0ecc10e83d31022417c11a81a9164a00a472b8c74843b0adc01441dd875e1a1a02bc05702be24420dfcc31181632240df80190f0e322c11a81a9164a1e041ef8c8d042e320a0dfcc31191216ac0ccc7871915036e0d48b24814716941ba8219043a09849264029805228bc0d480da805329cc0148a9701461e0454940a381462a540718a2500522a5c3a28a73076606fc06d81dd14d60cdc18a8a8f0332015c54484150d4a08a49488a3e84530cdc16188150ae208a411580ca8333028c54a81bf00522a5c0ee8a6b14e60cdc18a8a8f01c628942d083b3027a057c0cc89110fb2359c54441dd81462a540718a2514e606fc0ee8a890fde14ec51f8a8d14fd077606d80a3152a15f40718a2500522a5c0df81190f96417c950813d03ba038c5128a73037e466446341dd86a2220c2a185d50dfa077402440a380522a5c3be8a72805329cc0df80db0b4a028c5478267152621ec9688a470dee06ac14f8a6b144a0ddc19b826d04ea2a5412b8a890af213948ea92eb005109d606d829f06d24b4452785a50afa147c8498543097e0a22133c0a3151e29cc0df80db01c628943c38a9521f6085c2c240a381b6169453981bf01c628941338a930f0e0d141ef84ad152a29ac544867f19a60fc43848703147e09b427086890f1e29fc05d82f10c6a180c051850f02d23c12136ca3f14e60a2c527426781c6289406d85a5037e21ec5358983194e1b7c544877303b20da4527893904ce1d0c54a41bf94e606fc54b826d003106fe0df8a9314e609dc06d801914e609d42d281bf152615f41d1870b21261b3c36689dd149e2a245358901067e2a3c2dd84bf051228fc145c2a715090a2606d85a5112a19ac53f87f508c62a1213bc787152909d653980db003209a454a81bf0f0e2a4a134c57d116906fe00c817301b6414454a8a73072206ac1a98a250aee1df454b887b14d609a43ec87db0f761e7446d8275151e47d42cd81bf0e761d0437a804508f106fe45380db20a22a5435286c90eae2a2426f889b08ea29fc4728a85037e29f213ac0db20a22a5453983530efa2a5c523889912fe1b1c139c045234509b606d877d0f022a548288a9284d329cc0828a8f0f0e2a4c96882dd149d095e45e87870efa308c60f816b0ebd091e9008e56846f08dc12381a915ed091e5b180e315522de451f824704ae2d5a123c38f0b3608dc08281410fb21f743ed87bb0f3e1e744338b6f0af6091c5c191e911ca12fc5b38b75081a033c25d890706b1091e11b8a590efa091c00c4257947e2d8c1d9823710f62e0c12b8b81046e414400c82b711e61f344098b770f7614ec0dc8b6e84af1df45b14247a0a22e0211dc9d90c9508e685989da84430dfc00182fa84231b1c4e4873a826f0b241a98e5e8207114c0208406815318bc8e6401980320884585401997b2)) (q (ReplayFast.packedGroup 6 0x71412c828d032627bc17f867502990a3615682b304320a8c21c802b005e259407b829906d2096430281c50352191c8d7828d124e09846d3428d855a0a8c1598219087200ac017896501ee0a641b9836904b2191c17f80230af60a3484b42ff978248dc4d4813906a60bfa07bd24b048e205c8d1402f855a0acc10c802b087206a4151802f01ee0de41b48295038a096443c8fbf087a110a1bcc2a305660ab410c90731c4900be10c925100d2393412c808506d2002c4a0402b805e00aa07bc21905360a647ce8994805710e4015837900460a8c15988170c8618848d182ad0c8e072488b847501ee3c2c1be8f0c88eb3b5c76d876508e70adc629437980560de42398ecb06ea3b348c6921888e703dc230c01d1e150de678980f71da500be0d48023087200ac23082a3005e05b483982b3055a135c10c857b1c4a0dcc1b48379079607142db816704b2181433a866d090e2e74928856105fe0a6c34d86d324c60fa439f402b80560a8c15984d709220972015c2a319fa2f04015920d055911c6159825d08f60ab2230c4d7004610e40d581a90566225415b8c3b16362b245fe8c51243615dc1ce87d90f76229c0c2811d13f235c42874439804606ac0d4843910ae10e40d48d4f012a06a423084bf056e01f461d8b1b020e2ff2230c439004606ac89b81a908c2447c00a807101ca086403782a3048e11c452086d706e611cc116916288e7191c8888b8b0bca482a238c023087206a488f807108c2091c2bd85bb0b4a498a230c03b05d510e60d4843902da00ec042843d00d23ccc0f98f4688873d447a6837f1ea911067a58f4d06ea3d5221cc439087f06a421ec2b7087730ec0678b1a8873008c0d58e9b01fa0a8c15982ad1ea210e47a5801d06fa3d547a6918d222e0a6c0ec92628873086424989ef12a20da486144379e263c2c1ba8f0c886b4c7c977850c88270234209443381fa2792023c04709264492218c2b7082a313c3578018885f076435092c8885b0bdc09d4419931e313a0d4c1a901bd0ace15b82b316c5105615b8c4288271224236441189a2037a207c5a315b10c4e06f831309e11036261802887df0e840144333866640f21f6ccfd116208b484b411f8786047a1f4c6990ea50f9e33786090eb10cce199905287cb0a6c712876b1f7905ee0be817b0ced0f8e38e90b487bf2bc43be8aee87b7151c4be91c509e1040604f80cf098604043da87b720be1eec1ebca0f1b4505d62bc817487ab0e7c12f43cd9aa63bcc1aa42ad855a00a21e2c42d0c710ef621683ee876f10b41f643b1885a106200ec43f003901f603e801c874b132c00e43a1898e00721cdc43d00390e5e21d801c872710e400e4385886e00721bfc43500390df6219801c86eb10c400e436f885e00721b2c41100390d8e207801c86c3110400e435f8c6e007219bc337207108ee1a6823a84430dc411041038bfa040a134c26901310ba61bb836e853f228c04c427385d24bea130d0510131071e12481c6835b0ad41af416b82d64b4452381ad008a12548d141ad82d61bdc39b873f035a4b4452382730ee2058c1b041ad82d60a7c1bb92d1148e16a437b85791052139424a826082d705ac0d642f5897614f425b427384e60262179d14b09ca252a139c6f704e60bd40228a470c3a4b448d04273853e0da41b98991053e0da41b98a470dee0bcc8f582730e7d0bce1798737008a49221add093130a1d621acc0f500510d3e02280de868b1bc44af43379f2a1464826432d82f615ec2b085a721a50c8e4dd8ac885fb1ce400e415b836e1c14880823d08d2056a0c8c19101bd0bc62bc80de84db0c4c06f41918c5e01dc4c3418b831627840c88eba81f303e41368e86829f053c17e42ed9d3e3a8407a8e8e855b0adc1568b9e85570aac0c9c19308c20072174c57d01310b9e00190c1246e121456c40ad815a206a170c40d003909b607e80f71e05091e22f826d0039089603a8d9e83834ad400e4099813200a20cac3e70039047e71e809281a7168c27284d114ca0b8200ec01d184902e604f811e803b08940d580b9003a0b9a05ccad3064602e400e8c6b01a6089444a8195002e0bc41d887b114fa2d9c0e087d91026384c6678b23068a0f344518018832b034c5d480b9112a065400e8c6b064643ec602833f01a621d4569838f07a6204c53e81c1817222545b387bb0382333400c85ab18c502e611282e900520cb4602801d18d6034c06d80b9048e00741b387d10f72027c63582af230a1e1c62f40b981720894176867f18dd0bb61b387d10f72027c06980b9066e2eb45a482ec866f007463580d3044a0f1c45180190f622ea45b3834511fd0cb61c783af003a31ac19f82f1055e0f4c40987bb062b0d9c06d42f181a62ea200ec34f044a0c8c069801d17510bb68c28c60848f1e1c5d540d3844a06ac56982ed18da089419183cb11462f74191824701a631ac1788029062a0ecc1a28ccf065a2042176c02905da12fc18a82f1056a027447180cf18b90bb618a82f105da00a41a78ad31ab61f2c196d05f1cae3172176c2250646152c636424786460f2c112831507660bc41c682470052036c63688ef05d9091e123857301b5091e18a82f10052036c050865f048e3172191c0b918dd0c5611281a916450bc619b8b23017231bc5b38029044a0f2c42a8c6d18ba0e443c38e5718d6) (q (ReplayFast.packedGroup 6 0x9662d1815702de096413484f10382155c2ac841484d342a44ef90ae84b3245432341aba1f6026448a8269029905d687d80d3013206dc48a864702ea0704210818d89ae06340a64175937a3df40a640d381be168c12c85ba814b10c4356409981be24540ab85a3013202942bc84d1229649ec382870d215242bc00480af02de04e416580d30d3a485c75140d3a1260b2426b40af89ca168c0ab914b0af20d342f0816901a605d2052c099122a055c0d5834d24764b7444780a50a5e217c0e040a58d0215f496e888f2476168c85490af00124854052852d06d613ac0579092814b42bc18190a90afa43ec18c8619014a0db41d382bf21020a7417cc2a51d4d06ae04c891502ae05bc0d591e706ba0704854832f0e1a42bc64a82f91d450d761ae838113fe14ba1c0c5fb0c4218fa1aec5a306ba42a413f832f192a42542fa435d8bf614bc29587050bea151c1ad40998132055c2d1816d12aa14ac2ab852f0e1a1c1499881ab07b624541ae82c9112a0d6c3039141211d0d760ab85a307b6135c2dd409982ae05b44aa9331122a1a040ab834d12aa14bc38280990702168c2dd891509ae0d74164909486bb0d740a64419a17a2da404e8ad68037006c2e941e58432079414b4415849e14121f3c6812079044e280811287cb15ec8dd43e38c3a191c3219263007a0c7a1d2c3a501b5006e00d878713550ee68158ecf06fa40da09dc13b200d0e3629288b2865b1064014431f8962076424a42ff82ee2b22179cc990f0e30ea16fd11705e50b0e1708c3a852319bc1fe83e70d96250c306428d855230ea13cd1df11661dda138c3e30ee5096e1c7838d1551096687d822f01be15f40a6422f8dfe055c4be4099813215e42a381570a8a14b42dc857b069a0b0c11781930a560964854831e84b30d3437f8381058a0da4322422f8132055c1ed41f582d60d520f5c2df03d6145a0f9c699243d06361648f7c82773afc1be900481f3403c8028375200d03de1b4889c81bb05b40c9406f8c9a21da036d25d0171019601580f5008b2074823402b9eb63c7c28c8f4c8047011422f401181ba008c0d581a90056004412c88e510ad004607b80dd01f206a401582a300ca0964869806d011619dc037807108be1ccc008878c80cb03dc06e80f9004600ac38985a300ca01b2083c2d51ee101b60d4818c80cb1c4c032806d00e2271c3e940f781ba008c0d581a90056135442b80f681bb03e401181ab035200ac1518259012a037426a82ad05fe10f415b827118762b245fe80db0796167c90d857502761f748ab890881bb00ac13c8083010205b407c81a905460acc156843d020e086414d90c307ca18941b483cb2166096c84081d1225e254c06e829103e63cc207cc1f5055a03e401181a902c2058c13c843d03b20adc09d8bfd18a60a341dc86e283eb03e40d4806d031b447c12c40f981f2008c0d581a905660ab417f843d03b211cc15b88fb159230ec3ec8837029a15f444a83a7212600bc06d40f981f204ee0d482ff055a096401181ab00560a8c26a885704e20adc1d68ac91876036c4238d3f00320e741308c5081f3008c15681d9035210f4159802b01f20c4413c801702da04ec39f863b03d103e601580f9002e030401181ab0352096442b8d4f0116239405a8895027503e60d480f90116096209dc1a905fe008c0d582b717fa314c6288ac9028231e437487d912263e4a07ccdf901c1004601184bf04f200ac07c857904b2022c15182b302760fcc05884591492064c038822f004a06342748011265a0cb496d91f9047904ee25f827904b206a40d5885681f3096401180fd1d8e12fc13c81a901ca06a425f82790116038415180dd005612fc1598219112a02c413c89eb035603f400a8071197a116409d8db7056e07cc76a905d1876314466b8eb305ee49042558755052a3b7206ec0f5097e008c0d581f501f2096406e8f4681f3008c0d581a9054609e442b80f883eb008c0d581a9097e07d413c885704b10ee614682b706f30d045fe41f58056008c0d581a903ea008c0d580dd097e041c07a81f31e650bfe15b8b1a852310f47a2428d856e313a13cc2a312ca0ab4083829b087e09e40c586ed057218742ff8449170d09e6083828d03e63a4c07a8eb4820f463415181a9004600ac0d582b3055a0adc10c8ac916360bfc08382910c5238940f48965048e314404a804511b610f413c8c52820f2ff40d48b1b004606ac56482ad05660a341518dd904b210f461d8c53012a23ec08384c30fb2036c3dd889511b6314217fcbfd03522c6c15682b30056463414682a305fe313c6298259187602543bc81070986314444a80da85ff08641e58dd91c4a278a146c07b148909c605d821912b5096612c81a9004606ac01580f705460adc15982ad18762c6c5fe921b0fb20a34564827118a10a3610c8e0f0cea4832138c8a70f760ab41598023054615dc1ce88db227e03ec08e8929082a046400c920d0cba1d5c35284f30d56266c8158c4f02da114c3a042598352008c0d5802b03eb03dc21e82b718762c6c56480db0202130c04f807b03ea3b8c4f58ef881ef0a8c26a82b3055a0adc61d8b1b15922ff406d83b9243634fc3ec8389106e41ec017c65d017100ae0158439054600bc4b280f7231a09c412340f7854610e401582b3005e259407b82ad04320a641b983690796) (ReplayFast.packedGroup 6 0x183202ac1610f520c8400085230132112c036816702b219dc44583c302f61124097800500aa022e2a48432800b022c20b80da800305843d4866702ce056404c867702f6020c1828069015207c40b680e30a2a14bc275918b0dbe399c316832506421c1426e85470aae156402a80050002405c7b580610c2e0296084806fa28e0ec202ac21f1346460414e4005843e0a047c380af2486015405286811f31000610f8387010e01a4000805900c23d341409007015e490c02a80a507cd000618280ed1ede185c1d8882b105e42443f287c7028a0014000810b02023d842fb8d09077a11bc2b681271ef213e48d5884b0c021a5c0378f74824f3d8435282d70602070c11380bb029e3ba2080c49f0a1209547b98f790e561d640c140ed806e04240a287c50f8e1efc3c8882f024e17140d783b11f72142481e40a982c205b40b38515202a3e347b68109036e0dec3d48099015240a407680612062051430b87c7105e0ec2076c37b09fa03b2054c16106f61ea404c81a90202113422581a7015240ac7859005097b03ec014437b82c205b480a81b702ce3db47c681090a2a3f8402f81450f8e20bc53184271f1a017c28a852f2052186c1d8896e836f3e3418283090f523f82080c16d202a040422580991f7e46347db81ed1fc1040607681611f1a3d2c02c816d202a059c071806d205604042948f0a820340c4817806b1c3a3db47c68e190a2a00ec05a85c7010a40b42f68611020240d4291837b0a5a222c8c683250642056412086d682031c94298893a81db3d2c0b6901501c606a4076803b036e12f42e3902d02020632298c7c9045f22041e2410180f60e8439681fb1fc246347dd9005045e040225ec161062506de0b0816d202a1eb4297853102c214bc31284310f523eec25e918b036e4012076c1611e1614a481588d70a5e3c2c294902b02da405401480ed200a3eec298c3eb14c514b60fd8fe08a57098400c452981de00a205ac0b50176023427041b7836e02ba28fc3b3019e167c2f1400b8016004c042451d9ede3db41ba8f72831b1124219418786ea405c0fd8fe482af06340c3815689ef2ef415784f682030f440808b1c81d3155c07445199e261cb4782451785461a8c05745118a22145c93a81630625145e413844904da14a2288c15f062505f622481f10932057c09c8905229504be1d0817d20ed01b6224850701b600a40978c3b025e01b432e80e315920f5e05c88351076417c3ea83d68723036c01484c3187504066198a751596040461e412f80da04bc071802909a6036c0bb83b3071e34fc64c8787193501b6014850f072206a432e80e30a222c7c54e8b27166201b41b34511825e06a424b81bf837e2c6a287c4490a0d03a622491c501d10e460d4844909aa1d8c094412f8352112426a816b02520e44014816b08921354071812f15e6315c1d9838f193e34fc2838c8e825f0e4422484d518a2112426a80290722143c21983a107820e3c09780da8a1f0e4422484d501c62bba1c8c02901c6143c1c8877d15920f04224839d086630ec1d08d3f01b50e46287802902d611240718433074214441c883b301b62bc469f8c9c8a2305ac629450f82d6112426a850d835204a2274c427062507c627284e881e709d414580ef01e63a3474081f11d05141e1d084328a030d7c81c44fb8bf600f439d44f79886065406d44f5a00e40241b7900489e7037c815902906fe40b206fc0df206e0dd482040df86de0e5c81c40918122037a12cc25901bd0f961f280de87c70f8c06f431f863e037a278d09501bd10be21780de89db4cc406f43ed87da037a011c02301bd13ae27880de89d3296c06f440f881e037a21ac43501bd138e84b80de89c322c406f44db8a1a037a194c32901bd0c4618880de89b31d9c06f405780ae037a269c4d301bd085e10b80de8147028c06f44d58a3e037a0e4c1c901bd07a60f480de83b3076406f44d190aa037a266c8e501bd12c625880de8997277406f44c98e16037a263c71701bd12ee8f480de89733df406f44b79152037a256d24d01bd12ae96480de894321ec06f449b9122037a24cc90b01bd125e2a580de89074c7c06f4481a222037a23fd2cb01bd11f666980de88f344a406f4475a27a037a22fc77501bd117684d80de8893168c06f443f8b4a037a21ec5a701bd10e626a80de886716ec06f44318b72037a20ac5b701bd0f6e2bf80de874b15f406f43a18af6037a1c0d005003a3afa1b6d1a9234e0a6a11cc0df0af6187411c435d890a140a139c39f138209ca0dbc0df0b4606dc0a64323801e05320d3c1a7223d0c760358d9e825304a458d41c188ba070218cc93501bd003e1e5800e83c3498484e81e1048d0b7636883e885a710cc7a180f320190b2e03890ba81e30b2c07880f31ec90b2e78e80fd1e310246048808b213509a61d0880c84b313b427841b7874e4a3c84989310d32257a0c6c8ad02e9061e0c382af179505d6191802882af2b244568c5081a70e9401440af856600a204cc17501a6136c0698099122a055c47a933105a6242c85491c5015e3f140c6848504ce103a0c6d0a912161da416e417582ae245404c80d309b605d40b68955031906ae819903d06ea412a0bac17501a616e40718099122a055c0d5825904d243ec0c690af0e1a0dac947814c831b43ec0db852f0e1a0632134c31d1c11))))) (q (q (q (ReplayFast.packedGroup 6 0xf4c3c0800704c20d0c00c41a581b610341c88c9b034a303c12a84a1054d0956206822b85e6326a0d2c02901c6103456f83670f96417c64d8787000e06a459581050efa200c0b58c9c800b00140358001084900160d283a10976010400283ef02ce327461d877d04da326c6088407025b1b0426d400582c20c4c00b8041008a00142e5861f0c4a18b420381a902da0bac7a880310536264c4bd82bf13422f02002c017008a059c0b68005045604b2002c041246e1f9c1808004825b06941d084bb02ce04b40d483ff245a3d445fd822f805204a4113c0cf051904b60d283a1002e011425d8041252a127430190b3044e08ac38c85e9018604b432a91e3004a01a48ae8643057e1e5a115c4e70d32136a113c3a111f225dc3d78d8e834b010430784cf080a1b140d240059f82001400c422194863af4104900a800b00142df421f85760a9408341f9815e041a00ecced1ca6007470c41f788ce11a42f48421004907c622482de83df25dc24041e5857e265c15e41db997a10d20eac07d0051070e32384d70386129a0e9c02900fa3b520e1c449068a119c11e803d0bd106de1d084850719069e30e86510bd204bc34640e981d23c3a0d0cd330865060e80783972009056685481e482af1d2c2818758828b167c17090b918f102a681d80a9206104be25881d9231d049e1d290928243403c75f8393200d042e15282bb01f1017e02f9016820f0e0480741019f1e3e341ba8f9481db3c2c1cb8f1281d33c341bf8f1281ab031c20888e0818f438c200860f0806172c09082468187002c0d4906280cb018c0b083a10866120421f823900ca187c8d74065874210cc21e922d0cba00ec8f9809501c605b48d6832f074210cc2248017087a0a6c1188065054a225439d86a502ad0196022823107de01941968a2d0efe29a2031c3b900c63b2c1b78ecc81530df476b40a5912a0afa045c0670ffa0212037c6230c3e3fdc81f806f1db60df481a81ef03f2191c7e59027010f0d4c5e0406f8c3e01bc0b0852f002d01be0b0816d0c3e188c7fb808b065e40fc1708c0e80c70ee41c2839b205101860e4864680bf407c1ba90148063206401440078052036c2618c98800b149c083400182c2000402c84ed04b200c4003800508a219dc03680351f72081c48c403599fa48f405583e4800b001c01880050002058402c84ed0206026491b87a91f46081c7f3400780620014000816100b213b4081800700be48dc4df8ff0800f00c40b0800100b213ac2ad852f09da040c12c804102ce14543d380690f5202140128305010e018c7ca8f731f86018408481af006a001a031c063040e3d82031c61300c6081c7bd406380c20292018c16100020164018800502c205b404c87a91fb5017e0b0800100b200c62288312800b000402c816d000a00c480b4059808201ac2238084806301042248031010a275c035810303f640e2018c1fb12310016000816102da102c2768103000a03b47c540058002058420584ed0206186c03181670a2a001401883b1246e07ec0f68fc280630c240ea882f0f8e0514084823e800b00040b0840b09da040c12c861b00c606c40b681670a2a3dac80f8109000a0ec433b8833010e1e6c018803503ee3c147d88f5d1ff500167b58041246e1f9c7d89025060208aa000c16102da02a4002806f018600041ba8059061204bc80f4059825e3e52000c0c302da0584000800500de022c02c80c70612361c6c2805f1f1d031e061816d02c20004002806f011601647008dff00be405a061c06f000a0164054816102da059c28a844b08aa096433b808701863e3c1849016818706c4031861b076220ac061830901d9030e7b58f8b006e04243c8406f80b20004054816102da14547c18fdb00de112c22a8fe51fe2184c03085f10e5a0ec4418822e80df0004002816d1fb605847c1830d1fee37046df80590152017c7f28375025e3fc202fc43100bd001602c8001015205840b681670a2a00147b18f831fb60424037812f1fe20dd47f28fbf137d01be22584551fca3fc4309806100dd001602c816102da00147c580c308aa03b2061c161000a05b47c5812f01d9017e0748524800b06c4054816702c205b40d4851500be049c04c810b020204bc0638a6920e62c340618004818f41cc00280c701aa28a20a7c59f04d1042e7b5810b025f191c4b784fb1241049e02f81b100b202a40b0816d02ce1454225845504b219dc04381011ed6042e0fd8f72820300dc39040ed83f63e52056c7910fd2076a045d1b506120c2c7cd405982c213a4287806d000202a40b68059011611dc06d408b9fe640840fd904880b33fac80c81fb20810156224808a800b3d1c0fd8f548003059c0b0816d00d21ea404c8001000a0c4c22681f1089201540b583450dfe02b426a873d21021b6a02ac89f089210cc87d83a521020c8a002c0690002227c314816702c21ea404c81f102da10c422a81a11a1a420c859908106b60c8a000c16702c21ea40ac80990cee021c0bd8305015205b428a80011eee408c7cb803702120014225852f207618b403080ec800b14540369045209e17cc23b83b7103e1bac0a280591eae0244002400182c21ea404c8001089a176c0b087a901320004225831102ce05843d48159013219dc000844b00da074c317844d03e205b438285e900aa1d2c00182210d02) (ReplayFast.packedGroup 6 0x240a3807501fe41d44a68bc107ee10e4850891f06a6058c0ac8245032e05440cf814c832f00941368d5282b30e8445791bb079a009206ec0090872051c06e8074826b0e8409a414788720e8431084450bfe17a409ac46720ae08b427141078aa20ca203ac009087201d40358447007e00040d491a7063a42842e581cf012a0e34156829b0122038203ac07500110256126824b08e901d621c819300660fd41fb8dd500ab29dc51a8d33065100762f488f9039d002602a8075032e0074004809521523efc6ea8ad103460afc44a814d0646078c18f83cb21f6071c00a91c0801302548548fbf1baa109445991df084600242e581a3146a074498a820e812b42a47df8dd507420afc126824b094e119c3bd88b30e7d00760cb8fbf00ea01541d0801d032604d41a98147020e093412580e3094e058c11e8731012a0062083c1a3020e05641e180b2828f073445f81ca826b109421180090b960d4c0e8401d832e3efc03a8055003a109445991df084600242e581a303a2073c5299315049a092c139814c803b065c7df800300ea015404c801d03460d5417282ef02c604d43158711079600848df81f8826b11248a583a103b20534014889513ce0d6c1d18135057e051a0d1c2bd055a041a0cbc0752152065c8ec8e1e832f01d485480011c3d02ce008802880eb015485483a12626109c310922f0c8617e42ff80750386191c8a185fb057e02cc04a8211003101d602a8a4b090101564db80592152065c0d1862723be47041b0800900ea06dc57f81eb080e07d41d084a500aa477a0fac05903ee460c0fa41f78e9a42020fad0a915fe477c22483a104da15820f5c44907fa0ffc272809b22ed06de305923714ee0ffa03ad1c10012477c2248059215201d423f82e715a226e44a6848280eb124c99c8485238201d400491df00b242a457f8ea3036e103c15f84071a8642041cf836b03e9068e02c90a91c3e068c2428197000611fc305804d1782073c47c85e90c5607ac224840f0f86247a0f5c2bd262a240c3ca814c8347065c1d081a303d6182c53b81a083d701648548e1e834701648548b6b1c3d065e02c90a9032e1244198419780b242a40cb833103ee01648548dd510c607ac23f804d039e26e44a6847b038a136c241854f10c2496437681a3006107ae0fb8863090a016485481eb15fe097417c8a530536112456c84070352353a0fbd0a900b2172c30583031d4e0a6c1564197a152016492586ed03ee0ff43058ea7032e0d6413a4197832e097405741f7a382002400a91df089242a402c81eb080e07dc6e58ad886c3180c4284331a4320cc480742ed8bde3952107c4f10299080610093011f5608141038ec0840308047548fab041e3eca100c2011d92080c75d420184022692031c45900c503c607882ec830718cc013837f06c2060a1bfd18d0bb6469a1b0c1fd1fa10cc675f836120110c3e1d0809b214217a400a846715010b8e2eb90a0820710e40c94027800a18cc0e08247020611fc5e085ab082a048421c8cfd004e0e7c0c181fd24b63f441a9834d05ca053401089628307001475f41039f5600141048ebe800b040c0b682e3097e00140bd838d00b2058400080170462403c7fd899d040e1e9c7d5400585c612fc0818183000a00040b6900f06fe401c198842902c2439c1878385183d0e4617184bf02060e34081808500d603e2171c16d1ff605840b382e302da040c1c890090896000400b8f67046205ec8079007200a17c4309872d133a18b41c9887d07890e4e8489347040e40442848faa87230b8c228900885c7040c804900f020600048ec80f90082005c0b68de31bca3fec80382e102c21054118872d03f632647e887410c5a0b8a081c39702060e441cd8392872314548cd816104620fac804410388aa40240818390873712fc135c453000a191a081c4bf04d6114c08185fd0f5600142088649002e0584118426b84d60e5e000801684d7001c1c9844d200a05b47fd846f02c23e1c118810923f209ac8084393897e109c27a439182ce3d9a1c6c19308ae00040b691a7133907ce25c84f103e50e1e1ef8ac8870b05b4197432d865a326a06cc0e509360af415680d9005104ae09588b887031774784437d8b9e4a321bdc3530c8d077e32e84f081ab064c06a8246828f051c156801105660f0c6ee815903be46bc0e0436f8d061b7c258876503520d060148c9d18a62cfc1f7851e8543175c4648344828f041c525813a812b12640b58449097e0e8415188bb057e05b40b48895057a00a410c807d02c6025439b81c1003a1bec99485230606255c0d4868d02520a841d68cb91922326c0a38ade812b25bc1f183a1057e0af410c816b112a00a4151852f047a188418190a91496129c1508095075a0f24094814f05190ce600c84af046d0cb63be8c3a84ab0e9412a9092864f122c20443259e2e116c78643218c0e11e490a8b6b14ee12948fe4313864e05ba186c65d07ad0c2e0b08214860b36bc7ad42f3873e04da175c72d20710b7e03e835f1da50b5e7878f0d070a3a2a076c0ed1e1d0b4e4a8842481a3112406842a791ce299c19c8a5684d309a41a4833d14d909a653a834114cd09661698ec284ab0da42564007800e03d620680da800f12fc0d283910352125c07180db00522cac56f8c9d07820e3c1b387cb0f76417c40988fb01ea)) (q (ReplayFast.packedGroup 6 0x10e4311932b0786059c00280af043225dc0a88953053a2734331402b8096002c0158005055a02bc10c804f087205ec22981a900b60a6c07b829704720dcc010405b8122418a027c3e305360a641e490728057012c0058009005610e4061843907c60fac15e8001002e05b40d481e50786022c0a1821503da095a015c04f00b6187c13581a9057e0af4000801702ce05b402e825304a2138c234906302c2264c0158385008a085419282fb01de0a9a02ec1a9057e0af40b389cd094648b4055806502c2264c08d867680b70afc02d85e912ee17f4240404f809e0174240405b8b9a175423388f90cda352402e84e08097002c00483a100b606a403185fd00960fdc194818d0aa6155421f80750c7625ac03987330e3201b497882bd057e0f0c03f88f9032e024c120891d022a01e2036c73300da4a5c15680af11f20a4c03b818b005101de0ff820b1f820d6474840738016012c004805b00ea25ac31d83a1031a005c19485530632018c2fe807700da02940b180731ad21cec289802901821b6c08f80af252d0306036889505664a5a052c143046207fc10a8351016501de005804b0012016c03a83a1031a005c03b92f106a2058c04dc0b3046101de004805b0742012c0c68017001601d44b58329087e06a415f88f9112a2474094807702c61e1203bc029044e00aa03ac329087e01d414482be80eb018c2fe86410c3e0ca421f8075029a2254057407580c617f48b8864125e227b400b8163046101b615e82bf050623e2025c00b0012016c02580630bfa190c31186470f0a1cd425b404b8012002c02d806d002e018c88b81a924164b546a782d70096058c02285290055012e005800900b6018c323806d0bfa190c311920b009617540d4816f25e222ec3fe80a5057a1e6436d406da22e018c1d0806d03e245e496a84a480b7002c21c911703aa3b6c00584390012016c0ea83e306de02a202dc4390bfa190c31187850872445c02d852f002e17f432186230922074c24983e30c8e12c425f83510e6a06a425c833300ea0a8c15f823503ca030401481290eaa01f42cd916f17620ecc60040758a5e005c12e80af0461016e0b184390bfa190c3118491090a124c32383a1168a4bc405282bf082a057c6a188bb16220dc4424400b8012002c02d82470926070202dc1610002005c0b6800b007600240d4922d00b201a4042843908ae016c1fa849d00ea08543168e67070617a491388a1000a05941ac8f4680eb01a40008017001207fc1038005066e0afc450862d051d01664e781d680170024012816d001601644e581d680b300940b689b503ad002e0058009087200940b68059000a059403a807703fe12f477a4077897a3c1a03ac20d040600a407d8eee80b3002c004843908ae0fd40128001002e05b415e82bf0502065c02d862d00b2081c18540598002005c0b083368017002c014404180be26d410381fb1f460dd47d0400b8012009400580010352418c02c816d09e603a4221805b008203bc8f9897080b3009400581a920c605b402c8317000a01a415b90ab0876110202cc415004a002c0d490630002005c0b3816d057a0afc02c81d705da01d461d843b05c23d3c1038f2480eb0e841a18349067a0064588811f1172121c60f8c19058d016615f8895057a1054012800b0352418c0b3816d00020e840348fbb2156017c220843b0686006458883010256078c24386c9058d009612381c1097e10e42488e1f0352009415182bd057e0a0c6a183a7005201f420a92c7068204a41e08cb9065900960e0812108e200a2004c3a1001210e403a802500ee026c02c81a901ba189c31780ff01e2129412e823505960792078c009087201d401280770136016406e862f01fe3a8c315862703520fcc33a802901e6039498a814d0e6e0d4c57340dd8012026c1fa8059004a01dc03a8439074217a40cb846701fe129403691a681370024012810708b901de310844508ba11d4233896b22cd00960048439013601d401280dd032612341fa83f304660afc10083a101fe06448d380770c5e463444581b521be26644b3911f02d2052c8aa921f015e3eac014801901e20b6c12c40ff857e02bc75340dd857e05b400091a7062d026e00484450c42009403a84390742026c2f490570ca20afc06e819106510376310842708720e84194818d087a25b41b680310571026e22284390bf21202012c0090872026c012862103dd02c615e83cb03c9009604d80ab016201d4004843901ba01ac012816d02ce00040d491a7063a4abc18b81e504a60dcc4e681e681bb026c08180088137016403a8009088a0e8421c80b101560fd4246809b234e2bfc1f980dd083e0c3c21e843f234e01c41458895045d037602c8075001211141d08439016202ac1fa848d0136469c75183f301ba05a42a790a3004a01d48d38ea301fe1fac0b1811a81ff153c03a8ea301fe0d540a483cc81ff22544cf40dd8652002204dc44924fe107404d8a0480eb00241d0800301ba0fdc67e8159091a02ac03a8449083a281203ac0dd19fa05647ae849d0012051c03a80ff20ea2f041fa83f300b200cc001819f0bd2428400a84ef06a6053421f8d6d22ee0ab42de8cda833f41d4313841f00520d4c0d4911f0536006c376415981ba33f400483f50872065c20d841f02b1065e1d085e912ee3da20acc0dd19fa) (q (ReplayFast.packedGroup 6 0x4b1c2178bb3221a412a025c43f009601543b78255209a17e40d3405583521c6c939804d009f039401883aa809b0e9430f86190d1e117a025c04d0352012a026c43f0e9a1c6c8268e53209649cc5d98eaf0d320fa489a82f102721c5485a84330c560dcc1b482fb009a10e41ae802a809b038c38d80db00520bfc04f85190176092c008900e80971c6c025802901ca006c182404b8e3649cc5d9861f0bd21a64023c0e51eb2006c01440419b2e00a201bc037007f0d1c00c4039857e02bc8074037887e0fc423e8703078e1d34394872d0e360cd414f82c5006e00e43c7811f22d2428c01f904b1bfa07040158083057e02bc1c8403f8bf6145c15f901080730af4156901123f2403a01bc43f07e211f43948139006e0cd415e82ad00ba0c4c42240378e9a1a2408f82dd057e02bc8084035877e30ea019c1630a5d00ae00b84f3005600cc07181c102da017c1e880350e8206ac3948c4e806b07040b6805f07a2058408081a9163605045fe813f134e2b24014851d021201ec25f86a5006a310c4048123006e313c1a584a1100a201c62987910192025c46f4035838205b402f83d102c206a401a8c4f006f0b0c1754035838205b402f83d102022c6c0a08bfd0942300c629803505c20cb201ac20d207100ce0b381c0805707040b6805f02ce005c07c833500563dcc81c902d06ca0d8c01a8fc300661f8c7e181af205a00dc0e080f9057a010494d8281086e1104044813302c23e5201ad02d006e0704928803f1fe20af415f8f9d010a06c4132824b0882019c21b80891f2a042418480ac80670b5405e8038805700ac01982071f7100ce0159029066a07049288186805707041ba82071f6e4944296402196762c6c3c08b3e8017000c2e7837d048e0aac1fb802b0042002c0198ea700520f8407e886480670e840c891a7231a25640ad4021857e2254010402b8006173c15583f700aa000c2e782ab19fa0df4123803307ee37544dc9075004313340a6401d8872143a005c2211f8100261ce8c5080070024005802b087206a4001845700c604d42ff925512d605ec02d849f00ba0254886829a800700ac21c800b00060024305804d178233f41cf803502a2012c0cb801d048e00040b68167010205ec33b87eb21fe01740108047023e1e9c31287130536041c190404799fa2f041cf805d0006419c0008017009e011c143827b0c61017615e806c809f047c0a482bd055a08c200ec02b0872002c3058cfd0096065c01a8bc1009a000c229861f0c46013c08f82c5069a0cac8eb83770039013e005860b19fa00ac01a804b0872065c311861d08a6013c0f289650051013e004802b08720e840d4800b0c16000c0268cfd07e600d40258197178218ec288805d079e013c5b581a080bb005c311861f0c3a10fc835931501620ddc15681c50462045c193404b806a00ac0058cfd1782013430583a1087206a40048a77048601741568005048e012c1bb801d09760f3a00ec43911d20d34073801d138e188c197814902a6254a025c02b08720024005860b14ee01741568005048e2f0402684cd01ce012c00e82c5069a271c6e9404b80ba00ac21c81e10012002c3058a77055a00141d0804b02c6211202ec00b19fa090c3058a77006a2f041d0802b0872000c004811f00ba430c8b6921d053a1e3c059804a80bb002c0018bc119fa047c3058a77005610e4004804f008e091a027c3cb06ee002c0018bc119fa047c01a804d074200ac21c800908a602cc02589230536278c1a988448097063400b8917046100d601583f3001633f45e0804d0c1610e40d480030012434c07280930432012c12389eb009e00d4070907100ba37ac0328295003a271c330809b002d0196071829913c60d4c0b7842d04c6335c97c8cda80bb08641d084a507aa157c14282f70cf632f2027c02b087206a4072800b19fa012c004824712ee19d430e863b03c5012e1d0802b087206a4072800b000633f45e090d30126020491690bb094a2dac023c0b3000900ae0058003001200ac7ce804b0c162f0491b8cfd01c60e7c0d490d301ca024c0328247009e011c248805c80cb48dc5e081a902723e74323837b1352076c0b7404b838217fc32181c107c60194054402b80160024015806900c613cc025925107c6191c92a86a9053609bc3ef4069805601a4005406d855a0012034d237178233f41d08433087e013a015c00b0056182c5e0923719fa124c248839f009e0176051825f057a1e3c255404f9206053446887948057002c004804b0056013c02e81c1015217fc321806580de00a403e836e80bb06a403d800124a2022c00b829b01620afc44a805d21c201bc1b789b280bb06a422080290252033c1968340809f0024025802b00160f8c0e0803f000205b4042805f002a105402787410e7e18243c78bc6809f00040058003074209a40088005149a0afc13e82870496092444a84a7029a157c3c78271059d00ae004804b001600ac1f181c1007e05b4928808500ce24dc90a8741038205b402f8167047e06ac16c872917e1012e15e82ad000a04ea015c3c30056070492881e5053500ae2ff91dd03ca2102005c00b009605b40158623009e191c27d8642809f012c005802b0bce06a403484a90c46059c21c808300b6013c15f897712a62734259404f8096002c01585e7035201a4254805b0106) (ReplayFast.packedGroup 6 0x1943358048807b07640e4803d0e820fe40c0404b8096191c03a4061800a0e84174849700c21244242815680c30e84030821700950186034821700ea4c4c030807280eb00140e0821f079609e2025c00523b200ac0b6804b0c8e41ac25d84fb1a91012e1e582a5009501ce15282bb027501c6002850680db0014194406985e20a42033c3a521a901961d285d080a71a6c08940478742129a017c3af0451002e37d862b0055001621e843f000a0084002843d087e04a41308029167e2c6c00c83b500ca10f4002843f0252002c06d889515ee098400c80e3153600a42a7811904462ccc08e812c801710f4002843f167e1d140948261003211240718a9b16362cac01480170b1a027c1b3800b0fa22ccc41c802f17f5002e0b884df00a60622002c06d0892005c21f80050a9a10f40188d6f0fb21eec034802901c6251c1b380db071e011c82f88110016153c03381dd00060cb40d98c0e80df449c001406d887e001421e803101ce03947ab4069887e001421e80c501b1002e0148047000a002c9a18bc88017112421e8047000a00c447d87dd0f3e1fdc21f854d002e05340058685077e167434886e101b622545bf4047887e00142a680e3087a1634383819b0fb21eec0238069005201b45788cc506ce1e1c06d8895198d01a6014843f01c62bc4034806d887e314a034c069008e10f4224843f000a15342c6870703361f643dd801706ce0e3c06d8bcd198e043c89f811d00da0b44262406d80320e7c09b800280d3011c21e843f000a15342c6870703361f643dd806d112a0c52023c43d087e001438380e5008d0016014843f000a3274071843f000a314c57883b3071e395c69f87d920be036c3dd881100de00e45c1809d199a053c0348cac80df10fc0718af118a60e3c2a9806f07a601c408f821a80e310fc2628c5280df10fc239406d81c610fc5678c3f0052151444a85d1061a30da002c005005101a621c8664800b11240718017000a002c56f8c3b0efa326c130801914b2303c03481190372324429d80da80d300140058c3b0efa326c1308019078201963dd881311e5012631d8048801710fc5a1400581c610fc2a28067029a001444a85d10cba036c1eb8aed0f022b22002c067019e0f046d187dd0f3e1f6c3ce806501c6163405782bf000a002c00380db217a084a033c0cf0782368c3ec87bb0fba1e7c3ed879d00ca417c40887b900ce0acc15f80050892038c21f8551046e35dc06d843907da3eac034806d199e0cd419c816f04c20474111838680db10e40718ac9199a0e643328c4280d3112411b816302be01a40de801880d30c0435c800280cf033c1e08da30fb21eec3ee879f0fb61e74032844901c6005c21e858d0a8a019c130889511062fbc2e8866b0032036c31d8cc1037201243b284c11591019e21f80e3070e368c3ec87bb001234fc06d84390006199401685710232061400c811d05e5019622480170b1a0b841f782fd096a1d9429f851a80bf00940dd403f807e070202ac10502821f743ed818f0f3e1e7429f82f50a421a0c36f84b0809f00943a0404589fe1022008c04502da017c00b81a9048e064c01280e306a20d4c5e0918d00ca01540338029005a04a41c3801109be05cc2cd804f01b600640928ca7118e0444600404f8052091c0278071044e0a2a033c247231a064c5e08007112a03fa032c24706a246341a98193178209d202fc24703260094269841d24fe007420881a522aa48f413a404582da091c250918d087e13640c98025099a48f424b81a504e90096022805f004a05b4123402580be01140b681c106a62f0426b81c10926009202fc065008a019c211805f0bae000a033c06523b100e601c802880cb011400084490542000c02fc4d701a9011639980452626017c02d84d6808b1ccc4928033002e058c00180d309ae011202fc26d0892252c188405b924a000a005c439001500261c7800880ab0fcc003404f85c6000a026c43f07e100fe29290a280732e0c15a8c52806f32743c08c3a806b05dc565401b806e00d439487230e5a0cd400d84e505e21d3438d81a9042e00a401c904b209a00fc28581390702013201fc71b007206a4303800f009d00e610b841102fa113c323401b806e00d439487230e5a1c6c19a80550036003c01c805b0bea17fc01f8fc9060208140b38ed880b70cd438d872d0e5200d401b872300aa1c0400d8039005206a422492c70d121d348258dfd009a0e8400384312081013672984490866000476981c10a4a0b2c20983ab01d6146201cc3cb001e0e9449e84d10071006e01a80370e361cb4391872900aa1c0400d81a9074a1c6c07280311eaa24f4026835b0cd6011e15d82a51e79006e39687290e361c8c01a803700aa0cd4014871b008e17d484c85cd1b3a039400d83aa808f06a4023405588921dbc82690530bf6015409786d280ab069c12a403786920de41a4803508921c6c62980d701c602640d4802915920ca401080db18760f0442383d703be006201ac037006a015419f88b680ab00dc01a80d70e362ff4623833b0352006401085ab1202310a01ac03701ae1c8c38d83350352005c01080550f020f0401a803f0e960b1466f84f10746047c11d8c4313b23eb409e915d02dd00d601a8b9e80ab00dc1a48c5280970aec0024037806e10fc39487230e5a1c6c19a804b03b2)))) (q (q (ReplayFast.packedGroup 6 0xb8402a8c1f08fa1c0c0014013801a3262003c00d0352001c59d401180c2131c0254007801a32640088007112a019432e8012800f01fc00a800d017a002c2cd80e3000e1e9462783b30151005600680bd0022313c5bf83b3010a01b406a401381c2036a008c0e315da00360d4800d003a038c0348ac8801b00540068c9d002a00440d48b2a80230054009801f04c2006400e801100e6135c0058a590092303a00fc01304c200641da801f002a002c28a80e916ea038c56f834319cd007e00e80da802b007406d80e30026098400c838b003a004403984d7001a001c00581a9002a007c02480650cba022c2478af114b22a6a00fc5150072032407482370e8a029454d86bb166500560d4801304c200641c5800d003a001c005851517f61fbc32e8039019203a404580a51535004e00e800d01b60a3400980e3070e026c3e5905f01561432009c00d0026038c1c34013803a036c006828d00f6314446d87cb20be314c04e850c8023003400e800b074a0f6c2b182f101b60e1c0168171051a00440098c510126036a009c59709be1f2c3ea8a8711fa1d1462b4011874a003400e80db000e0f6c1c3828d043a036403f850c801b0034008800b0a2a089421584b080231284059801f069e00440e482bd0306403a008c4a10166002c28a800d234e007c1a785cb214201ac00882bd201e3f440fe8ebe8023003400585150b96428403591a7003e0d3c028800d001614542e591a9214201ac00e80e312a2001c05185cd003a002c28a85cb2142004c236806b002a46a418f91a7059a007c1a7874d2192014c03b8731007a1a7a006c01102c2004400681c9003e0d3c0e086070219004600684ab0d12243c00f834f094200440e0816d01021acc86380588023007c1a784a1002211440598023004e403a011c01f001a07241a7801d07f248f425582831c3d003607181a901ca0034061801f069e12843a6801d0016145402e83fb03820fe4011896112a2364c05b815d011a00c40228025010e05ba011c1a900ba039415e8040801b007c1a7874d003a002c28a802300ba07040148179017e493c6ce84950cae102400680ea8053008c00f834f00ba070423f80e5006200967aa8f2704123a6a011c01f069e00744c0816d0045007e00e800709ae007c06180c701b60b04815819501cd007e250800b0a2a017c01281c903b212ac27d804f10e200aa00ec01d00da016a00ec06d004a01ba005c01d002e05ac014826100ae00cc036802501c6007c62181a90002002c0b7813d0032314c5648b1b07ba4a82005c0e3003a00cc03680250052304400b805704c21d2c1d2800a803f038c0148033112a007400b805704c2019c0178083003e006455481190f96417c05581a9011d00be0718067003a00cc0368029112a005c02b826102d606a404c802e801732540af80cf01a2155c058824f0086011c33482c91156230c005402f8ff2006405c8745005e2a6c04a848e805f03045998af7005e2c4a060c0ab01aa1f6404287bb02322dda05ccaf117062cfc04280d4812b02ac83080ca80cf00a40198895003a01b400b805704c205ac00c8adf193a32445ba8745005e02646074033812a038c0198067003a00a4130801901b62b7c1588b74812b019c01980e304b600740148005097e005c02b826102d600640d480db00720ed404a8083011e03345544095876a03240528b330f9a2a6a01ccaf100722cfc03f80d880cf007401482610032036c61d806716c6019432e80e315920e540454067803a005c014806700fb038c564406784c2006406d807d00ae310c0b58c53187606243e5905f013a06a458d4033803a005c014800509ae019433581e917de019c4b5841b0df600cc3b04029803a005c0b581a9025202541d0806d00e6026425f80b918762ff462983bb0166075401440b9803a005c0b582a9003a005c04a816b035204a4055905f102205ac03680990172038c1c380090181025606d801d002e05ac0d4812901c60e1c004806907660334154401d803a02540718034812b00744018095035206fa04acc4f001232640a690fb183e025482f88110181007600b81a91932313c59d83b301e2225400e80bd16fe035404280ee81e3313c64c80ab0fb21eec06d809b01df038c57640eb8d3e10c403b400b804a002c39f40b998421df4611406380c609fc0c9408b8116497405c40e9810608da008c0730742030c008824f25fe1d02029c0130e8205bc02980e921d64ce403b40e98956264c8b48dd6805332e401440e789ee00a2070c3d70051037616f8028800b001426a40d9929200a206bc419005103560a78028819f00141a240c9a17a00a205cc0b90051031613b80288187001426c40c183ba00a205ec1310051023e04780288163001428240af88d600a2056c00508c502ae72b80288153084c01440a591a600a2051d2ab005102860d68028813f23c4014409d863600a204dc3670051025e6608028812b486c0144093a2a200a2048cda30051022e43380288113333c0144085813a00a2041c2b5005101fe067802880fb0284014407b813e00a203cc005216901de002856080eb0abc0144073800a10ca034c02901b615d404f8b1b000e30ec21d806918a60f0469f88470a560022034c02908ca167c0b584a1002e2ff463c81450fba0d3c4844045800a0112024c1e917de) (ReplayFast.packedGroup 4 0xc32380dc80230034005807f0b3e027c04b835710861f84048400f800e225400f400d80fa000c00d800b076602ac3c0905f10220224008848f01c6003c578800d09950046001801b0766002c055905f102202243ee87f70f0201fc071800f15e22aa4006889500ca132407a80db0cd619c40ba8aaf060e02b40ce87f5002d002e00580e315bd003e00382fe801b0ea41d38aa88017002c0368c3b0006006c00683b316ea464c06d400b801a05fc007801309ae004497e84890926000c00384d70742099c01b800b0c8e012c1748255000200fa008c013001e0034008808516e90046001800709ae0e8400e80370022002a00fc061098d0076001800700023a2c01b800b0c8e09540308f1303e6118200ac0070c8d004e007800d02fe004c00a84a325fa02d401d8062802b02ec06b80070c8e03b2009c07307420bc4063400f801a000c009807309ae124400586690cde00dc003864700960f64007810a80270e841d2867c801b30ec1d9838f001a026c3dd88130006006c01b800b07a6134403a83cb1769003606d8895001708ac003c71b0007038c0068007029a00d400981a9037e000c06d800b013e0334341804d02a9002e071800d000e00d41c7839d18a9000e1d08003097e01ca001c013000e00340d481bf00fe002c2cb814d00da)) (q (ReplayFast.packedGroup 3 0x6000843900090006004800700060e8400580130332191c44a8061001e2bdc599804b01420004008400b800e002a002c009000e00140df4013800e191c00481a901c601c4069801308222c6c54d80db013601ec2ba87d11e1e20e41698b2b01be0312009c00900e2034c07181a916662a6c06d807b032a029a006c007001206fa005c0210013000c006800b00120ecc1c780ab20be204400d821d07a5004610f85c300310026009806d001a002c06d80e1002219743418015019a0e240938008802b0eb41e0807918a5004e0098017002a000c00582e1002600744308500803b000c005807f06be3d52009c001000e) (q (ReplayFast.packedGroup 1 0x2400080e315350006001800900160034000838f1656036c04d808b0fa219743dc806509e2095425c812715ee006422f80af0142189458186b51665) (ReplayFast.packedGroup 0 0xd480091636)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32661 : (runProg 6 (evenMask 217) (s32661,get4 s32661 0) p32661).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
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
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2644 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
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
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4440 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4484 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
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
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [60] 0 0 (by decide))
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
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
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
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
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
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [43, 57] [12] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 58] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  intro h20 h44 h56 h64 h72 h76 h80 h96 h103 h108 h120
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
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
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32661 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,Z7640,(R u1 Z5 1)⟩,⟨(R u20 Z1001 20),(R (R Z4695 u56 56) u120 120),(R u20 Z1001 20),(R u20 Z1001 20)⟩,⟨Z1759,(R Z5661 u96 96),Z1759,Z1759⟩,⟨(R u113 Z2553 113),(R (R Z6508 u44 44) u108 108),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u76 Z176 76),Z3799,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1180,(R Z4873 u72 72),Z1180,Z1180⟩,⟨Z1946,Z5801,Z1946,Z1946⟩,⟨(R Z2786 u120 120),Z6717,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4146 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1357,Z5230,Z1357,Z1357⟩,⟨Z2172,Z6024,Z2172,Z2172⟩,⟨Z3037,Z6976,Z3037,Z3037⟩⟩,⟨⟨(R Z692 u16 16),(R Z4483 u103 103),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u93 Z1496 93),(R (R Z5504 u56 56) u120 120),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2360 109),Z6260,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u64 Z3271 64),Z7321,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7713 u44 44) u108 108),(R u65 Z31 65)⟩,⟨(R u93 Z1083 93),Z4731,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1811,(R (R Z5703 u56 56) u120 120),Z1811,Z1811⟩,⟨(R u113 Z2604 113),Z6548,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z263,Z3866,Z263,Z263⟩,⟨Z1200,(R Z5091 u96 96),Z1200,Z1200⟩,⟨Z1972,(R (R Z5839 u56 56) u120 120),Z1972,Z1972⟩,⟨(R u113 Z2934 113),Z6756,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z466,Z4198,Z466,Z466⟩,⟨Z1401,Z5270,Z1401,Z1401⟩,⟨Z2215,Z6078,Z2215,Z2215⟩,⟨(R u64 Z3057 64),Z7082,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨(R u80 Z759 80),(R Z4531 u96 96),(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u93 Z1532 93),(R Z5540 u96 96),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u45 Z2398 45),Z6378,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3337,Z7491,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3684,(R (R Z7797 u44 44) u108 108),(R u65 Z65 65)⟩,⟨Z1124,(R Z4810 u72 72),Z1124,Z1124⟩,⟨Z1837,(R Z5733 u96 96),Z1837,Z1837⟩,⟨(R (R Z2676 u84 84) u120 120),Z6594,(R (R Z2676 u84 84) u120 120),(R (R Z2676 u84 84) u120 120)⟩⟩,⟨⟨Z300,(R Z3992 u72 72),Z300,Z300⟩,⟨Z1254,(R (R Z5140 u96 96) u103 103),Z1254,Z1254⟩,⟨Z2032,Z5868,Z2032,Z2032⟩,⟨Z2984,Z6823,Z2984,Z2984⟩⟩,⟨⟨Z531,Z4336,Z531,Z531⟩,⟨(R u20 Z1422 20),(R Z5420 u96 96),(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u45 Z2307 45),Z6128,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3104 u108 108) u128 128),Z7114,(R (R Z3104 u108 108) u128 128),(R (R Z3104 u108 108) u128 128)⟩⟩,⟨⟨Z901,(R Z4591 u103 103),Z901,Z901⟩,⟨(R u29 Z1569 29),(R (R Z5577 u56 56) u120 120),(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u49 Z2492 49),(R (R Z6424 u44 44) u108 108),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3417,(R (R Z7539 u44 44) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3737,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1146,(R (R (R Z4834 u56 56) u72 72) u120 120),Z1146,Z1146⟩,⟨(R Z1870 u108 108),(R Z5767 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R Z2755 u56 56),(R (R Z6644 u44 44) u108 108),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4027 u72 72),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨Z1330,Z5173,Z1330,Z1330⟩,⟨(R u45 Z2095 45),Z5988,(R u45 Z2095 45),(R u45 Z2095 45)⟩,⟨Z3005,Z6890,Z3005,Z3005⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),(R Z4392 u103 103),(R u80 (R u76 Z596 76) 80),(R u80 (R u76 Z596 76) 80)⟩,⟨(R u29 Z1474 29),(R Z5459 u96 96),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2328 109),Z6186,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3209,(R (R Z7208 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R Z983 u84 84),(R Z4643 u103 103),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5622,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2517 113),Z6462,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3467,(R (R Z7590 u44 44) u108 108),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z7660 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u20 Z1005 20),Z4708,(R u20 Z1005 20),(R u20 Z1005 20)⟩,⟨Z1763,Z5675,Z1763,Z1763⟩,⟨(R u113 Z2557 113),Z6518,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3816,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1184,(R (R (R Z4885 u56 56) u72 72) u120 120),Z1184,Z1184⟩,⟨Z1954,(R (R Z5811 u56 56) u120 120),Z1954,Z1954⟩,⟨Z2828,Z6723,Z2828,Z2828⟩⟩,⟨⟨(R u1 Z408 1),Z4156,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1368,Z5234,Z1368,Z1368⟩,⟨(R Z2183 u108 108),Z6050,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3043,Z6989,Z3043,Z3043⟩⟩,⟨⟨Z696,(R (R Z4499 u56 56) u120 120),Z696,Z696⟩,⟨Z1500,(R (R Z5517 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u109 Z2364 109),Z6270,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨(R u64 Z3280 64),Z7341,(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R (R Z7734 u44 44) u108 108),(R u1 Z36 1)⟩,⟨Z1096,(R Z4772 u72 72),Z1096,Z1096⟩,⟨Z1815,(R (R Z5717 u96 96) u103 103),Z1815,Z1815⟩,⟨(R u113 Z2614 113),Z6560,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z282,Z3875,Z282,Z282⟩,⟨Z1204,(R (R Z5098 u56 56) u120 120),Z1204,Z1204⟩,⟨Z1976,(R (R Z5847 u56 56) u120 120),Z1976,Z1976⟩,⟨Z2952,Z6795,Z2952,Z2952⟩⟩,⟨⟨(R u76 Z486 76),(R Z4222 u103 103),(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1407,(R Z5287 u103 103),Z1407,Z1407⟩,⟨(R Z2236 u108 108),Z6086,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u64 Z3065 64),Z7089,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),(R (R (R Z4538 u56 56) u96 96) u120 120),(R u80 (R u76 Z810 76) 80),(R u80 (R u76 Z810 76) 80)⟩,⟨(R u93 Z1536 93),(R (R Z5547 u56 56) u120 120),(R u93 Z1536 93),(R u93 Z1536 93)⟩,⟨(R u109 Z2420 109),Z6394,(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3353,Z7501,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3691,(R (R Z7818 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z1132,(R Z4817 u72 72),Z1132,Z1132⟩,⟨Z1850,(R Z5741 u96 96),Z1850,Z1850⟩,⟨(R (R Z2680 u84 84) u120 120),(R (R Z6604 u44 44) u108 108),(R (R Z2680 u84 84) u120 120),(R (R Z2680 u84 84) u120 120)⟩⟩,⟨⟨Z305,(R Z3999 u72 72),Z305,Z305⟩,⟨(R u93 Z1287 93),(R (R (R Z5144 u56 56) u96 96) u120 120),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2039,Z5954,Z2039,Z2039⟩,⟨Z2988,Z6833,Z2988,Z2988⟩⟩,⟨⟨(R u76 Z541 76),Z4342,(R u76 Z541 76),(R u76 Z541 76)⟩,⟨(R u20 Z1431 20),Z5430,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u109 Z2315 109),Z6138,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7126,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z928,(R (R Z4607 u56 56) u120 120),Z928,Z928⟩,⟨(R u93 Z1593 93),(R (R Z5581 u56 56) u120 120),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2505 49),Z6432,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3428,(R (R Z7549 u44 44) u108 108),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3758,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R (R Z4841 u72 72) u103 103),Z1154,Z1154⟩,⟨(R u109 Z1906 109),Z5780,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2768,Z6660,Z2768,Z2768⟩⟩,⟨⟨(R Z352 u103 103),(R (R (R Z4034 u56 56) u72 72) u120 120),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1341,Z5185,Z1341,Z1341⟩,⟨(R u109 Z2116 109),Z5996,(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z3018,(R (R Z6910 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4416,(R u80 (R u76 Z603 76) 80),(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1484 93),(R Z5473 u103 103),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u45 Z2332 45),(R (R Z6206 u44 44) u108 108),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3254,Z7240,Z3254,Z3254⟩⟩,⟨⟨Z988,(R (R Z4658 u56 56) u120 120),Z988,Z988⟩,⟨Z1733,(R (R Z5639 u56 56) u120 120),Z1733,Z1733⟩,⟨(R u113 Z2521 113),Z6472,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3500,Z7601,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R (R Z7670 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u20 Z1009 20),(R (R Z4712 u56 56) u120 120),(R u20 Z1009 20),(R u20 Z1009 20)⟩,⟨Z1774,Z5688,Z1774,Z1774⟩,⟨(R u49 Z2576 49),Z6536,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3824,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1192,(R (R (R Z4894 u56 56) u72 72) u120 120),Z1192,Z1192⟩,⟨Z1962,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1962,Z1962⟩,⟨(R (R Z2837 u103 103) u120 120),Z6734,(R (R Z2837 u103 103) u120 120),(R (R Z2837 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4174 u56 56) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1381,Z5253,Z1381,Z1381⟩,⟨Z2187,Z6058,Z2187,Z2187⟩,⟨Z3047,Z7010,Z3047,Z3047⟩⟩,⟨⟨Z722,Z4510,Z722,Z722⟩,⟨(R u29 Z1504 29),Z5527,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2384 45),Z6356,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3319,(R (R Z7370 u44 44) u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3649,(R (R Z7750 u44 44) u108 108),(R u1 Z40 1)⟩,⟨Z1111,(R Z4783 u72 72),Z1111,Z1111⟩,⟨Z1821,(R (R (R Z5721 u56 56) u96 96) u120 120),Z1821,Z1821⟩,⟨Z2626,(R (R Z6575 u44 44) u108 108),Z2626,Z2626⟩⟩,⟨⟨Z292,Z3881,Z292,Z292⟩,⟨(R u20 Z1212 20),Z5118,(R u20 Z1212 20),(R u20 Z1212 20)⟩,⟨Z1996,Z5855,Z1996,Z1996⟩,⟨Z2965,Z6807,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z497 76),(R (R Z4239 u56 56) u120 120),(R u76 Z497 76),(R u76 Z497 76)⟩,⟨Z1411,(R Z5291 u103 103),Z1411,Z1411⟩,⟨(R Z2240 u108 108),Z6106,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3082,Z7099,Z3082,Z3082⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4547 u96 96),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u29 Z1555 29),(R Z5560 u103 103),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨Z2435,Z6408,Z2435,Z2435⟩,⟨Z3384,(R (R Z7515 u44 44) u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3715,(R (R Z7824 u44 44) u108 108),(R u1 Z89 1)⟩,⟨Z1136,(R Z4824 u72 72),Z1136,Z1136⟩,⟨Z1857,(R (R (R Z5748 u56 56) u96 96) u120 120),Z1857,Z1857⟩,⟨(R u113 Z2708 113),Z6622,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z310,(R (R Z4007 u72 72) u96 96),Z310,Z310⟩,⟨Z1307,Z5148,Z1307,Z1307⟩,⟨(R Z2053 u56 56),Z5964,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z2992,Z6857,Z2992,Z2992⟩⟩,⟨⟨(R u76 Z545 76),(R (R Z4356 u56 56) u120 120),(R u76 Z545 76),(R u76 Z545 76)⟩,⟨(R u76 Z1449 76),Z5440,(R u76 Z1449 76),(R u76 Z1449 76)⟩,⟨(R u109 Z2319 109),Z6148,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7145 u44 44) u108 108),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨(R Z933 u84 84),Z4618,(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u64 Z1624 64),(R (R Z5594 u56 56) u120 120),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u113 Z2509 113),Z6440,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3455,(R (R Z7571 u44 44) u108 108),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1169,(R (R (R Z4851 u72 72) u96 96) u103 103),Z1169,Z1169⟩,⟨Z1925,Z5786,Z1925,Z1925⟩,⟨Z2778,Z6674,Z2778,Z2778⟩⟩,⟨⟨Z359,(R Z4043 u72 72),Z359,Z359⟩,⟨Z1347,(R (R Z5189 u56 56) u120 120),Z1347,Z1347⟩,⟨Z2136,(R (R Z6004 u44 44) u108 108),Z2136,Z2136⟩,⟨Z3028,Z6950,Z3028,Z3028⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),(R (R Z4454 u56 56) u120 120),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1488 93),Z5478,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u45 Z2336 45),Z6238,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3259 u128 128),Z7269,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u20 Z993 20),Z4667,(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1737,(R (R Z5647 u56 56) u120 120),Z1737,Z1737⟩,⟨(R u49 Z2525 49),Z6480,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3531,(R (R Z7612 u44 44) u108 108),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3618,(R (R Z7705 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R u93 Z1070 93),(R (R Z4718 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1789,Z5699,Z1789,Z1789⟩,⟨(R u49 Z2589 49),(R (R Z6542 u44 44) u108 108),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z251,Z3848,Z251,Z251⟩,⟨Z1196,(R Z4901 u72 72),Z1196,Z1196⟩,⟨Z1967,(R (R (R Z5832 u56 56) u103 103) u120 120),Z1967,Z1967⟩,⟨(R u113 Z2921 113),Z6740,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4183,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1393,(R Z5262 u96 96),Z1393,Z1393⟩,⟨Z2209,Z6068,Z2209,Z2209⟩,⟨Z3051,Z7041,Z3051,Z3051⟩⟩,⟨⟨(R Z747 u16 16),(R (R Z4523 u96 96) u103 103),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u29 Z1508 29),(R (R Z5534 u96 96) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u45 Z2394 45),Z6366,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨Z3326,(R (R Z7380 u44 44) u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3675,(R (R Z7776 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z1118,(R Z4803 u72 72),Z1118,Z1118⟩,⟨Z1828,(R (R Z5726 u96 96) u103 103),Z1828,Z1828⟩,⟨(R Z2649 u56 56),Z6584,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R Z296 u72 72),(R Z3978 u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u120 120),(R Z5130 u103 103),(R (R (R Z1250 u72 72) u84 84) u120 120),(R (R (R Z1250 u72 72) u84 84) u120 120)⟩,⟨Z2001,(R (R Z5863 u56 56) u120 120),Z2001,Z2001⟩,⟨Z2976,Z6812,Z2976,Z2976⟩⟩,⟨⟨(R u76 Z501 76),Z4316,(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R u20 Z1415 20),Z5305,(R u20 Z1415 20),(R u20 Z1415 20)⟩,⟨(R u45 Z2299 45),Z6122,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z3100 u128 128),Z7107,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4556,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u29 Z1565 29),(R Z5564 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u80 Z2476 80),Z6416,(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3395,(R (R Z7532 u44 44) u108 108),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3721,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1142,(R Z4829 u72 72),Z1142,Z1142⟩,⟨(R Z1866 u108 108),(R Z5753 u103 103),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u113 Z2720 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z323,(R (R Z4019 u72 72) u103 103),Z323,Z323⟩,⟨Z1323,Z5160,Z1323,Z1323⟩,⟨(R (R (R Z2080 u72 72) u103 103) u120 120),Z5980,(R (R (R Z2080 u72 72) u103 103) u120 120),(R (R (R Z2080 u72 72) u103 103) u120 120)⟩,⟨Z2996,(R (R Z6866 u44 44) u108 108),Z2996,Z2996⟩⟩,⟨⟨Z554,Z4386,Z554,Z554⟩,⟨(R u29 Z1469 29),(R Z5455 u96 96),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2323 109),Z6158,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3205 u128 128),(R (R Z7155 u44 44) u108 108),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z954,(R (R (R Z4634 u56 56) u103 103) u120 120),Z954,Z954⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5604 u56 56) u96 96) u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2513 113),Z6454,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3462,Z7580,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z139,Z139⟩,⟨Z1173,(R Z4861 u72 72),Z1173,Z1173⟩,⟨Z1937,Z5797,Z1937,Z1937⟩,⟨(R Z2782 u120 120),Z6694,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨Z366,Z4130,Z366,Z366⟩,⟨Z1353,Z5223,Z1353,Z1353⟩,⟨(R Z2159 u44 44),Z6014,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3032,Z6963,Z3032,Z3032⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z4470 u96 96),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1492 93),(R (R Z5495 u56 56) u120 120),(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z6248,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u64 Z3265 64),(R (R Z7275 u44 44) u108 108),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u20 Z997 20),(R (R Z4680 u56 56) u120 120),(R u20 Z997 20),(R u20 Z997 20)⟩,⟨Z1752,Z5651,Z1752,Z1752⟩,⟨(R u113 Z2549 113),Z6498,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3542,Z7635,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3575,Z7641,(R u1 Z6 1)⟩,⟨(R u20 Z1002 20),(R (R Z4696 u56 56) u120 120),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1760,Z5667,Z1760,Z1760⟩,⟨(R u113 Z2554 113),Z6510,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3811,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1181,(R Z4874 u72 72),Z1181,Z1181⟩,⟨Z1948,(R (R Z5803 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2787,Z6718,Z2787,Z2787⟩⟩,⟨⟨(R Z377 u16 16),(R Z4147 u96 96),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1359,(R (R Z5231 u56 56) u120 120),Z1359,Z1359⟩,⟨Z2179,Z6030,Z2179,Z2179⟩,⟨Z3038,Z6984,Z3038,Z3038⟩⟩,⟨⟨(R Z693 u16 16),(R Z4484 u103 103),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u93 Z1497 93),(R (R Z5505 u56 56) u120 120),(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2361 109),Z6262,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u64 Z3274 64),(R (R Z7325 u44 44) u108 108),(R u64 Z3274 64),(R u64 Z3274 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R Z7714 u44 44) u108 108),(R u65 Z32 65)⟩,⟨(R u93 Z1088 93),(R Z4755 u72 72),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R Z1812 u103 103),(R (R Z5704 u56 56) u120 120),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2605 113),Z6552,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3868,Z267,Z267⟩,⟨Z1201,Z5093,Z1201,Z1201⟩,⟨Z1973,Z5840,Z1973,Z1973⟩,⟨Z2942,Z6761,Z2942,Z2942⟩⟩,⟨⟨Z477,(R Z4210 u96 96),Z477,Z477⟩,⟨Z1402,(R (R Z5273 u56 56) u120 120),Z1402,Z1402⟩,⟨Z2229,Z6080,Z2229,Z2229⟩,⟨(R u64 Z3059 64),Z7083,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z776,(R Z4534 u96 96),Z776,Z776⟩,⟨(R u93 Z1533 93),(R Z5541 u96 96),(R u93 Z1533 93),(R u93 Z1533 93)⟩,⟨(R u109 Z2409 109),Z6382,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3339,Z7492,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3688,(R (R Z7798 u44 44) u108 108),(R u65 Z66 65)⟩,⟨Z1127,(R Z4814 u72 72),Z1127,Z1127⟩,⟨Z1845,(R (R (R Z5734 u56 56) u96 96) u120 120),Z1845,Z1845⟩,⟨(R (R Z2677 u84 84) u120 120),Z6596,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z302,(R Z3994 u72 72),Z302,Z302⟩,⟨(R u29 Z1255 29),(R Z5141 u96 96),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2034,(R (R Z5869 u56 56) u120 120),Z2034,Z2034⟩,⟨Z2985,Z6826,Z2985,Z2985⟩⟩,⟨⟨(R Z533 u12 12),(R Z4338 u103 103),(R Z533 u12 12),(R Z533 u12 12)⟩,⟨(R u20 Z1424 20),Z5422,(R u20 Z1424 20),(R u20 Z1424 20)⟩,⟨(R u45 Z2312 45),Z6130,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7115,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z908,Z4593,Z908,Z908⟩,⟨(R u93 Z1590 93),Z5578,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2493 49),Z6426,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3422,(R (R Z7546 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3738,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1147,(R Z4835 u72 72),Z1147,Z1147⟩,⟨Z1871,(R (R Z5770 u56 56) u120 120),Z1871,Z1871⟩,⟨(R Z2757 u56 56),(R (R Z6648 u44 44) u108 108),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),(R Z4030 u72 72),(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨Z1332,(R (R Z5174 u56 56) u120 120),Z1332,Z1332⟩,⟨(R u45 Z2096 45),Z5990,(R u45 Z2096 45),(R u45 Z2096 45)⟩,⟨Z3006,Z6893,Z3006,Z3006⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),(R (R Z4406 u56 56) u120 120),(R u80 (R u76 Z597 76) 80),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u29 Z1476 29),(R (R (R Z5460 u56 56) u96 96) u120 120),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨Z2329,Z6198,Z2329,Z2329⟩,⟨Z3211,(R (R Z7220 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R Z984 u84 84),(R Z4644 u103 103),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z5628 u56 56) u103 103) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6466 u44 44) u108 108),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3488,Z7597,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7661,(R u65 Z20 65)⟩,⟨(R u20 Z1006 20),(R (R Z4709 u56 56) u120 120),(R u20 Z1006 20),(R u20 Z1006 20)⟩,⟨Z1765,(R (R Z5676 u56 56) u120 120),Z1765,Z1765⟩,⟨(R u113 Z2558 113),Z6520,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3818,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1186,(R Z4886 u72 72),Z1186,Z1186⟩,⟨Z1956,(R (R Z5812 u56 56) u120 120),Z1956,Z1956⟩,⟨Z2831,(R (R Z6724 u44 44) u108 108),Z2831,Z2831⟩⟩,⟨⟨(R u1 Z420 1),(R Z4158 u103 103),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1369,(R (R Z5243 u56 56) u120 120),Z1369,Z1369⟩,⟨(R Z2184 u108 108),Z6052,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3044,(R (R Z6994 u44 44) u108 108),Z3044,Z3044⟩⟩,⟨⟨(R u80 Z708 80),(R (R Z4500 u56 56) u120 120),(R u80 Z708 80),(R u80 Z708 80)⟩,⟨(R u29 Z1501 29),Z5522,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u109 Z2365 109),Z6350,(R u109 Z2365 109),(R u109 Z2365 109)⟩,⟨(R u64 Z3283 64),(R (R Z7346 u44 44) u108 108),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R (R Z7741 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z1101,(R Z4774 u72 72),Z1101,Z1101⟩,⟨(R Z1817 u103 103),(R Z5718 u96 96),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2615 113),Z6564,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z283,Z3876,Z283,Z283⟩,⟨(R u20 Z1206 20),Z5099,(R u20 Z1206 20),(R u20 Z1206 20)⟩,⟨Z1983,(R (R Z5848 u56 56) u120 120),Z1983,Z1983⟩,⟨Z2958,(R (R Z6799 u44 44) u108 108),Z2958,Z2958⟩⟩,⟨⟨(R u76 Z488 76),Z4227,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1408,(R (R (R Z5288 u56 56) u103 103) u120 120),Z1408,Z1408⟩,⟨(R Z2237 u108 108),Z6094,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3067,Z7091,Z3067,Z3067⟩⟩,⟨⟨(R u80 (R u76 Z816 76) 80),(R (R (R Z4539 u56 56) u96 96) u120 120),(R u80 (R u76 Z816 76) 80),(R u80 (R u76 Z816 76) 80)⟩,⟨(R Z1552 u96 96),Z5549,(R Z1552 u96 96),(R Z1552 u96 96)⟩,⟨(R u109 Z2421 109),Z6402,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3359,(R (R Z7505 u44 44) u108 108),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R (R Z7820 u44 44) u108 108),(R u65 Z70 65)⟩,⟨Z1133,(R (R Z4818 u72 72) u103 103),Z1133,Z1133⟩,⟨Z1851,(R (R (R Z5743 u56 56) u96 96) u120 120),Z1851,Z1851⟩,⟨Z2681,Z6606,Z2681,Z2681⟩⟩,⟨⟨Z306,(R Z4002 u72 72),Z306,Z306⟩,⟨(R u93 Z1292 93),(R Z5145 u96 96),(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2043,Z5956,Z2043,Z2043⟩,⟨Z2989,(R (R Z6841 u44 44) u108 108),Z2989,Z2989⟩⟩,⟨⟨(R u76 Z542 76),Z4351,(R u76 Z542 76),(R u76 Z542 76)⟩,⟨(R Z1436 u12 12),(R Z5432 u96 96),(R Z1436 u12 12),(R Z1436 u12 12)⟩,⟨(R u109 Z2316 109),(R (R Z6142 u44 44) u108 108),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z7130 u44 44) u108 108),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨(R Z930 u84 84),(R (R Z4608 u56 56) u120 120),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u93 Z1594 93),(R (R Z5582 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u113 Z2506 113),Z6434,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3451,(R (R Z7550 u44 44) u108 108),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3759,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1155,(R (R (R Z4845 u56 56) u72 72) u120 120),Z1155,Z1155⟩,⟨(R u109 Z1917 109),(R (R Z5783 u56 56) u120 120),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2769,Z6664,Z2769,Z2769⟩⟩,⟨⟨Z354,(R (R (R Z4035 u56 56) u72 72) u120 120),Z354,Z354⟩,⟨Z1342,Z5186,Z1342,Z1342⟩,⟨(R u109 Z2121 109),Z5998,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨Z3023,(R (R Z6925 u44 44) u108 108),Z3023,Z3023⟩⟩,⟨⟨(R u76 Z605 76),(R Z4427 u96 96),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨(R u93 Z1485 93),Z5474,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u45 Z2333 45),(R (R Z6208 u44 44) u108 108),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3255,(R (R Z7241 u44 44) u108 108),Z3255,Z3255⟩⟩,⟨⟨(R u20 Z990 20),(R (R Z4659 u56 56) u120 120),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1734,(R (R Z5643 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2522,Z6474,Z2522,Z2522⟩,⟨Z3506,(R (R Z7605 u44 44) u108 108),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3615,(R (R Z7671 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u20 Z1014 20),(R (R Z4714 u56 56) u120 120),(R u20 Z1014 20),(R u20 Z1014 20)⟩,⟨Z1782,(R (R Z5689 u56 56) u120 120),Z1782,Z1782⟩,⟨(R u49 Z2578 49),Z6538,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z244,Z3830,Z244,Z244⟩,⟨Z1193,(R (R (R Z4898 u56 56) u72 72) u120 120),Z1193,Z1193⟩,⟨Z1963,(R (R (R Z5824 u56 56) u103 103) u120 120),Z1963,Z1963⟩,⟨(R (R Z2838 u103 103) u120 120),Z6735,(R (R Z2838 u103 103) u120 120),(R (R Z2838 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4175 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1382,(R (R Z5254 u56 56) u120 120),Z1382,Z1382⟩,⟨(R Z2188 u108 108),Z6062,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3048,(R (R Z7016 u44 44) u108 108),Z3048,Z3048⟩⟩,⟨⟨Z724,(R Z4518 u96 96),Z724,Z724⟩,⟨(R u29 Z1505 29),(R (R Z5528 u56 56) u120 120),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2385 45),Z6358,(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3320,Z7375,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3651,(R (R Z7751 u44 44) u108 108),(R u1 Z42 1)⟩,⟨Z1114,(R Z4799 u72 72),Z1114,Z1114⟩,⟨Z1822,(R Z5722 u96 96),Z1822,Z1822⟩,⟨Z2628,(R (R Z6576 u44 44) u108 108),Z2628,Z2628⟩⟩,⟨⟨Z293,Z3884,Z293,Z293⟩,⟨(R u20 Z1213 20),(R (R Z5123 u56 56) u120 120),(R u20 Z1213 20),(R u20 Z1213 20)⟩,⟨Z1998,(R (R Z5857 u56 56) u120 120),Z1998,Z1998⟩,⟨Z2970,Z6809,Z2970,Z2970⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4240 u56 56) u120 120),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1412,(R (R Z5294 u56 56) u120 120),Z1412,Z1412⟩,⟨Z2241,Z6114,Z2241,Z2241⟩,⟨Z3087,(R (R Z7100 u44 44) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4550 u96 96),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u29 Z1556 29),(R Z5561 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u64 Z2449 64),Z6410,(R u64 Z2449 64),(R u64 Z2449 64)⟩,⟨Z3385,Z7516,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3716,(R (R Z7830 u44 44) u108 108),(R u1 Z90 1)⟩,⟨Z1137,(R Z4825 u72 72),Z1137,Z1137⟩,⟨Z1860,(R (R (R Z5749 u56 56) u96 96) u120 120),Z1860,Z1860⟩,⟨(R u113 Z2713 113),(R (R Z6630 u44 44) u108 108),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z314,(R Z4015 u72 72),Z314,Z314⟩,⟨Z1315,(R (R Z5153 u56 56) u120 120),Z1315,Z1315⟩,⟨(R Z2055 u56 56),Z5974,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z2993,(R (R Z6863 u44 44) u108 108),Z2993,Z2993⟩⟩,⟨⟨(R u76 Z546 76),Z4363,(R u76 Z546 76),(R u76 Z546 76)⟩,⟨(R u76 Z1455 76),Z5445,(R u76 Z1455 76),(R u76 Z1455 76)⟩,⟨(R u109 Z2320 109),Z6150,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3158,Z7149,Z3158,Z3158⟩⟩,⟨⟨Z934,(R Z4622 u103 103),Z934,Z934⟩,⟨(R Z1627 u16 16),(R Z5599 u96 96),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R u113 Z2510 113),Z6444,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3456,Z7572,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1170,(R (R (R (R Z4855 u56 56) u72 72) u96 96) u120 120),Z1170,Z1170⟩,⟨Z1927,Z5787,Z1927,Z1927⟩,⟨Z2779,Z6676,Z2779,Z2779⟩⟩,⟨⟨Z360,(R Z4046 u72 72),Z360,Z360⟩,⟨Z1348,Z5192,Z1348,Z1348⟩,⟨Z2156,Z6006,Z2156,Z2156⟩,⟨Z3029,(R (R Z6952 u44 44) u108 108),Z3029,Z3029⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R (R Z4455 u56 56) u120 120),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1489 93),Z5480,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z6242,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3260 u128 128),(R (R Z7272 u44 44) u108 108),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u20 Z994 20),Z4668,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1749,(R (R Z5648 u56 56) u120 120),Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z6488,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3536,(R (R Z7613 u44 44) u108 108),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,Z7706,(R u65 Z28 65)⟩,⟨(R u93 Z1076 93),(R (R Z4719 u56 56) u120 120),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1799,Z5700,Z1799,Z1799⟩,⟨(R u49 Z2591 49),(R (R Z6543 u44 44) u108 108),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z255,Z3854,Z255,Z255⟩,⟨Z1197,(R (R Z5069 u56 56) u120 120),Z1197,Z1197⟩,⟨Z1968,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1968,Z1968⟩,⟨(R u113 Z2927 113),(R (R Z6741 u44 44) u108 108),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z455,Z4187,Z455,Z455⟩,⟨Z1394,(R (R (R Z5264 u56 56) u96 96) u120 120),Z1394,Z1394⟩,⟨(R Z2210 u44 44),Z6070,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3052,Z7042,Z3052,Z3052⟩⟩,⟨⟨(R Z748 u16 16),(R (R Z4524 u96 96) u103 103),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u29 Z1509 29),(R Z5536 u96 96),(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2395 45),Z6368,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3327,(R (R Z7381 u44 44) u108 108),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3679,(R (R Z7778 u44 44) u108 108),(R u65 Z62 65)⟩,⟨Z1119,(R Z4804 u72 72),Z1119,Z1119⟩,⟨Z1830,(R (R (R (R Z5728 u56 56) u96 96) u103 103) u120 120),Z1830,Z1830⟩,⟨Z2662,Z6588,Z2662,Z2662⟩⟩,⟨⟨(R Z297 u72 72),(R Z3979 u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R (R (R Z1251 u72 72) u96 96) u120 120),Z5133,(R (R (R Z1251 u72 72) u96 96) u120 120),(R (R (R Z1251 u72 72) u96 96) u120 120)⟩,⟨Z2002,(R (R Z5864 u56 56) u120 120),Z2002,Z2002⟩,⟨Z2978,Z6818,Z2978,Z2978⟩⟩,⟨⟨Z510,Z4322,Z510,Z510⟩,⟨Z1417,(R (R Z5307 u56 56) u120 120),Z1417,Z1417⟩,⟨(R u45 Z2300 45),Z6123,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3101 u108 108) u128 128),Z7110,(R (R Z3101 u108 108) u128 128),(R (R Z3101 u108 108) u128 128)⟩⟩,⟨⟨Z883,(R (R Z4575 u56 56) u120 120),Z883,Z883⟩,⟨(R u29 Z1566 29),(R Z5565 u103 103),(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2482 u108 108) u128 128),Z6418,(R (R Z2482 u108 108) u128 128),(R (R Z2482 u108 108) u128 128)⟩,⟨Z3397,Z7533,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3724,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1143,(R (R Z4830 u72 72) u103 103),Z1143,Z1143⟩,⟨Z1867,(R (R Z5757 u56 56) u120 120),Z1867,Z1867⟩,⟨Z2731,(R (R Z6638 u44 44) u108 108),Z2731,Z2731⟩⟩,⟨⟨Z340,(R (R Z4020 u72 72) u103 103),Z340,Z340⟩,⟨Z1327,(R (R Z5161 u56 56) u120 120),Z1327,Z1327⟩,⟨(R (R (R Z2081 u72 72) u103 103) u120 120),Z5982,(R (R (R Z2081 u72 72) u103 103) u120 120),(R (R (R Z2081 u72 72) u103 103) u120 120)⟩,⟨Z2997,(R (R Z6867 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨Z558,Z4388,Z558,Z558⟩,⟨(R u29 Z1470 29),(R (R Z5456 u96 96) u103 103),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2324 109),Z6162,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3206 u128 128),(R (R Z7156 u44 44) u108 108),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z962,(R (R (R Z4635 u56 56) u103 103) u120 120),Z962,Z962⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5608,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2514 113),Z6456,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3463,(R (R Z7581 u44 44) u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3793,Z141,Z141⟩,⟨Z1175,(R Z4863 u72 72),Z1175,Z1175⟩,⟨Z1940,(R (R Z5798 u56 56) u120 120),Z1940,Z1940⟩,⟨(R Z2783 u120 120),Z6696,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨Z369,Z4132,Z369,Z369⟩,⟨Z1354,(R Z5224 u96 96),Z1354,Z1354⟩,⟨Z2161,Z6016,Z2161,Z2161⟩,⟨Z3033,Z6971,Z3033,Z3033⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z4471 u96 96),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1493 93),(R (R Z5499 u56 56) u120 120),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z6252,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u64 Z3267 64),(R (R Z7313 u44 44) u108 108),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u20 Z998 20),Z4687,(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1753,(R Z5658 u96 96),Z1753,Z1753⟩,⟨(R u113 Z2550 113),Z6500,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3543,(R (R Z7636 u44 44) u108 108),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R (R Z7645 u44 44) u108 108),(R u1 Z15 1)⟩,⟨(R u20 Z1003 20),Z4702,(R u20 Z1003 20),(R u20 Z1003 20)⟩,⟨Z1761,(R (R Z5668 u56 56) u120 120),Z1761,Z1761⟩,⟨(R u113 Z2555 113),Z6512,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),Z3813,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1182,(R (R (R (R Z4879 u56 56) u72 72) u103 103) u120 120),Z1182,Z1182⟩,⟨Z1951,(R (R Z5807 u56 56) u120 120),Z1951,Z1951⟩,⟨Z2807,Z6719,Z2807,Z2807⟩⟩,⟨⟨(R Z378 u16 16),Z4154,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1360,Z5232,Z1360,Z1360⟩,⟨Z2180,Z6034,Z2180,Z2180⟩,⟨Z3041,(R (R Z6985 u44 44) u108 108),Z3041,Z3041⟩⟩,⟨⟨(R Z694 u16 16),Z4486,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u93 Z1498 93),Z5511,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2362 109),(R (R Z6266 u44 44) u108 108),(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨(R u64 Z3276 64),Z7332,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3637,(R (R Z7715 u44 44) u108 108),(R u65 Z34 65)⟩,⟨Z1091,(R (R (R Z4764 u56 56) u72 72) u120 120),Z1091,Z1091⟩,⟨(R Z1813 u103 103),(R (R (R Z5713 u56 56) u96 96) u120 120),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2612 113),Z6554,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z270,Z3873,Z270,Z270⟩,⟨(R u20 Z1202 20),(R Z5094 u103 103),(R u20 Z1202 20),(R u20 Z1202 20)⟩,⟨Z1974,(R (R Z5843 u56 56) u120 120),Z1974,Z1974⟩,⟨Z2946,Z6793,Z2946,Z2946⟩⟩,⟨⟨Z478,(R Z4211 u96 96),Z478,Z478⟩,⟨Z1404,(R (R Z5281 u56 56) u120 120),Z1404,Z1404⟩,⟨Z2232,Z6082,Z2232,Z2232⟩,⟨Z3061,Z7086,Z3061,Z3061⟩⟩,⟨⟨(R u80 (R u76 Z804 76) 80),(R Z4536 u96 96),(R u80 (R u76 Z804 76) 80),(R u80 (R u76 Z804 76) 80)⟩,⟨(R u93 Z1534 93),(R Z5543 u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 Z2411 109),Z6384,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3351,(R (R Z7494 u44 44) u108 108),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3689,(R (R Z7799 u44 44) u108 108),(R u65 Z67 65)⟩,⟨Z1128,(R (R Z4815 u72 72) u96 96),Z1128,Z1128⟩,⟨Z1847,(R Z5736 u96 96),Z1847,Z1847⟩,⟨(R Z2678 u84 84),(R (R Z6602 u44 44) u108 108),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z303,(R Z3995 u72 72),Z303,Z303⟩,⟨(R u93 Z1281 93),(R Z5142 u96 96),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2035,(R (R Z5870 u56 56) u120 120),Z2035,Z2035⟩,⟨Z2986,Z6831,Z2986,Z2986⟩⟩,⟨⟨(R Z536 u12 12),(R Z4339 u103 103),(R Z536 u12 12),(R Z536 u12 12)⟩,⟨Z1426,(R Z5423 u103 103),Z1426,Z1426⟩,⟨(R u109 Z2313 109),Z6132,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7120,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z926,Z4603,Z926,Z926⟩,⟨(R u93 Z1591 93),Z5579,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2498 49),Z6428,(R u49 Z2498 49),(R u49 Z2498 49)⟩,⟨Z3424,(R (R Z7547 u44 44) u108 108),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3741,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1148,(R Z4836 u72 72),Z1148,Z1148⟩,⟨(R u45 Z1873 45),(R (R Z5775 u56 56) u120 120),(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R Z2758 u56 56),Z6656,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),(R Z4031 u72 72),(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨Z1335,(R (R Z5179 u56 56) u120 120),Z1335,Z1335⟩,⟨(R u109 Z2110 109),Z5992,(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨Z3009,(R (R Z6894 u44 44) u108 108),Z3009,Z3009⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z4408 u56 56) u120 120),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨(R u29 Z1477 29),Z5464,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2330 45),Z6200,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u64 Z3216 64),Z7230,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z985 u84 84),(R Z4648 u103 103),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1712,(R Z5629 u103 103),Z1712,Z1712⟩,⟨(R u113 Z2519 113),(R (R Z6468 u44 44) u108 108),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3489,(R (R Z7598 u44 44) u108 108),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7664,(R u65 Z21 65)⟩,⟨(R u20 Z1007 20),(R (R Z4710 u56 56) u120 120),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1770,(R Z5682 u103 103),Z1770,Z1770⟩,⟨Z2574,Z6528,Z2574,Z2574⟩⟩,⟨⟨(R u65 Z227 65),Z3821,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1187,(R Z4887 u72 72),Z1187,Z1187⟩,⟨Z1957,(R (R Z5813 u56 56) u120 120),Z1957,Z1957⟩,⟨(R (R Z2834 u103 103) u120 120),Z6725,(R (R Z2834 u103 103) u120 120),(R (R Z2834 u103 103) u120 120)⟩⟩,⟨⟨Z429,(R Z4159 u103 103),Z429,Z429⟩,⟨Z1370,(R Z5250 u103 103),Z1370,Z1370⟩,⟨(R Z2185 u108 108),Z6054,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3045,(R (R Z7002 u44 44) u108 108),Z3045,Z3045⟩⟩,⟨⟨(R u80 Z711 80),Z4503,(R u80 Z711 80),(R u80 Z711 80)⟩,⟨(R u29 Z1502 29),(R Z5524 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨Z2382,Z6352,Z2382,Z2382⟩,⟨Z3317,(R (R Z7355 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R (R Z7748 u44 44) u108 108),(R u1 Z38 1)⟩,⟨Z1107,(R (R Z4776 u72 72) u103 103),Z1107,Z1107⟩,⟨Z1818,(R Z5719 u96 96),Z1818,Z1818⟩,⟨(R u113 Z2616 113),Z6570,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z290,Z3879,Z290,Z290⟩,⟨(R u20 Z1207 20),(R Z5104 u96 96),(R u20 Z1207 20),(R u20 Z1207 20)⟩,⟨Z1984,(R (R Z5849 u56 56) u120 120),Z1984,Z1984⟩,⟨Z2959,Z6800,Z2959,Z2959⟩⟩,⟨⟨(R u76 Z489 76),Z4235,(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1409,(R Z5289 u103 103),Z1409,Z1409⟩,⟨(R Z2238 u108 108),Z6096,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u64 Z3070 64),Z7095,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R (R Z4540 u56 56) u96 96) u120 120),(R (R u80 (R Z827 u72 72) 80) u96 96),(R (R u80 (R Z827 u72 72) 80) u96 96)⟩,⟨Z1553,Z5550,Z1553,Z1553⟩,⟨(R u109 Z2424 109),Z6404,(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3373,Z7506,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R (R Z7821 u44 44) u108 108),(R u65 Z71 65)⟩,⟨Z1134,(R Z4819 u72 72),Z1134,Z1134⟩,⟨Z1854,(R Z5745 u96 96),Z1854,Z1854⟩,⟨(R u49 Z2682 49),Z6614,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z308,(R Z4003 u72 72),Z308,Z308⟩,⟨(R u93 Z1293 93),(R Z5146 u96 96),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,Z5958,Z2045,Z2045⟩,⟨Z2990,(R (R Z6849 u44 44) u108 108),Z2990,Z2990⟩⟩,⟨⟨(R u76 Z543 76),(R (R Z4354 u56 56) u120 120),(R u76 Z543 76),(R u76 Z543 76)⟩,⟨(R u76 Z1442 76),Z5434,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2317 109),(R (R Z6144 u44 44) u108 108),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z7138 u44 44) u108 108),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨(R Z931 u84 84),Z4611,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u93 Z1595 93),(R (R Z5583 u56 56) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2507 113),Z6436,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3761,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1158,(R Z4846 u72 72),Z1158,Z1158⟩,⟨(R Z1920 u103 103),(R (R Z5784 u56 56) u120 120),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2770,Z6666,Z2770,Z2770⟩⟩,⟨⟨Z356,(R (R (R Z4036 u56 56) u72 72) u120 120),Z356,Z356⟩,⟨Z1343,(R (R Z5187 u56 56) u120 120),Z1343,Z1343⟩,⟨(R u109 Z2122 109),(R (R Z6002 u44 44) u108 108),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨Z3025,Z6947,Z3025,Z3025⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),(R Z4440 u103 103),(R u80 (R u76 Z608 76) 80),(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1486 93),Z5476,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u45 Z2334 45),Z6210,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3256,(R (R Z7250 u44 44) u108 108),Z3256,Z3256⟩⟩,⟨⟨(R u20 Z991 20),(R (R Z4660 u56 56) u120 120),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1735,Z5645,Z1735,Z1735⟩,⟨(R u49 Z2523 49),Z6476,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3508,Z7606,Z3508,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3616,(R (R Z7690 u44 44) u108 108),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4715 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1783,(R (R Z5694 u56 56) u120 120),Z1783,Z1783⟩,⟨(R u49 Z2579 49),Z6540,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z247,Z3833,Z247,Z247⟩,⟨Z1194,(R (R (R Z4899 u56 56) u72 72) u120 120),Z1194,Z1194⟩,⟨Z1965,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1965,Z1965⟩,⟨(R u49 Z2895 49),Z6736,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4176 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1383,Z5257,Z1383,Z1383⟩,⟨Z2189,Z6064,Z2189,Z2189⟩,⟨Z3049,(R (R Z7017 u44 44) u108 108),Z3049,Z3049⟩⟩,⟨⟨(R Z745 u16 16),(R Z4519 u96 96),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R u29 Z1506 29),(R Z5532 u96 96),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u45 Z2386 45),Z6360,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3323,(R (R Z7377 u44 44) u108 108),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3671,(R (R Z7752 u44 44) u108 108),(R u1 Z43 1)⟩,⟨Z1116,(R Z4800 u72 72),Z1116,Z1116⟩,⟨Z1824,(R Z5723 u96 96),Z1824,Z1824⟩,⟨(R u20 Z2644 20),Z6578,(R u20 Z2644 20),(R u20 Z2644 20)⟩⟩,⟨⟨(R Z294 u72 72),Z3885,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1215,Z5124,Z1215,Z1215⟩,⟨Z1999,(R (R Z5858 u56 56) u120 120),Z1999,Z1999⟩,⟨Z2973,Z6810,Z2973,Z2973⟩⟩,⟨⟨(R u76 Z499 76),Z4247,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨Z1413,(R (R Z5299 u56 56) u120 120),Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z6118,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3093,Z7101,Z3093,Z3093⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4551 u96 96),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u29 Z1557 29),(R (R (R Z5562 u56 56) u103 103) u120 120),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R (R Z2457 u16 16) u44 44),Z6412,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,⟨Z3392,Z7519,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3718,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R Z4826 u72 72),Z1139,Z1139⟩,⟨Z1863,(R Z5750 u96 96),Z1863,Z1863⟩,⟨(R u113 Z2714 113),(R (R Z6632 u44 44) u108 108),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z315,(R Z4016 u72 72),Z315,Z315⟩,⟨Z1321,Z5155,Z1321,Z1321⟩,⟨Z2067,Z5976,Z2067,Z2067⟩,⟨Z2994,(R (R Z6864 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u76 Z547 76),(R Z4378 u96 96),(R u76 Z547 76),(R u76 Z547 76)⟩,⟨(R (R Z1461 u84 84) u96 96),(R Z5446 u103 103),(R (R Z1461 u84 84) u96 96),(R (R Z1461 u84 84) u96 96)⟩,⟨(R u109 Z2321 109),Z6154,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u64 Z3169 64),(R (R Z7152 u44 44) u108 108),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z936,(R Z4624 u103 103),Z936,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5602 u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2511 113),Z6450,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3458,Z7576,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1171,(R (R Z4856 u72 72) u96 96),Z1171,Z1171⟩,⟨Z1934,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1934,Z1934⟩,⟨Z2780,Z6680,Z2780,Z2780⟩⟩,⟨⟨Z363,(R Z4047 u72 72),Z363,Z363⟩,⟨Z1349,Z5212,Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z6008,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3030,Z6953,Z3030,Z3030⟩⟩,⟨⟨(R u45 (R u29 Z637 29) 45),(R (R Z4456 u56 56) u120 120),(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1490 93),(R (R (R Z5484 u56 56) u103 103) u120 120),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2338 45),Z6244,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R Z3261 u128 128),(R (R Z7273 u44 44) u108 108),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u20 Z995 20),(R (R Z4678 u56 56) u120 120),(R u20 Z995 20),(R u20 Z995 20)⟩,⟨Z1750,(R (R Z5649 u56 56) u120 120),Z1750,Z1750⟩,⟨(R u49 Z2530 49),Z6494,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3538,(R (R Z7615 u44 44) u108 108),Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3620,Z7709,(R u65 Z29 65)⟩,⟨(R u93 Z1077 93),(R (R Z4720 u56 56) u120 120),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1800,Z5701,Z1800,Z1800⟩,⟨(R u113 Z2602 113),(R (R Z6544 u44 44) u108 108),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z261,Z3856,Z261,Z261⟩,⟨Z1198,Z5072,Z1198,Z1198⟩,⟨Z1969,(R (R (R Z5834 u56 56) u103 103) u120 120),Z1969,Z1969⟩,⟨(R u113 Z2928 113),Z6742,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z459,Z4194,Z459,Z459⟩,⟨Z1395,(R Z5265 u96 96),Z1395,Z1395⟩,⟨(R Z2211 u44 44),(R (R Z6074 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u64 Z3053 64),Z7045,(R u64 Z3053 64),(R u64 Z3053 64)⟩⟩,⟨⟨Z750,(R Z4526 u96 96),Z750,Z750⟩,⟨(R u29 Z1510 29),(R Z5537 u96 96),(R u29 Z1510 29),(R u29 Z1510 29)⟩,⟨(R u45 Z2396 45),(R (R Z6374 u44 44) u108 108),(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨Z3333,Z7489,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3680,(R (R Z7779 u44 44) u108 108),(R u65 Z63 65)⟩,⟨Z1121,(R (R Z4805 u72 72) u103 103),Z1121,Z1121⟩,⟨Z1831,(R (R Z5729 u96 96) u103 103),Z1831,Z1831⟩,⟨Z2668,Z6590,Z2668,Z2668⟩⟩,⟨⟨Z298,(R Z3990 u72 72),Z298,Z298⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R Z5134 u56 56) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1252 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2003,(R (R Z5865 u56 56) u120 120),Z2003,Z2003⟩,⟨Z2979,Z6821,Z2979,Z2979⟩⟩,⟨⟨Z512,(R Z4326 u96 96),Z512,Z512⟩,⟨(R u20 Z1418 20),(R (R Z5308 u56 56) u120 120),(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u45 Z2303 45),Z6124,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R Z3102 u108 108),(R (R Z7111 u44 44) u108 108),(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R u20 Z894 20),(R (R Z4576 u56 56) u120 120),(R u20 Z894 20),(R u20 Z894 20)⟩,⟨(R u29 Z1567 29),(R (R Z5568 u56 56) u120 120),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u49 Z2490 49),Z6420,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3401,Z7535,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3733,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1144,(R Z4831 u72 72),Z1144,Z1144⟩,⟨(R Z1868 u108 108),(R (R (R Z5764 u56 56) u103 103) u120 120),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2734,(R (R Z6640 u44 44) u108 108),Z2734,Z2734⟩⟩,⟨⟨Z343,(R Z4022 u72 72),Z343,Z343⟩,⟨Z1328,Z5162,Z1328,Z1328⟩,⟨Z2083,Z5984,Z2083,Z2083⟩,⟨Z2998,Z6878,Z2998,Z2998⟩⟩,⟨⟨Z564,(R Z4390 u103 103),Z564,Z564⟩,⟨(R u29 Z1472 29),(R Z5457 u96 96),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u109 Z2325 109),Z6182,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3207 u128 128),Z7204,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z979,(R (R (R Z4636 u56 56) u103 103) u120 120),Z979,Z979⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5613 u56 56) u120 120),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2515 113),Z6458,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3464,Z7582,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3794,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1178,(R (R (R Z4864 u56 56) u72 72) u120 120),Z1178,Z1178⟩,⟨Z1943,Z5799,Z1943,Z1943⟩,⟨(R Z2784 u120 120),Z6704,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨Z372,Z4134,Z372,Z372⟩,⟨Z1355,Z5225,Z1355,Z1355⟩,⟨Z2170,Z6018,Z2170,Z2170⟩,⟨Z3034,Z6974,Z3034,Z3034⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4478,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u93 Z1494 93),Z5502,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z6256,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u64 Z3268 64),Z7318,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨(R u20 Z999 20),(R (R Z4693 u56 56) u120 120),(R u20 Z999 20),(R u20 Z999 20)⟩,⟨Z1755,(R (R (R Z5659 u56 56) u96 96) u120 120),Z1755,Z1755⟩,⟨(R u113 Z2551 113),Z6502,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3564,Z7637,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3586,(R (R Z7653 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u20 Z1004 20),Z4703,(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1762,(R Z5672 u103 103),Z1762,Z1762⟩,⟨(R u113 Z2556 113),Z6516,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z194,Z3814,Z194,Z194⟩,⟨Z1183,(R (R Z4882 u72 72) u103 103),Z1183,Z1183⟩,⟨Z1953,Z5810,Z1953,Z1953⟩,⟨(R Z2810 u56 56),Z6720,(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z379 u16 16),Z4155,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1362,Z5233,Z1362,Z1362⟩,⟨Z2182,Z6046,Z2182,Z2182⟩,⟨Z3042,Z6986,Z3042,Z3042⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4498 u56 56) u120 120),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u93 Z1499 93),Z5516,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u109 Z2363 109),(R (R Z6268 u44 44) u108 108),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u64 Z3277 64),(R (R Z7336 u44 44) u108 108),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨Z35,Z3639,(R (R Z7716 u44 44) u108 108),Z35⟩,⟨Z1095,(R Z4765 u72 72),Z1095,Z1095⟩,⟨(R Z1814 u103 103),(R Z5715 u96 96),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2613 113),Z6556,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z281,Z3874,Z281,Z281⟩,⟨Z1203,Z5097,Z1203,Z1203⟩,⟨Z1975,Z5846,Z1975,Z1975⟩,⟨Z2947,Z6794,Z2947,Z2947⟩⟩,⟨⟨(R Z483 u12 12),Z4219,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1406,Z5284,Z1406,Z1406⟩,⟨Z2235,Z6084,Z2235,Z2235⟩,⟨(R u64 Z3063 64),(R (R Z7088 u44 44) u108 108),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u80 Z807 80),(R (R (R Z4537 u56 56) u96 96) u120 120),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u93 Z1535 93),Z5544,(R u93 Z1535 93),(R u93 Z1535 93)⟩,⟨(R u109 Z2412 109),Z6386,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3352,Z7495,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3690,(R (R Z7801 u44 44) u108 108),(R u65 Z68 65)⟩,⟨Z1131,(R Z4816 u72 72),Z1131,Z1131⟩,⟨Z1848,(R (R (R Z5739 u56 56) u96 96) u120 120),Z1848,Z1848⟩,⟨(R (R Z2679 u84 84) u120 120),(R (R Z6603 u44 44) u108 108),(R (R Z2679 u84 84) u120 120),(R (R Z2679 u84 84) u120 120)⟩⟩,⟨⟨Z304,(R Z3996 u72 72),Z304,Z304⟩,⟨(R u93 Z1286 93),(R Z5143 u96 96),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2037,(R (R Z5871 u56 56) u120 120),Z2037,Z2037⟩,⟨Z2987,(R (R Z6832 u44 44) u108 108),Z2987,Z2987⟩⟩,⟨⟨(R u76 Z539 76),(R Z4340 u103 103),(R u76 Z539 76),(R u76 Z539 76)⟩,⟨(R u20 Z1428 20),(R (R Z5427 u56 56) u120 120),(R u20 Z1428 20),(R u20 Z1428 20)⟩,⟨(R u109 Z2314 109),Z6136,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R Z7121 u44 44) u108 108),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z927,(R (R Z4606 u56 56) u120 120),Z927,Z927⟩,⟨(R u93 Z1592 93),Z5580,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2501 49),Z6430,(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨Z3427,(R (R Z7548 u44 44) u108 108),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3756,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1149,(R (R Z4838 u72 72) u96 96),Z1149,Z1149⟩,⟨(R u109 Z1905 109),(R (R Z5779 u56 56) u120 120),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R Z2760 u56 56),Z6658,(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),(R Z4032 u72 72),(R (R Z351 u72 72) u103 103),(R (R Z351 u72 72) u103 103)⟩,⟨Z1337,(R (R Z5183 u56 56) u120 120),Z1337,Z1337⟩,⟨(R u109 Z2115 109),Z5994,(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z3011,Z6906,Z3011,Z3011⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4411,(R u80 (R u76 Z602 76) 80),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u29 Z1483 29),(R (R Z5469 u56 56) u120 120),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u45 Z2331 45),Z6202,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3237,(R (R Z7231 u44 44) u108 108),Z3237,Z3237⟩⟩,⟨⟨(R Z986 u84 84),Z4655,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1723,(R (R Z5634 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u113 Z2520 113),Z6470,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3498,Z7599,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R (R Z7667 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u20 Z1008 20),(R (R Z4711 u56 56) u120 120),(R u20 Z1008 20),(R u20 Z1008 20)⟩,⟨Z1773,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1773,Z1773⟩,⟨Z2575,Z6534,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z232 65),Z3823,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1190,(R (R (R Z4890 u56 56) u72 72) u120 120),Z1190,Z1190⟩,⟨Z1960,Z5816,Z1960,Z1960⟩,⟨(R (R Z2836 u103 103) u120 120),Z6731,(R (R Z2836 u103 103) u120 120),(R (R Z2836 u103 103) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4160 u103 103),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1380,Z5252,Z1380,Z1380⟩,⟨(R Z2186 u108 108),Z6056,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3046,(R (R Z7009 u44 44) u108 108),Z3046,Z3046⟩⟩,⟨⟨Z714,Z4507,Z714,Z714⟩,⟨(R u29 Z1503 29),Z5526,(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u45 Z2383 45),Z6354,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3318,(R (R Z7363 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3647,(R (R Z7749 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z1108,(R (R (R Z4780 u56 56) u72 72) u120 120),Z1108,Z1108⟩,⟨Z1819,(R Z5720 u96 96),Z1819,Z1819⟩,⟨(R u113 Z2617 113),(R (R Z6574 u44 44) u108 108),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z291,Z3880,Z291,Z291⟩,⟨Z1209,(R (R Z5111 u56 56) u120 120),Z1209,Z1209⟩,⟨Z1987,(R (R Z5853 u56 56) u120 120),Z1987,Z1987⟩,⟨Z2962,Z6806,Z2962,Z2962⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4238 u56 56) u120 120),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1410,(R Z5290 u103 103),Z1410,Z1410⟩,⟨(R Z2239 u108 108),Z6102,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3080,Z7098,Z3080,Z3080⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4543 u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u29 Z1554 29),(R (R Z5555 u56 56) u120 120),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2433 u103 103),Z6406,(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨Z3375,Z7513,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z88,Z3710,(R (R Z7823 u44 44) u108 108),Z88⟩,⟨Z1135,(R (R (R Z4822 u56 56) u72 72) u120 120),Z1135,Z1135⟩,⟨Z1856,(R (R (R Z5747 u56 56) u96 96) u120 120),Z1856,Z1856⟩,⟨(R u49 Z2694 49),Z6618,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z309,(R (R Z4006 u72 72) u96 96),Z309,Z309⟩,⟨Z1304,(R Z5147 u96 96),Z1304,Z1304⟩,⟨Z2048,Z5962,Z2048,Z2048⟩,⟨Z2991,(R (R Z6856 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R u76 Z544 76),(R (R Z4355 u56 56) u120 120),(R u76 Z544 76),(R u76 Z544 76)⟩,⟨Z1443,(R (R Z5439 u56 56) u120 120),Z1443,Z1443⟩,⟨(R u109 Z2318 109),Z6146,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),Z7139,(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨(R Z932 u84 84),Z4615,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1604 u96 96),Z5593,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u113 Z2508 113),Z6438,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3454,Z7570,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1167,(R (R Z4850 u72 72) u96 96),Z1167,Z1167⟩,⟨Z1924,(R (R Z5785 u56 56) u120 120),Z1924,Z1924⟩,⟨Z2777,Z6668,Z2777,Z2777⟩⟩,⟨⟨Z357,(R Z4039 u72 72),Z357,Z357⟩,⟨Z1344,(R (R Z5188 u56 56) u120 120),Z1344,Z1344⟩,⟨Z2133,(R (R Z6003 u44 44) u108 108),Z2133,Z2133⟩,⟨Z3026,Z6948,Z3026,Z3026⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4451,(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1487 93),(R (R Z5477 u56 56) u120 120),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2335 45),Z6218,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3258 u128 128),(R (R Z7258 u44 44) u108 108),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u20 Z992 20),Z4663,(R u20 Z992 20),(R u20 Z992 20)⟩,⟨Z1736,Z5646,Z1736,Z1736⟩,⟨(R u49 Z2524 49),Z6478,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3528,Z7608,Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3617,(R (R Z7698 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u29 Z1044 29),(R (R Z4716 u56 56) u120 120),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1788,(R (R Z5698 u56 56) u120 120),Z1788,Z1788⟩,⟨(R u49 Z2587 49),(R (R Z6541 u44 44) u108 108),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z249,Z3847,Z249,Z249⟩,⟨Z1195,(R (R (R Z4900 u56 56) u72 72) u120 120),Z1195,Z1195⟩,⟨Z1966,(R Z5830 u103 103),Z1966,Z1966⟩,⟨Z2916,Z6737,Z2916,Z2916⟩⟩,⟨⟨(R u65 Z447 65),Z4179,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1390,(R (R Z5260 u96 96) u103 103),Z1390,Z1390⟩,⟨Z2205,Z6066,Z2205,Z2205⟩,⟨Z3050,(R (R Z7020 u44 44) u108 108),Z3050,Z3050⟩⟩,⟨⟨(R Z746 u16 16),(R (R Z4522 u96 96) u103 103),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u29 Z1507 29),(R Z5533 u96 96),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2393 45),Z6362,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨Z3325,(R (R Z7379 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3672,(R (R Z7769 u44 44) u108 108),(R u1 Z44 1)⟩,⟨Z1117,(R (R Z4802 u72 72) u96 96),Z1117,Z1117⟩,⟨Z1825,(R Z5724 u96 96),Z1825,Z1825⟩,⟨(R u20 Z2648 20),Z6580,(R u20 Z2648 20),(R u20 Z2648 20)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z3958 u56 56) u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R u20 Z1218 20),Z5129,(R u20 Z1218 20),(R u20 Z1218 20)⟩,⟨Z2000,(R (R Z5859 u56 56) u120 120),Z2000,Z2000⟩,⟨Z2975,(R (R Z6811 u44 44) u108 108),Z2975,Z2975⟩⟩,⟨⟨(R u76 Z500 76),Z4314,(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1414,(R (R Z5303 u56 56) u120 120),Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6120,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R Z3099 u108 108) u128 128),Z7103,(R (R Z3099 u108 108) u128 128),(R (R Z3099 u108 108) u128 128)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4553,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u29 Z1564 29),(R Z5563 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u80 Z2470 80),Z6414,(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3393,(R (R Z7524 u44 44) u108 108),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3719,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1140,(R (R Z4827 u72 72) u96 96),Z1140,Z1140⟩,⟨(R Z1865 u108 108),(R Z5752 u96 96),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2719 113),(R (R Z6634 u44 44) u108 108),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z320,(R (R Z4018 u72 72) u103 103),Z320,Z320⟩,⟨Z1322,(R Z5157 u103 103),Z1322,Z1322⟩,⟨(R (R (R Z2079 u72 72) u103 103) u120 120),Z5978,(R (R (R Z2079 u72 72) u103 103) u120 120),(R (R (R Z2079 u72 72) u103 103) u120 120)⟩,⟨Z2995,(R (R Z6865 u44 44) u108 108),Z2995,Z2995⟩⟩,⟨⟨(R u76 Z548 76),(R Z4379 u96 96),(R u76 Z548 76),(R u76 Z548 76)⟩,⟨(R u29 Z1468 29),(R (R Z5450 u56 56) u120 120),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2322 109),Z6156,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3183,(R (R Z7154 u44 44) u108 108),Z3183,Z3183⟩⟩,⟨⟨(R u20 Z941 20),(R Z4631 u103 103),(R u20 Z941 20),(R u20 Z941 20)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5603 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2512 113),Z6452,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3460,Z7579,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1172,(R (R Z4860 u72 72) u103 103),Z1172,Z1172⟩,⟨Z1936,(R Z5793 u103 103),Z1936,Z1936⟩,⟨(R Z2781 u120 120),Z6690,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z365,Z4122,Z365,Z365⟩,⟨Z1350,(R (R Z5218 u56 56) u120 120),Z1350,Z1350⟩,⟨(R Z2158 u44 44),Z6012,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3031,Z6959,Z3031,Z3031⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),Z4459,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1491 93),(R (R Z5490 u56 56) u120 120),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2339 45),Z6246,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3263,(R (R Z7274 u44 44) u108 108),Z3263,Z3263⟩⟩,⟨⟨(R u20 Z996 20),(R (R Z4679 u56 56) u120 120),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1751,Z5650,Z1751,Z1751⟩,⟨(R u49 Z2532 49),Z6496,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3540,(R (R Z7616 u44 44) u108 108),Z3540,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3632,(R (R Z7712 u44 44) u108 108),(R u65 Z30 65)⟩,⟨(R u93 Z1082 93),Z4723,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1801,(R (R Z5702 u56 56) u120 120),Z1801,Z1801⟩,⟨(R u113 Z2603 113),Z6546,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z262,Z3861,Z262,Z262⟩,⟨Z1199,Z5090,Z1199,Z1199⟩,⟨Z1971,(R Z5837 u103 103),Z1971,Z1971⟩,⟨(R u113 Z2933 113),Z6752,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z465,Z4196,Z465,Z465⟩,⟨Z1396,(R Z5267 u96 96),Z1396,Z1396⟩,⟨(R Z2212 u44 44),(R (R Z6076 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3054,(R (R Z7061 u44 44) u108 108),Z3054,Z3054⟩⟩,⟨⟨(R u80 Z758 80),(R Z4527 u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u93 Z1531 93),(R (R (R Z5538 u56 56) u96 96) u120 120),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2397 45),(R (R Z6376 u44 44) u108 108),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨Z3335,Z7490,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3682,(R (R Z7780 u44 44) u108 108),(R u65 Z64 65)⟩,⟨Z1122,(R (R (R Z4809 u56 56) u72 72) u120 120),Z1122,Z1122⟩,⟨Z1834,(R (R Z5731 u96 96) u103 103),Z1834,Z1834⟩,⟨(R Z2675 u120 120),Z6592,(R Z2675 u120 120),(R Z2675 u120 120)⟩⟩,⟨⟨(R Z299 u72 72),(R Z3991 u72 72),(R Z299 u72 72),(R Z299 u72 72)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R Z5139 u96 96),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120),(R (R (R (R Z1253 u72 72) u84 84) u96 96) u120 120)⟩,⟨Z2030,Z5866,Z2030,Z2030⟩,⟨Z2983,(R (R Z6822 u44 44) u108 108),Z2983,Z2983⟩⟩,⟨⟨Z530,Z4334,Z530,Z530⟩,⟨Z1420,(R (R Z5309 u56 56) u120 120),Z1420,Z1420⟩,⟨(R u45 Z2306 45),Z6126,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3103 u108 108) u128 128),Z7112,(R (R Z3103 u108 108) u128 128),(R (R Z3103 u108 108) u128 128)⟩⟩,⟨⟨Z900,(R Z4590 u103 103),Z900,Z900⟩,⟨(R u29 Z1568 29),(R (R Z5573 u56 56) u120 120),(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u49 Z2491 49),(R (R Z6422 u44 44) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3413,Z7536,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3735,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1145,(R Z4833 u72 72),Z1145,Z1145⟩,⟨(R Z1869 u108 108),(R Z5766 u103 103),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2754,(R (R Z6642 u44 44) u108 108),Z2754,Z2754⟩⟩,⟨⟨(R Z347 u72 72),(R Z4023 u72 72),(R Z347 u72 72),(R Z347 u72 72)⟩,⟨Z1329,(R (R (R Z5168 u56 56) u103 103) u120 120),Z1329,Z1329⟩,⟨(R u45 Z2084 45),Z5986,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2999,Z6889,Z2999,Z2999⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),(R Z4391 u103 103),(R u80 (R u76 Z592 76) 80),(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1473 29),(R Z5458 u96 96),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2326 109),Z6184,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3208 u128 128),Z7206,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z980,(R Z4639 u103 103),Z980,Z980⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5621 u56 56) u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2516 113),Z6460,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3465,Z7586,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3795,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1179,(R (R (R Z4872 u56 56) u72 72) u120 120),Z1179,Z1179⟩,⟨Z1945,Z5800,Z1945,Z1945⟩,⟨Z2785,Z6713,Z2785,Z2785⟩⟩,⟨⟨(R Z374 u16 16),Z4142,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1356,(R Z5227 u103 103),Z1356,Z1356⟩,⟨Z2171,Z6020,Z2171,Z2171⟩,⟨Z3035,(R (R Z6975 u44 44) u108 108),Z3035,Z3035⟩⟩,⟨⟨Z671,(R Z4482 u103 103),Z671,Z671⟩,⟨(R u93 Z1495 93),(R (R Z5503 u56 56) u120 120),(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2359 109),Z6258,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨(R u64 Z3270 64),Z7320,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u20 Z1000 20),(R (R Z4694 u56 56) u120 120),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1756,(R Z5660 u96 96),Z1756,Z1756⟩,⟨(R u113 Z2552 113),(R (R Z6506 u44 44) u108 108),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3566,Z7638,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32661 ok32661)
